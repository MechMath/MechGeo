"""
NL -> GeoIR translation, with a lint-driven repair loop.
"""

from __future__ import annotations

import json
import os
import random
import re
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

from ..IR import format_errors, lint
from .prompt import build_system_prompt
from .providers import Provider, get_provider, provider_names

DEFAULT_MODEL = "claude-opus-4-7"

# Output budget for the Anthropic Messages API when the caller doesn't pass
# max_tokens explicitly (claude-opus-4-7 rejects requests above 32k).
_ANTHROPIC_MAX_TOKENS = 16000

# Back-compat alias: callers that imported the DeepSeek default model id keep
# working now that DeepSeek is just one entry in the provider registry.
DEEPSEEK_DEFAULT_MODEL = get_provider("deepseek").default_model

# OpenAI-compatible providers (Xiaomi MiMo's token-plan endpoint especially)
# enforce request-rate limits that a batched run of 1000+ problems trips
# immediately. We retry such "too many requests" replies with exponential
# backoff + jitter rather than failing the problem outright.
_RATE_LIMIT_MAX_RETRIES = 8
_RATE_LIMIT_BASE_DELAY = 4.0     # seconds; doubled each retry
_RATE_LIMIT_MAX_DELAY = 90.0

# HTTP timeout for OpenAI-compatible requests. Reasoning models spend minutes
# thinking before the first visible token, so the openai library's default
# (600s) times out mid-generation; streaming providers keep data flowing and
# non-streaming ones get this generous ceiling instead.
_HTTP_TIMEOUT = 1200.0
_RATE_LIMIT_HINTS = ("too many requests", "rate limit", "rate_limit",
                     "ratelimit", "limitation", "429")

# Structured-output schema for the model's reply (API backend only).
_GEOIR_SCHEMA = {
    "type": "object",
    "properties": {
        "geoir": {"type": "string"},
        "answer": {"type": ["string", "null"]},
        "comment": {"type": "string"},
    },
    "required": ["geoir", "answer", "comment"],
    "additionalProperties": False,
}

# Appended to every CLI prompt: the CLI cannot enforce a JSON schema, so we ask
# for raw JSON explicitly and parse it defensively below.
_CLI_FORMAT_HINT = (
    "\n\nRespond with ONLY a single JSON object with exactly the fields "
    '"geoir", "answer", and "comment". No markdown code fences, no prose '
    "before or after it.")


@dataclass
class TranslationResult:
    problem_id: str
    problem_nl: str
    geoir: str
    answer: str | None
    comment: str
    ok: bool                       # passed the static linter
    lint_errors: list[str] = field(default_factory=list)
    attempts: int = 1
    # Faithfulness-guided generation bookkeeping (None/empty when not used).
    faith_score: float | None = None
    faith_issues: list = field(default_factory=list)
    judge_error: str | None = None
    samples_tried: int = 1
    mf_verdict: str | None = None   # model-finder verdict: sound|false|vacuous|...

    def to_envelope(self) -> dict:
        """The provenance envelope persisted by the pipeline (DESIGN.md §9)."""
        env = {
            "id": self.problem_id,
            "problem_nl": self.problem_nl,
            "geoir": self.geoir,
            "answer": self.answer,
            "comment": self.comment,
            "lint_ok": self.ok,
            "lint_errors": self.lint_errors,
            "attempts": self.attempts,
        }
        if self.judge_error is not None:
            env["judge_error"] = self.judge_error
        if self.faith_score is not None:
            env["faith_score"] = self.faith_score
            env["faith_issues"] = self.faith_issues
            env["samples_tried"] = self.samples_tried
        if self.mf_verdict is not None:
            env["mf_verdict"] = self.mf_verdict
        return env


@dataclass
class FaithfulConfig:
    """Switches on faithfulness-guided generation in :meth:`GeoIRTranslator.
    translate`. ``scorer(nl, geoir) -> FaithfulnessResult`` ranks candidates
    and drives repair; build it with ``Eval.make_inloop_scorer``."""
    samples: int = 1               # best-of-N: how many candidates to generate
    threshold: float = 0.5         # accept early / stop repairing at F >= this
    judge_repairs: int = 1         # max faithfulness-feedback repair turns
    scorer: object = None          # callable (nl, geoir) -> FaithfulnessResult
    struct_lint: bool = True       # reject trivial/degenerate goals in-loop
    model_finder: bool = False     # deterministic refuter + directed diagnosis
    mf_restarts: int = 60          # model-finder sampling restarts per check


# Preference over model-finder verdicts when picking the best candidate: a
# refuted/vacuous candidate must never beat a sound (or not-yet-checked) one.
_MF_RANK = {"sound": 3, None: 2, "inconclusive": 1, "vacuous": 0, "false": 0}


def _mf_rank(v) -> int:
    return _MF_RANK.get(v, 2)


class TranslationError(Exception):
    pass


def _extract_json_object(text: str) -> dict | None:
    """Pull the first top-level JSON object out of a free-form model reply.

    Tolerates Markdown ```json fences and surrounding prose, which the CLI
    backend cannot rule out the way the API's structured output can.
    """
    s = text.strip()
    if s.startswith("```"):
        lines = s.splitlines()
        if lines and lines[0].startswith("```"):
            lines = lines[1:]
        if lines and lines[-1].strip().startswith("```"):
            lines = lines[:-1]
        s = "\n".join(lines).strip()
    try:
        obj = json.loads(s)
        if isinstance(obj, dict):
            return obj
    except json.JSONDecodeError:
        pass
    # Brace-match the first object, skipping braces inside strings.
    start = s.find("{")
    if start == -1:
        return None
    depth, in_str, esc = 0, False, False
    for i in range(start, len(s)):
        c = s[i]
        if in_str:
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                try:
                    obj = json.loads(s[start:i + 1])
                    return obj if isinstance(obj, dict) else None
                except json.JSONDecodeError:
                    return None
    return None


def _extract_minimax_json_object(text: str) -> dict | None:
    """Extract MiniMax's answer without changing other providers' parsing.

    MiniMax reasoning models can put ``<think>...</think>`` in ``content``
    even when JSON mode was requested.  The reasoning may itself contain a
    ``{`` before the actual answer; the generic extractor deliberately stops
    at that first malformed candidate.  For MiniMax only, discard completed
    thinking blocks and keep scanning every object candidate until a complete
    JSON dictionary is found.
    """
    s = re.sub(r"<think\b[^>]*>.*?</think\s*>", "", text,
               flags=re.IGNORECASE | re.DOTALL).strip()
    decoder = json.JSONDecoder()
    candidates: list[dict] = []
    for i, char in enumerate(s):
        if char != "{":
            continue
        try:
            obj, _end = decoder.raw_decode(s, i)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict):
            candidates.append(obj)
    if not candidates:
        return None
    # Prefer an actual translator envelope over incidental JSON quoted in the
    # reasoning.  The fallback retains compatibility with future MiniMax tasks.
    return next((obj for obj in reversed(candidates)
                 if "geoir" in obj or "lean" in obj), candidates[-1])


# --------------------------------------------------------------------------
# Backends — each maintains its own (single-problem) conversation state.
# --------------------------------------------------------------------------


class _APIBackend:
    """One cached conversation against the Anthropic Messages API."""

    def __init__(self, model: str, api_key: str | None, max_tokens: int,
                 system_text: str, schema: dict | None = None):
        try:
            import anthropic
        except ModuleNotFoundError as e:  # pragma: no cover
            raise TranslationError(
                "the `anthropic` package is required for the api backend; "
                "install it with `pip install anthropic`") from e
        self._anthropic = anthropic
        self.client = anthropic.Anthropic(api_key=api_key)
        self.model = model
        self.max_tokens = max_tokens
        self.schema = schema or _GEOIR_SCHEMA
        self._system = [{
            "type": "text",
            "text": system_text,
            "cache_control": {"type": "ephemeral"},
        }]
        self.messages: list[dict] = []

    def ask(self, user_text: str) -> dict:
        self.messages.append({"role": "user", "content": user_text})
        try:
            resp = self.client.messages.create(
                model=self.model,
                max_tokens=self.max_tokens,
                system=self._system,
                messages=self.messages,
                thinking={"type": "adaptive"},
                output_config={
                    "format": {"type": "json_schema", "schema": self.schema}
                },
            )
        except self._anthropic.APIError as e:  # pragma: no cover - network
            raise TranslationError(f"Claude API error: {e}") from e
        text = next((b.text for b in resp.content if b.type == "text"), "")
        if not text:
            raise TranslationError("model returned no text content")
        self.messages.append({"role": "assistant", "content": text})
        try:
            return json.loads(text)
        except json.JSONDecodeError as e:
            raise TranslationError(f"model returned invalid JSON: {e}") from e


class _OpenAICompatBackend:
    """One cached conversation against any OpenAI-compatible chat endpoint.

    A single class serves every OpenAI-compatible provider (DeepSeek, Xiaomi
    MiMo, …); they differ only in the :class:`~.providers.Provider` config
    passed in (endpoint, key env var, token cap). Such providers can't enforce a
    JSON schema the way the Anthropic backend does, so we engage JSON mode
    (``response_format={"type": "json_object"}``) and append the same explicit
    format hint the CLI uses. JSON mode also requires the literal word "json" to
    appear in the prompt, which the hint satisfies. The reply is parsed
    defensively like the CLI's.
    """

    def __init__(self, provider: Provider, model: str, api_key: str | None,
                 max_tokens: int, system_text: str, *,
                 format_hint: str = _CLI_FORMAT_HINT):
        try:
            import openai
        except ModuleNotFoundError as e:  # pragma: no cover
            raise TranslationError(
                f"the `openai` package is required for the {provider.name} "
                "backend; install it with `pip install openai`") from e
        self._openai = openai
        self.provider = provider
        key = api_key or os.environ.get(provider.api_key_env)
        if not key:
            raise TranslationError(
                f"the {provider.name} backend needs a key; "
                f"set {provider.api_key_env}")
        self.client = openai.OpenAI(api_key=key, base_url=provider.base_url,
                                    timeout=_HTTP_TIMEOUT)
        self.model = model
        self.max_tokens = min(max_tokens, provider.max_tokens)
        # System prompt + JSON-mode hint as the first turn; repair turns append.
        self.messages: list[dict] = [
            {"role": "system", "content": system_text + format_hint}]

    def _is_rate_limit(self, e: Exception) -> bool:
        """True for transient rate-limit replies worth retrying with backoff."""
        if isinstance(e, getattr(self._openai, "RateLimitError", ())):
            return True
        msg = str(e).lower()
        return any(h in msg for h in _RATE_LIMIT_HINTS)

    def _create(self) -> tuple[str, str | None]:
        """One chat request; returns (content, finish_reason).

        Streams token-by-token when the provider asks for it
        (``provider.stream``): reasoning models routinely exceed the
        non-streaming HTTP window, and a streamed connection stays alive as
        long as deltas keep arriving.
        """
        kw = dict(model=self.model, max_tokens=self.max_tokens,
                  messages=self.messages,
                  response_format={"type": "json_object"})
        if not self.provider.stream:
            resp = self.client.chat.completions.create(**kw)
            choice = resp.choices[0]
            return choice.message.content or "", choice.finish_reason
        buf: list[str] = []
        finish = None
        for chunk in self.client.chat.completions.create(stream=True, **kw):
            if chunk.choices:
                delta = chunk.choices[0].delta.content
                if delta:
                    buf.append(delta)
                finish = chunk.choices[0].finish_reason or finish
        return "".join(buf), finish

    def ask(self, user_text: str) -> dict:
        self.messages.append({"role": "user", "content": user_text})
        text, finish = "", None
        for attempt in range(_RATE_LIMIT_MAX_RETRIES + 1):
            try:
                text, finish = self._create()
                break
            except self._openai.OpenAIError as e:  # pragma: no cover - network
                if self._is_rate_limit(e) and attempt < _RATE_LIMIT_MAX_RETRIES:
                    delay = min(_RATE_LIMIT_BASE_DELAY * (2 ** attempt),
                                _RATE_LIMIT_MAX_DELAY) + random.uniform(0, 1)
                    time.sleep(delay)
                    continue
                raise TranslationError(
                    f"{self.provider.name} API error: {e}") from e
        if not text:
            # Reasoning models (deepseek-v4-pro) burn max_tokens on thinking
            # and return empty content; finish_reason="length" pinpoints that.
            raise TranslationError(
                "model returned no text content "
                f"(finish_reason={finish})")
        self.messages.append({"role": "assistant", "content": text})
        # MiniMax-M reasoning models may expose <think> text in `content` and
        # include unrelated braces before their final JSON object.  Keep this
        # workaround provider-local so every other backend behaves unchanged.
        if self.provider.name == "minimax":
            obj = _extract_minimax_json_object(text)
        else:
            obj = _extract_json_object(text)
        if obj is None:
            raise TranslationError(f"model returned invalid JSON: {text[:200]}")
        return obj


class _CLIBackend:
    """One conversation driven through the `claude` CLI (Claude Code).

    The static system prompt is set on the first turn; repair turns continue
    the same session via ``--resume`` so the model keeps full context.
    """

    def __init__(self, model: str, system_text: str, *, timeout: int = 180,
                 executable: str = "claude",
                 format_hint: str = _CLI_FORMAT_HINT):
        self.exe = shutil.which(executable)
        if self.exe is None:
            raise TranslationError(
                f"the `{executable}` CLI was not found on PATH; install "
                "Claude Code or pass api_key=/set ANTHROPIC_API_KEY to use "
                "the api backend")
        self.model = model
        self.system_text = system_text
        self.timeout = timeout
        self.format_hint = format_hint
        self.session_id: str | None = None

    def ask(self, user_text: str) -> dict:
        cmd = [self.exe, "-p", "--output-format", "json",
               "--model", self.model]
        if self.session_id:
            cmd += ["--resume", self.session_id]
        else:
            cmd += ["--system-prompt", self.system_text]
        prompt = user_text + self.format_hint
        try:
            proc = subprocess.run(
                cmd, input=prompt, capture_output=True, text=True,
                timeout=self.timeout)
        except subprocess.TimeoutExpired as e:
            raise TranslationError(
                f"claude CLI timed out after {self.timeout}s") from e
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip()
            raise TranslationError(f"claude CLI failed: {detail}")
        try:
            envelope = json.loads(proc.stdout)
        except json.JSONDecodeError as e:
            raise TranslationError(
                f"claude CLI returned non-JSON output: {proc.stdout[:200]}"
            ) from e
        if envelope.get("is_error"):
            raise TranslationError(
                f"claude CLI error: {envelope.get('result')}")
        self.session_id = envelope.get("session_id") or self.session_id
        obj = _extract_json_object(envelope.get("result", ""))
        if obj is None:
            raise TranslationError(
                "claude CLI did not return a JSON object: "
                f"{envelope.get('result', '')[:200]}")
        return obj


class _CodexCLIBackend:
    """One conversation driven through OpenAI's `codex` CLI (Codex).

    `codex exec` is invoked once per turn with ``--output-last-message`` so we
    read the final agent message from a file instead of parsing the (unstable,
    version-dependent) event stream. Codex's session-resume story also varies
    across CLI versions, so instead of resuming we replay the whole transcript
    on every turn — the same stateless-chat semantics as the OpenAI-compatible
    API backend. Auth comes from `codex login` (ChatGPT plan); no key needed.
    """

    def __init__(self, model: str | None, system_text: str, *,
                 timeout: int = 180, executable: str = "codex",
                 format_hint: str = _CLI_FORMAT_HINT):
        self.exe = shutil.which(executable)
        if self.exe is None:
            raise TranslationError(
                f"the `{executable}` CLI was not found on PATH; install it "
                "with `npm install -g @openai/codex` and run `codex login`")
        self.model = model                       # None = the CLI's default
        self.system_text = system_text
        self.timeout = timeout
        self.format_hint = format_hint
        self.turns: list[tuple[str, str]] = []   # (user, assistant) history

    def _render_prompt(self, user_text: str) -> str:
        parts = [self.system_text + self.format_hint]
        for u, a in self.turns:
            parts += [f"<user>\n{u}\n</user>", f"<assistant>\n{a}\n</assistant>"]
        parts.append(f"<user>\n{user_text}\n</user>" if self.turns
                     else user_text)
        return "\n\n".join(parts)

    def ask(self, user_text: str) -> dict:
        prompt = self._render_prompt(user_text)
        fd, out_path = tempfile.mkstemp(prefix="codex_last_", suffix=".txt")
        os.close(fd)
        # read-only sandbox: this is a pure translation prompt; the agent has
        # no business writing into the repo (8 parallel workers would race).
        cmd = [self.exe, "exec", "--sandbox", "read-only",
               "--skip-git-repo-check", "--output-last-message", out_path]
        if self.model:
            cmd += ["--model", self.model]
        cmd.append("-")                          # prompt on stdin
        try:
            proc = subprocess.run(
                cmd, input=prompt, capture_output=True, text=True,
                timeout=self.timeout)
            if proc.returncode != 0:
                detail = (proc.stderr or proc.stdout or "").strip()
                raise TranslationError(f"codex CLI failed: {detail[:400]}")
            text = Path(out_path).read_text(encoding="utf-8").strip()
        except subprocess.TimeoutExpired as e:
            raise TranslationError(
                f"codex CLI timed out after {self.timeout}s") from e
        finally:
            try:
                os.unlink(out_path)
            except OSError:
                pass
        if not text:
            raise TranslationError("codex CLI returned no final message")
        obj = _extract_json_object(text)
        if obj is None:
            raise TranslationError(
                f"codex CLI did not return a JSON object: {text[:200]}")
        self.turns.append((user_text, text))
        return obj


class GeoIRTranslator:
    """Translates natural-language geometry problems into GeoIR."""

    def __init__(self, *, model: str | None = DEFAULT_MODEL,
                 api_key: str | None = None, max_repairs: int = 3,
                 max_tokens: int | None = None, backend: str = "auto",
                 timeout: int = 180):
        self.model = model or DEFAULT_MODEL
        self.max_repairs = max_repairs
        # None means "use the provider's full cap". Reasoning models (glm-5.2,
        # deepseek-v4-pro, qwen3-*-thinking, MiniMax-M*) count thinking tokens
        # against max_tokens, so a small budget yields empty content with
        # finish_reason=length before any visible answer is produced.
        self.max_tokens = max_tokens
        self.timeout = timeout
        self._api_key = api_key
        self._system_text = build_system_prompt()

        if backend == "auto":
            backend = "api" if (api_key or os.environ.get("ANTHROPIC_API_KEY")
                                ) else "cli"
        self._provider = get_provider(backend)
        if backend not in ("api", "cli", "codex") and self._provider is None:
            raise TranslationError(
                f"unknown backend {backend!r}; expected auto/api/cli/codex or "
                f"one of {provider_names()}")
        self.backend = backend
        # The claude default model id leaks in through `model or DEFAULT_MODEL`;
        # swap it for the provider's default unless the caller picked a model.
        if self._provider is not None and self.model.startswith("claude"):
            self.model = self._provider.default_model
        # Construct one eagerly so configuration errors (missing package /
        # missing CLI) surface immediately, then discard it.
        self._make_backend()

    def _make_backend(self):
        if self.backend == "api":
            return _APIBackend(self.model, self._api_key,
                               self.max_tokens or _ANTHROPIC_MAX_TOKENS,
                               self._system_text)
        if self.backend == "codex":
            # The leaked claude default means "no explicit model": let the
            # codex CLI use its own configured default in that case.
            model = None if self.model.startswith("claude") else self.model
            return _CodexCLIBackend(model, self._system_text,
                                    timeout=self.timeout)
        if self._provider is not None:
            return _OpenAICompatBackend(self._provider, self.model,
                                        self._api_key,
                                        self.max_tokens
                                        or self._provider.max_tokens,
                                        self._system_text)
        return _CLIBackend(self.model, self._system_text, timeout=self.timeout)

    # -- public API --------------------------------------------------------
    def translate(self, problem_nl: str, problem_id: str = "", *,
                  faithful: "FaithfulConfig | None" = None) -> TranslationResult:
        """Translate one problem, repairing lint failures up to `max_repairs`.

        With `faithful` set, also runs faithfulness-guided generation: each of
        `faithful.samples` candidates is repaired for structural defects and
        (if a judge `scorer` is given) for low faithfulness, then the
        highest-scoring candidate is returned (best-of-N)."""
        if faithful is None:
            return self._generate_once(problem_nl, problem_id)

        best: TranslationResult | None = None
        n_tried = 0
        for s in range(max(1, faithful.samples)):
            n_tried += 1
            try:
                cand = self._generate_once(problem_nl, problem_id,
                                           faithful=faithful)
            except TranslationError:
                if best is None:
                    raise                # no candidate at all yet
                break                    # keep what we have
            if best is None or (cand.faith_score or 0) > (best.faith_score or 0):
                best = cand
            # Early exit: a faithful, lint-clean candidate is good enough.
            if best.ok and (best.faith_score or 0) >= faithful.threshold:
                break
        best.samples_tried = n_tried             # how many candidates generated
        return best

    def _generate_once(self, problem_nl: str, problem_id: str = "", *,
                       faithful: "FaithfulConfig | None" = None
                       ) -> TranslationResult:
        """One conversation: ask, then repair for lint, then (if `faithful`)
        for structural defects and judge faithfulness, keeping the best result
        seen across repair turns."""
        backend = self._make_backend()           # fresh conversation
        user = f"Problem:\n{problem_nl}\n\nTranslate it to GeoIR."
        data: dict = {}
        best: TranslationResult | None = None
        res: TranslationResult | None = None
        judge_repairs_left = faithful.judge_repairs if faithful else 0
        # Total turns: lint repairs always; faithfulness repairs add a few more.
        max_turns = self.max_repairs + 1 + (judge_repairs_left if faithful else 0)

        for attempt in range(1, max_turns + 1):
            try:
                data = backend.ask(user)
            except TranslationError:
                # A repair turn died (empty reply, network, …). Losing the
                # whole sample over it would discard candidates we already
                # hold; keep the best (or at least the latest) one instead.
                if best is not None:
                    return best
                if res is not None:
                    return res
                raise                            # first turn: nothing to keep
            geoir = (data.get("geoir") or "").strip()
            result = lint(geoir)
            res = TranslationResult(
                problem_id, problem_nl, geoir, data.get("answer"),
                data.get("comment", ""), result.ok, result.errors, attempt)

            if not result.ok:                     # type/grammar repair first
                if best is not None:
                    # A faithfulness-repair turn regressed into invalid GeoIR;
                    # keep the best lint-clean candidate seen rather than this.
                    return best
                if attempt <= self.max_repairs:
                    user = (format_errors(result) + "\n\nReturn corrected "
                            "GeoIR as a JSON object with the same fields.")
                    continue
                return res                         # lint budget exhausted

            if faithful is None:
                return res

            # Deterministic model-finder gate (takes priority over the LLM judge):
            # refute unsound/vacuous formalizations and feed back a directed
            # diagnosis. Only a model-finder-sound candidate proceeds to the judge.
            if faithful.model_finder:
                try:
                    from GeoCert.diagnose import diagnose
                    diag = diagnose(geoir, n_restarts=faithful.mf_restarts)
                except Exception:                       # noqa: BLE001
                    diag = None
                if diag is not None:
                    res.mf_verdict = diag.verdict
                    if best is None or _mf_rank(diag.verdict) > _mf_rank(best.mf_verdict):
                        best = res
                    if diag.verdict in ("false", "vacuous") and judge_repairs_left > 0:
                        fb = diag.feedback()
                        if fb:
                            judge_repairs_left -= 1
                            user = fb
                            continue                     # repair with the diagnosis
                    if diag.verdict in ("false", "vacuous"):
                        return best                      # unsound, no budget left

            # Lint-clean: assess faithfulness (structural + optional judge).
            from ..Eval import repair_feedback, structural_issues
            issues = list(structural_issues(geoir)) if faithful.struct_lint \
                else []
            fr = None
            if faithful.scorer:
                try:
                    fr = faithful.scorer(problem_nl, geoir)
                except Exception as exc:
                    res.judge_error = str(exc)
                    return best or res
                if fr.score is None:
                    detail = fr.detail.get("judge") or {}
                    res.judge_error = detail.get("error") or "judge returned no verdict"
                    return best or res
            res.faith_score = fr.score if fr else None
            res.faith_issues = issues
            if best is None or (res.faith_score or 0) > (best.faith_score or 0):
                best = res

            good_enough = (res.faith_score is not None
                           and res.faith_score >= faithful.threshold
                           and not issues)
            if good_enough or judge_repairs_left <= 0:
                return best
            feedback = repair_feedback(geoir, fr) if fr else (
                "\n".join(issues) if issues else "")
            if not feedback:
                return best
            judge_repairs_left -= 1
            user = feedback

        return best or res

    def translate_problem(self, problem: dict, *,
                          faithful: "FaithfulConfig | None" = None
                          ) -> TranslationResult:
        """Translate a problem record from `data/geometry_problems.json`."""
        return self.translate(problem["problem_nl"], problem.get("id", ""),
                              faithful=faithful)
