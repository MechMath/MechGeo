"""Small, self-contained judge backend for GeoIR faithfulness checks.

This is the subset of GeoFormalizer's GeoJudge required by the reorganized
formalizer.  It deliberately shares provider configuration and JSON parsing
with :mod:`GeoIR.LLM` so the two components cannot drift apart.
"""

from __future__ import annotations

import json
import os
import random
import shutil
import subprocess
import tempfile
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path

from GeoIR.LLM.client import _extract_json_object
from GeoIR.LLM.providers import Provider, get_provider, provider_names

from .prompt import FAITHFULNESS_SYSTEM, FAITHFULNESS_USER, LABEL_SCORE

DEFAULT_MODEL = "claude-opus-4-8"
_MAX_RETRIES = 4
_BASE_DELAY = 2.0
_FATAL_HINTS = (
    "authentication", "invalid api key", "invalid_api_key", "unauthorized",
    "permission", "forbidden", " 401", " 403",
)


class JudgeError(Exception):
    """A judge backend could not produce a usable reply."""


def _is_fatal(message: str) -> bool:
    lowered = message.lower()
    return any(hint in lowered for hint in _FATAL_HINTS)


class _ApiJudge:
    def __init__(self, model: str, api_key: str | None, max_tokens: int):
        try:
            import anthropic
        except ModuleNotFoundError as exc:
            raise JudgeError("the `anthropic` package is required") from exc
        self._anthropic = anthropic
        self.client = anthropic.Anthropic(api_key=api_key)
        self.model = model
        self.max_tokens = max_tokens

    def ask(self, system: str, user: str, temperature=None) -> str:
        kwargs = {} if temperature is None else {"temperature": temperature}
        try:
            response = self.client.messages.create(
                model=self.model, max_tokens=self.max_tokens, system=system,
                messages=[{"role": "user", "content": user}], **kwargs)
        except self._anthropic.APIError as exc:
            raise JudgeError(f"Claude API error: {exc}") from exc
        return "".join(block.text for block in response.content
                       if block.type == "text")


class _CliJudge:
    def __init__(self, model: str, timeout: int):
        self.exe = shutil.which("claude")
        if self.exe is None:
            raise JudgeError("the `claude` CLI was not found on PATH")
        self.model = model
        self.timeout = timeout

    def ask(self, system: str, user: str, temperature=None) -> str:
        command = [self.exe, "-p", "--output-format", "json", "--model",
                   self.model, "--system-prompt", system]
        try:
            process = subprocess.run(command, input=user, capture_output=True,
                                     text=True, timeout=self.timeout)
        except subprocess.TimeoutExpired as exc:
            raise JudgeError(f"claude CLI timed out after {self.timeout}s") from exc
        if process.returncode != 0:
            detail = process.stderr or process.stdout
            raise JudgeError(f"claude CLI failed: {detail[:300]}")
        try:
            envelope = json.loads(process.stdout)
        except json.JSONDecodeError as exc:
            raise JudgeError("claude CLI returned invalid JSON") from exc
        if envelope.get("is_error"):
            raise JudgeError(f"claude CLI error: {envelope.get('result')}")
        return envelope.get("result", "")


class _CodexJudge:
    def __init__(self, model: str | None, timeout: int):
        self.exe = shutil.which("codex")
        if self.exe is None:
            raise JudgeError("the `codex` CLI was not found on PATH")
        self.model = model
        self.timeout = timeout

    def ask(self, system: str, user: str, temperature=None) -> str:
        descriptor, output_path = tempfile.mkstemp(
            prefix="codex_judge_", suffix=".txt")
        os.close(descriptor)
        command = [self.exe, "exec", "--sandbox", "read-only",
                   "--skip-git-repo-check", "--output-last-message",
                   output_path]
        if self.model:
            command += ["--model", self.model]
        command.append("-")
        try:
            process = subprocess.run(
                command, input=f"{system}\n\n{user}", capture_output=True,
                text=True, timeout=self.timeout)
            if process.returncode != 0:
                detail = process.stderr or process.stdout
                raise JudgeError(f"codex CLI failed: {detail[:300]}")
            result = Path(output_path).read_text(encoding="utf-8").strip()
        except subprocess.TimeoutExpired as exc:
            raise JudgeError(f"codex CLI timed out after {self.timeout}s") from exc
        finally:
            try:
                os.unlink(output_path)
            except OSError:
                pass
        if not result:
            raise JudgeError("codex CLI returned no final message")
        return result


class _OpenAIJudge:
    def __init__(self, provider: Provider, model: str, api_key: str | None,
                 max_tokens: int, timeout: int):
        try:
            import openai
        except ModuleNotFoundError as exc:
            raise JudgeError("the `openai` package is required") from exc
        self._openai = openai
        key = api_key or os.environ.get(provider.api_key_env)
        if not key:
            raise JudgeError(f"set {provider.api_key_env} for {provider.name}")
        self.client = openai.OpenAI(api_key=key, base_url=provider.base_url,
                                    timeout=timeout)
        self.provider = provider
        self.model = model
        self.max_tokens = min(max_tokens, provider.max_tokens)
        self.stream = provider.stream

    def ask(self, system: str, user: str, temperature=None) -> str:
        kwargs = {} if temperature is None else {"temperature": temperature}
        messages = [{"role": "system", "content": system},
                    {"role": "user", "content": user}]
        try:
            if self.stream:
                chunks = self.client.chat.completions.create(
                    model=self.model, messages=messages, stream=True,
                    **kwargs)
                content = []
                for chunk in chunks:
                    if chunk.choices:
                        delta = chunk.choices[0].delta.content
                        if delta:
                            content.append(delta)
                return "".join(content)
            response = self.client.chat.completions.create(
                model=self.model, max_tokens=self.max_tokens,
                messages=messages, **kwargs)
        except self._openai.OpenAIError as exc:
            raise JudgeError(f"{self.provider.name} API error: {exc}") from exc
        return response.choices[0].message.content or ""


def _make_backend(backend: str, model: str | None, api_key: str | None,
                  max_tokens: int, timeout: int):
    provider = get_provider(backend)
    if backend == "api":
        return _ApiJudge(model or DEFAULT_MODEL, api_key, max_tokens)
    if backend == "cli":
        return _CliJudge(model or DEFAULT_MODEL, timeout)
    if backend == "codex":
        return _CodexJudge(model, timeout)
    if provider is not None:
        resolved = (provider.default_model if not model or
                    model.startswith("claude") else model)
        return _OpenAIJudge(provider, resolved, api_key, max_tokens, timeout)
    raise JudgeError(
        f"unknown judge backend {backend!r}; expected api/cli/codex or one of "
        f"{provider_names()}")


@dataclass
class Verdict:
    id: str
    judge: str
    faithful: str | None = None
    captures_goal: bool | None = None
    trivial_or_vacuous: bool | None = None
    issues: list = field(default_factory=list)
    confidence: float | None = None
    reason: str = ""
    score: float | None = None
    error: str | None = None
    raw: str = ""

    @classmethod
    def from_raw(cls, item_id: str, judge: str, raw: str) -> "Verdict":
        obj = _extract_json_object(raw)
        if obj is None:
            return cls(id=item_id, judge=judge,
                       error="could not parse a JSON verdict", raw=raw[:400])
        label = obj.get("faithful")
        confidence = obj.get("confidence")
        try:
            confidence = (max(0.0, min(1.0, float(confidence)))
                          if confidence is not None else None)
        except (TypeError, ValueError):
            confidence = None
        return cls(
            id=item_id, judge=judge,
            faithful=label if label in LABEL_SCORE else None,
            captures_goal=obj.get("captures_goal"),
            trivial_or_vacuous=obj.get("trivial_or_vacuous"),
            issues=obj.get("issues") or [], confidence=confidence,
            reason=obj.get("reason", ""), score=LABEL_SCORE.get(label),
            raw=raw if label not in LABEL_SCORE else "")

    def to_dict(self) -> dict:
        result = asdict(self)
        if not self.raw:
            result.pop("raw")
        if self.error is None:
            result.pop("error")
        return result


class Judge:
    """A single model that scores a formal statement against the NL problem."""

    def __init__(self, backend: str, *, model: str | None = None,
                 name: str | None = None, api_key: str | None = None,
                 max_tokens: int = 2048, timeout: int = 600,
                 system: str = FAITHFULNESS_SYSTEM,
                 user_template: str = FAITHFULNESS_USER):
        self.backend = backend
        self.model = model
        self.name = name or (f"{backend}:{model}" if model else backend)
        self.system = system
        self.user_template = user_template
        self._impl = _make_backend(
            backend, model, api_key, max_tokens, timeout)

    @classmethod
    def from_spec(cls, spec: str, **kwargs) -> "Judge":
        backend, _, model = spec.partition(":")
        return cls(backend, model=model or None, **kwargs)

    def _user_for(self, item: dict) -> str:
        fields = {"nl": item.get("nl", ""), "answer": item.get("answer"),
                  "lean": item.get("lean", ""), **item}
        return self.user_template.format(**fields)

    def score(self, item: dict, *, temperature=None) -> Verdict:
        last_error = None
        user = self._user_for(item)
        for attempt in range(_MAX_RETRIES):
            try:
                raw = self._impl.ask(
                    self.system, user, temperature=temperature)
                if raw.strip():
                    return Verdict.from_raw(item["id"], self.name, raw)
                last_error = "empty response"
            except JudgeError as exc:
                last_error = str(exc)[:300]
                if _is_fatal(last_error):
                    break
            time.sleep(_BASE_DELAY * (attempt + 1) + random.uniform(0, 0.5))
        return Verdict(id=item["id"], judge=self.name,
                       error=last_error or "no response after retries")
