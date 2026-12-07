"""
GeoProver: an LLM proof-search agent for GeoFormalizer's Lean output.

The transpiler can emit a theorem whose body is `sorry` (a pure formalisation
stub). GeoProver takes such a file, asks Claude for a tactic proof, splices it
in, runs Lean, and — if Lean rejects it — feeds the error back for another
attempt, all in one conversation. This is the proof-side mirror of the
NL→GeoIR repair loop in `GeoIR.LLM.client` (DESIGN.md §9), and it reuses the
same backends + provider registry:

* ``cli`` — shell out to the `claude` command (Claude Code login, no API key).
* ``api`` — the `anthropic` SDK, authenticated with ``ANTHROPIC_API_KEY``,
  enabling structured JSON output + adaptive thinking.
* an *OpenAI-compatible provider* (``deepseek``, ``xiaomi``, …) — the `openai`
  SDK pointed at that provider's endpoint. Providers are the SAME registry the
  translator uses (:mod:`GeoIR.LLM.providers`), so ``geoprove --llm-backend
  xiaomi`` selects a model exactly like ``geoformalize`` does.

``backend="auto"`` (the default) picks the SDK when an API key is present,
otherwise the CLI; an OpenAI-compatible provider is selected by name.
"""

from __future__ import annotations

import json
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

# The editable install exposes only the packages present when `pip install -e`
# last ran; sibling top-level packages added to pyproject afterwards (GeoCert)
# are invisible to the `geoprove` console script. Put the repo root on sys.path
# so `import GeoCert` (the CAS certificate + cofactor hammer) resolves in-process
# and in spawned `_cas_worker` children alike, without a reinstall.
_REPO_ROOT = str(Path(__file__).resolve().parents[2])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from lean_sandbox import axioms_of, check_source, private_state, project_mounts, read_agent_file, strip_comments
from GeoIR.Eval import check_file, project_root
from GeoIR.LLM.client import (
    _RATE_LIMIT_BASE_DELAY,
    _RATE_LIMIT_HINTS,
    _RATE_LIMIT_MAX_DELAY,
    _RATE_LIMIT_MAX_RETRIES,
    _extract_json_object,
)
from GeoIR.LLM.providers import Provider, get_provider, provider_names

from .prompt import (
    build_cc_planner_prompt,
    build_claude_code_prompt,
    build_claude_code_resume_prompt,
    build_feedback_prompt,
    build_freeform_prompt,
    build_grind_planner_prompt,
    build_planner_prompt,
    build_subprover_prompt,
    build_system_prompt,
)

DEFAULT_MODEL = "claude-opus-4-7"

# Method M — the fixed symbolic closer for grind-oriented decomposition.
# Each planner-proposed subgoal `have h : <stmt> := by …` is discharged by this
# ladder (no LLM sub-prover): unfold the geometry definitions to expose the
# coordinates, then try the symbolic tactics in increasing cost. The union of
# every geometry primitive's Lean defs (GeoIR.IR.mapping) is unfolded, since a
# free-form subgoal may mention any of them.
_GEOMETRY_DEFS = [
    "collinear", "not_collinear", "isParallel", "isPerp", "lengthEq",
    "isParallelogram", "on_circumcircle", "is_between", "dot_product",
    "is_incenter_poly", "cross_area", "dist_sq", "is_convex_quad",
    "is_inside_triangle", "is_inside_quad", "is_convex_pentagon",
    "is_inside_pentagon", "is_convex_hexagon", "is_tangent_to_incircle_poly",
    "pt_neq", "scalarproduct", "cos_angle", "sin_angle", "cos_sum", "sin_sum",
    "dist_sq_to_line", "mid", "centroid", "lerp", "section_pt",
]
# NOTE: `dist` is deliberately NOT in this list. It is a noncomputable
# `Real.sqrt`-based def whose equational lemma `dsimp`/`simp` reject with
# "Invalid simp theorem: Expected a proposition, but found Point → Point → ℝ".
# Because every closer branch wraps the unfold in `try`, including `dist` made
# the WHOLE `dsimp [_GEOMETRY_DEFS] at *` throw and be silently swallowed, so no
# unfolding happened and `grind` ran on the folded goal and failed. Raw `dist`
# (sqrt) goals are outside the polynomial fragment anyway. `scalarproduct` (a
# clean polynomial dot-product def) was missing and is now included.
_GRIND_RING_STEPS = 100_000


def _grind_closer(ring_steps: int = _GRIND_RING_STEPS) -> str:
    """The symbolic tactic block placed after every `have … := by` in method M.

    Unfold the geometry definitions to expose the coordinates, then try the
    symbolic tactics in increasing cost. The polynomial goals (coordinates,
    areas, perpendicularity-as-dot-product) fall to ``grind``/``nlinarith``;
    numeric goals to ``norm_num``; a ``ring_nf`` pass rescues identities the
    closers miss on the un-normalised form. (Goals that unfold to ``Real.sqrt``
    — raw ``dist``/``cos_angle`` equalities — are inherently outside this
    polynomial sweet spot; the planner is asked to avoid them.)
    """
    defs = ", ".join(_GEOMETRY_DEFS)
    grind = f"grind (ringSteps := {ring_steps})"
    nlin = "nlinarith [sq_nonneg (0:ℝ)]"
    # `grind` first WITHOUT unfolding — it unfolds reducible defs itself, and an
    # eager `dsimp [all defs]` can over-unfold `dist`/`cos_angle` into `Real.sqrt`
    # and make a polynomial goal harder. Unfolding is a fallback, not the default.
    return (
        "first\n"
        f"| {grind}\n"
        f"| (try dsimp [{defs}] at *; {grind})\n"
        f"| {nlin}\n"
        f"| (try dsimp [{defs}] at *; {nlin})\n"
        "| positivity\n"
        "| linarith\n"
        "| norm_num\n"
        f"| (try simp [{defs}] at *; {grind})\n"
        f"| (ring_nf at *; first | {grind} | {nlin} | norm_num)"
    )

# Splits a generated file into "everything up to and including `:= by`" and the
# proof body. `let M := …;` lines contain `:=` but never `:= by`, so anchoring
# on `by` is safe.
_BY_RE = re.compile(r":=[ \t]*by\b")

_PROOF_SCHEMA = {
    "type": "object",
    "properties": {
        "proof": {"type": "string"},
        "comment": {"type": "string"},
    },
    "required": ["proof", "comment"],
    "additionalProperties": False,
}

_PLAN_SCHEMA = {
    "type": "object",
    "properties": {
        "intros": {"type": "string"},
        "lemmas": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "name": {"type": "string"},
                    "statement": {"type": "string"},
                    "hint": {"type": "string"},
                },
                "required": ["name", "statement", "hint"],
                "additionalProperties": False,
            },
        },
        "main": {"type": "string"},
        "comment": {"type": "string"},
    },
    "required": ["intros", "lemmas", "main", "comment"],
    "additionalProperties": False,
}

_PROOF_FIELDS = ("proof", "comment")
_PLAN_FIELDS = ("intros", "lemmas", "main", "comment")

# Free-form whole-file mode: the model returns the ENTIRE Lean file each round.
_FREEFORM_SCHEMA = {
    "type": "object",
    "properties": {
        "file": {"type": "string"},
        "comment": {"type": "string"},
    },
    "required": ["file", "comment"],
    "additionalProperties": False,
}
_FREEFORM_FIELDS = ("file", "comment")

# Feedback prover: proof/comment plus an optional CAS-hammer request. The model
# either returns a proof attempt or asks the cofactor hammer for a certificate.
_FEEDBACK_SCHEMA = {
    "type": "object",
    "properties": {
        "proof": {"type": "string"},
        "comment": {"type": "string"},
        "cas_request": {
            "type": ["object", "null"],
            "properties": {
                "goal": {"type": "string"},
                "hyps": {
                    "type": "array",
                    "items": {
                        "type": "object",
                        "properties": {"name": {"type": "string"},
                                       "eq": {"type": "string"}},
                        "required": ["name", "eq"],
                        "additionalProperties": False,
                    },
                },
            },
            "required": ["goal", "hyps"],
            "additionalProperties": False,
        },
    },
    "required": ["proof", "comment"],
    "additionalProperties": False,
}
_FEEDBACK_FIELDS = ("proof", "comment", "cas_request")


def _cli_format_hint(fields: tuple[str, ...]) -> str:
    listed = ", ".join(f'"{f}"' for f in fields)
    return (
        f"\n\nRespond with ONLY a single JSON object with exactly the fields "
        f"{listed}. No markdown code fences, no prose before or after it.")


_CLI_FORMAT_HINT = _cli_format_hint(_PROOF_FIELDS)


class ProofError(Exception):
    pass


@dataclass
class ProofResult:
    problem_id: str
    lean_file: str            # path to the file (rewritten on success)
    proved: bool
    status: str               # final Eval status: solved | proof_fail | ...
    proof: str                # the winning (or last-tried) tactic block
    attempts: int
    comment: str = ""
    message: str = ""
    output: str = ""          # last Lean output
    history: list[dict] = field(default_factory=list)
    # Outcome classification for honest, separated reporting (freeform mode):
    #   genuine  — proved the original statement as given
    #   vacuous  — original statement kept, but discharged ex-falso from
    #              contradictory hypotheses (the geometry is void)
    #   refuted  — the statement was FALSE; proved its negation instead
    #   unproved — nothing closed
    # A non-"genuine" success must never be counted as a genuine proof.
    category: str = "unproved"
    statement_changed: bool = False

    def __post_init__(self):
        # Every non-freeform success path proves the original frozen-head
        # statement, so a proved result with no explicit category is genuine.
        # Freeform passes category=vacuous/refuted explicitly and overrides this.
        if self.proved and self.category == "unproved":
            self.category = "genuine"

    def to_dict(self) -> dict:
        d = self.__dict__.copy()
        return d


@dataclass
class Lemma:
    """One ``have h : prop := by …`` step proposed by the planner."""
    name: str
    statement: str
    hint: str = ""


@dataclass
class Plan:
    """A planner decomposition: intros, ordered lemmas, and a combining tactic."""
    intros: str
    lemmas: list[Lemma]
    main: str
    comment: str = ""

    @classmethod
    def from_dict(cls, data: dict) -> "Plan":
        lemmas_raw = data.get("lemmas") or []
        if not isinstance(lemmas_raw, list):
            raise ProofError("planner returned non-list `lemmas`")
        seen: set[str] = set()
        lemmas: list[Lemma] = []
        for i, item in enumerate(lemmas_raw):
            if not isinstance(item, dict):
                raise ProofError(f"lemma #{i} is not a JSON object")
            name = (item.get("name") or "").strip()
            stmt = (item.get("statement") or "").strip()
            if not name or not stmt:
                raise ProofError(
                    f"lemma #{i} is missing a name or statement: {item!r}")
            if name in seen:
                raise ProofError(f"duplicate lemma name {name!r}")
            seen.add(name)
            lemmas.append(Lemma(name=name, statement=stmt,
                                hint=(item.get("hint") or "").strip()))
        return cls(
            intros=(data.get("intros") or ""),
            lemmas=lemmas,
            main=(data.get("main") or ""),
            comment=(data.get("comment") or ""),
        )


# --------------------------------------------------------------------------
# File surgery
# --------------------------------------------------------------------------


def split_theorem(source: str) -> tuple[str, str]:
    """Return ``(head, body)`` where *head* ends at `:= by` and *body* is the
    current proof. Raises if the file has no `:= by`."""
    m = _BY_RE.search(source)
    if m is None:
        raise ProofError("source has no `:= by` to attach a proof to")
    return source[:m.end()], source[m.end():]


_FROM_EXTERNAL_RE = re.compile(r'fromExternal\s+GeoIR\s+"([^"]*)"', re.DOTALL)


def extract_geoir(source: str) -> str | None:
    """Pull the embedded GeoIR program out of a `fromExternal GeoIR "…"` theorem
    file, so the CAS-certificate stage can run even without an external
    ``geoir_map``. Returns ``None`` if the file is not a `fromExternal` theorem."""
    m = _FROM_EXTERNAL_RE.search(source)
    return m.group(1).strip() if m else None


_PT_NEQ_RE = re.compile(r"pt_neq\s+([A-Za-z][A-Za-z0-9_]*)\s+([A-Za-z][A-Za-z0-9_]*)")


def pt_neq_nondeg_factors(ir_src: str | None) -> list[dict]:
    """Extract the problem's ``pt_neq`` non-degeneracy assumptions as saturation
    factors for the CAS hammer.

    ``pt_neq X Y`` is defined as ``(X.x-Y.x)^2 + (X.y-Y.y)^2 ≠ 0``; that squared
    distance is exactly the multiplier that saturates a point-construction
    sub-goal past its spurious coincidence (X=Y). Returned as
    ``[{"name": "pt_neq X Y", "factor": "(X.x - Y.x)^2 + (X.y - Y.y)^2"}]`` so
    ``cofactor_certificate`` can auto-saturate and cite the hypothesis by TYPE
    (``‹pt_neq X Y›``). The model never has to discover the saturation itself.
    """
    if not ir_src:
        return []
    seen: set[tuple[str, str]] = set()
    out: list[dict] = []
    for a, b in _PT_NEQ_RE.findall(ir_src):
        if (a, b) in seen:
            continue
        seen.add((a, b))
        out.append({"name": f"pt_neq {a} {b}",
                    "factor": f"({a}.x - {b}.x)^2 + ({a}.y - {b}.y)^2"})
    return out


_FENCE_RE = re.compile(r"^```[a-zA-Z0-9]*\n(.*)\n```\s*$", re.DOTALL)
# The main theorem's asserted type, up to `:= by`/`:=`. Captures an optional
# leading `¬` so a refutation (negated goal) is distinguishable from the
# positive original.
_MAIN_GOAL_RE = re.compile(
    r'(?:theorem|lemma)\s+\S+\s*:\s*(¬)?\s*\(?\s*fromExternal\s+GeoIR\s+"([^"]*)"',
    re.DOTALL)


def _strip_code_fence(text: str) -> str:
    """Drop a single surrounding ```lang … ``` fence a model may wrap a file in."""
    m = _FENCE_RE.match(text.strip())
    return m.group(1) if m else text


# A concrete, PROVEN recipe for refuting a `fromExternal GeoIR "…"` statement,
# distilled from a working sorry-free refutation. Without it the model wastes
# rounds rediscovering how `fromExternal` elaborates and the IR→Lean predicate
# names (`parallel`→`isParallel`, `noncollinear`→`not_collinear`, …).
_REFUTE_RECIPE = """\
Instead, REPLACE the theorem with its NEGATION and prove that (keep the EXACT
same embedded GeoIR string):

  theorem <id>_is_false : ¬ (fromExternal GeoIR "…same string…") := by

`fromExternal GeoIR "point A ; point B ; … ; assume H1 ; … ; prove G"`
elaborates to `∀ (A B … : Point), H1 → H2 → … → G`. So refute it like this:

  intro h
  have hgoal := h
    (Point.mk (xA : ℝ) yA) (Point.mk (xB : ℝ) yB) …   -- ALL points, IN ORDER
    (by unfold <def>; norm_num)                          -- one proof per hypothesis, IN ORDER
    …
  -- hgoal : <the goal predicate applied to the witnesses>
  unfold <goal_def> at hgoal
  norm_num at hgoal          -- closes False (the witness violates the goal)

Use EXACT rational witness coordinates (from the counterexample above, snapped to
nearby exact rationals) so every `norm_num` closes. The IR keywords map to these
underlying Lean defs — `unfold` the RIGHT name:
  noncollinear→not_collinear   collinear→collinear   parallel→isParallel
  perp→isPerp   cong→lengthEq   equidist O A B→equidistFrom (→lengthEq)
  between X Y Z→is_between X Y Z  (= collinear Y X Z ∧ dot_product X Y Z < 0;
     split with `constructor`)
  concyclic P Q R S O→on_circumcircle  (a chain of `lengthEq`s combined with
     `And.intro`)
For each hypothesis proof: `unfold <def>; norm_num`; for a conjunction use
`constructor`/`And.intro` and discharge each conjunct with `unfold …; norm_num`.
Do NOT use `change`; `unfold` the exact def name then `norm_num`."""


def classify_freeform_outcome(original: str, produced: str,
                              verdict: str | None) -> tuple[str, bool]:
    """Classify a compiled, sorry-free freeform result against the ORIGINAL stub.

    Returns ``(category, statement_changed)`` where category is
    ``genuine`` | ``vacuous`` | ``refuted``. A theorem asserting
    ``¬ (fromExternal GeoIR "…")`` (or any change to the embedded GeoIR
    predicate) is a refutation; a preserved statement discharged from
    contradictory hypotheses (model-finder said ``vacuous``, or the proof goes
    through ``exfalso``/``absurd``/``False.elim``) is vacuous; otherwise the
    original was proved genuinely.
    """
    orig_pred = extract_geoir(original)
    mains = _MAIN_GOAL_RE.findall(produced)
    # Prefer the theorem whose predicate matches the original stub's.
    matched = None
    for neg, pred in mains:
        if orig_pred is not None and " ".join(pred.split()) == \
                " ".join(orig_pred.split()):
            matched = (neg, pred)
            break
    if matched is None and mains:
        matched = mains[-1]

    if matched is not None and matched[0]:            # asserted `¬ (fromExternal …)`
        return "refuted", True
    if matched is None:                               # no fromExternal goal survives
        return "refuted", True
    # Positive statement preserved. It is vacuous ONLY when the model-finder
    # judged the premises contradictory — NOT merely because the proof text
    # contains `exfalso`/`absurd`/`False.elim`, which genuine proofs routinely
    # use in local sub-lemmas (e.g. to prove a coordinate ≠ 0). Scanning for
    # those tactics mislabels genuine multi-lemma proofs (e.g. IMO_2010_p4) as
    # vacuous, so the model-finder verdict is the sole authority here.
    if verdict == "vacuous":
        return "vacuous", False
    return "genuine", False


def _cas_worker(ir_src: str, problem_id: str, q) -> None:
    """Child-process entry: run the CAS certificate search and ship the result."""
    try:
        from GeoCert.certify import certify
        c = certify(ir_src, problem_id)
        q.put((c.proved, c.tactic, c.lean_file))
    except Exception:                                    # noqa: BLE001
        q.put(None)


def cas_certify_timeout(ir_src: str, problem_id: str, timeout: int = 60):
    """Run GeoCert's CAS certificate search under a hard wall-clock cap, in
    a separate process. sympy Gröbner can blow up (we have killed runaways that
    spun for days); a CAS shot must never hang the cascade. Returns the tuple
    ``(proved, tactic, lean_file)`` or ``None`` on timeout/error."""
    import multiprocessing as mp
    ctx = mp.get_context("spawn")
    q = ctx.Queue()
    p = ctx.Process(target=_cas_worker, args=(ir_src, problem_id, q))
    p.start()
    p.join(timeout)
    if p.is_alive():
        p.terminate()
        p.join()
        return None
    try:
        return q.get_nowait()
    except Exception:                                    # noqa: BLE001
        return None


def _indent_proof(proof: str) -> str:
    """Normalise a model-returned tactic block: drop a leading `by`, ensure
    every non-blank line is indented at least two spaces."""
    text = proof.strip()
    if text.startswith("by\n"):
        text = text[3:]
    elif text == "by":
        text = ""
    out = []
    for line in text.splitlines():
        if not line.strip():
            out.append("")
        elif line[:1] in (" ", "\t"):
            out.append(line)
        else:
            out.append("  " + line)
    return "\n".join(out)


def splice_proof(head: str, proof: str) -> str:
    """Glue a fresh proof block onto the theorem head."""
    return head.rstrip() + "\n" + _indent_proof(proof) + "\n"


def _indent_block(text: str, prefix: str = "  ") -> str:
    """Re-indent a model-returned tactic block to sit at *prefix* depth.

    Drops a leading ``by`` if present, normalises so the leftmost non-blank
    line is exactly *prefix*-indented while preserving relative indentation
    of deeper lines (e.g. inside nested `case`s). Blank lines stay blank.
    Returns the empty string for an all-blank input.
    """
    text = text.strip("\n").rstrip()
    if not text:
        return ""
    if text.startswith("by\n"):
        text = text[3:]
    elif text.strip() == "by":
        return ""
    lines = text.splitlines()
    indents = [len(l) - len(l.lstrip(" \t")) for l in lines if l.strip()]
    if not indents:
        return ""
    base = min(indents)
    out: list[str] = []
    for line in lines:
        if not line.strip():
            out.append("")
        else:
            out.append(prefix + line[base:])
    return "\n".join(out)


def assemble_decomposed(
        head: str, plan: Plan, lemma_proofs: dict[str, str],
        *, placeholder: str = "sorry"
) -> tuple[str, dict[str, tuple[int, int]]]:
    """Splice a planned decomposition onto *head*.

    Returns ``(source, ranges)`` where *ranges* maps each lemma name to the
    1-indexed ``(start_line, end_line)`` span its ``have`` block occupies in
    *source* — used to attribute Lean errors back to a specific lemma. A
    missing lemma proof is filled with *placeholder* (``sorry`` by default) so
    the splice still parses.
    """
    head = head.rstrip()
    head_line_count = head.count("\n") + 1
    body_lines: list[str] = []

    intros = _indent_block(plan.intros, prefix="  ")
    if intros:
        body_lines.extend(intros.splitlines())

    ranges: dict[str, tuple[int, int]] = {}
    for lemma in plan.lemmas:
        start = head_line_count + len(body_lines) + 1
        body_lines.append(f"  have {lemma.name} : {lemma.statement} := by")
        proof_text = lemma_proofs.get(lemma.name, placeholder)
        proof_indented = _indent_block(proof_text, prefix="    ")
        if not proof_indented:
            proof_indented = "    " + placeholder
        body_lines.extend(proof_indented.splitlines())
        ranges[lemma.name] = (start, head_line_count + len(body_lines))

    main = _indent_block(plan.main, prefix="  ")
    if main:
        body_lines.extend(main.splitlines())
    elif not plan.lemmas:
        body_lines.append("  " + placeholder)

    full = head + "\n" + "\n".join(body_lines) + "\n"
    return full, ranges


_LEAN_ERR_LINE = re.compile(r"\.lean:(\d+):", re.MULTILINE)


def _failing_lemma_from_output(
        output: str, ranges: dict[str, tuple[int, int]]) -> str | None:
    """Return the name of the first lemma whose ``have`` block contains an
    error line in *output*, or ``None`` if no error matches any range (the
    failure is in `intros` or `main`)."""
    for m in _LEAN_ERR_LINE.finditer(output):
        line = int(m.group(1))
        for name, (start, end) in ranges.items():
            if start <= line <= end:
                return name
    return None


# --------------------------------------------------------------------------
# Backends — one cached conversation each (mirrors GeoIR.LLM.client)
# --------------------------------------------------------------------------


class _APIBackend:
    def __init__(self, model: str, api_key: str | None, max_tokens: int,
                 system_text: str, schema: dict = _PROOF_SCHEMA):
        try:
            import anthropic
        except ModuleNotFoundError as e:  # pragma: no cover
            raise ProofError(
                "the `anthropic` package is required for the api backend; "
                "install it with `pip install anthropic`") from e
        self._anthropic = anthropic
        self.client = anthropic.Anthropic(api_key=api_key)
        self.model = model
        self.max_tokens = max_tokens
        self.schema = schema
        self._system = [{
            "type": "text", "text": system_text,
            "cache_control": {"type": "ephemeral"},
        }]
        self.messages: list[dict] = []

    def ask(self, user_text: str) -> dict:
        self.messages.append({"role": "user", "content": user_text})
        try:
            resp = self.client.messages.create(
                model=self.model, max_tokens=self.max_tokens,
                system=self._system, messages=self.messages,
                thinking={"type": "adaptive"},
                output_config={
                    "format": {"type": "json_schema", "schema": self.schema}
                },
            )
        except self._anthropic.APIError as e:  # pragma: no cover - network
            raise ProofError(f"Claude API error: {e}") from e
        text = next((b.text for b in resp.content if b.type == "text"), "")
        if not text:
            raise ProofError("model returned no text content")
        self.messages.append({"role": "assistant", "content": text})
        obj = _extract_json_object(text)
        if obj is None:
            raise ProofError(f"model returned invalid JSON: {text[:200]}")
        return obj


class _OpenAICompatBackend:
    """One cached conversation against any OpenAI-compatible chat endpoint.

    A single class serves every provider in :mod:`GeoIR.LLM.providers`
    (DeepSeek, Xiaomi MiMo, …); they differ only in the
    :class:`~GeoIR.LLM.providers.Provider` config passed in (endpoint, key env
    var, token cap). JSON mode plus the per-schema format hint the CLI backend
    uses (which also satisfies JSON mode's "must mention json" rule) stand in
    for the Anthropic-only schema enforcement. Rate-limit replies are retried
    with exponential backoff + jitter, mirroring the translator's backend.
    """

    def __init__(self, provider: Provider, model: str, api_key: str | None,
                 max_tokens: int, system_text: str, *,
                 format_hint: str = _CLI_FORMAT_HINT):
        try:
            import openai
        except ModuleNotFoundError as e:  # pragma: no cover
            raise ProofError(
                f"the `openai` package is required for the {provider.name} "
                "backend; install it with `pip install openai`") from e
        self._openai = openai
        self.provider = provider
        key = api_key or os.environ.get(provider.api_key_env)
        if not key:
            raise ProofError(
                f"the {provider.name} backend needs a key; "
                f"set {provider.api_key_env}")
        self.client = openai.OpenAI(api_key=key, base_url=provider.base_url)
        self.model = model
        self.max_tokens = min(max_tokens, provider.max_tokens)
        self.messages: list[dict] = [
            {"role": "system", "content": system_text + format_hint}]

    def _is_rate_limit(self, e: Exception) -> bool:
        if isinstance(e, getattr(self._openai, "RateLimitError", ())):
            return True
        msg = str(e).lower()
        return any(h in msg for h in _RATE_LIMIT_HINTS)

    def _create(self):
        return self.client.chat.completions.create(
            model=self.model, max_tokens=self.max_tokens,
            messages=self.messages,
            response_format={"type": "json_object"},
        )

    def ask(self, user_text: str) -> dict:
        self.messages.append({"role": "user", "content": user_text})
        resp = None
        for attempt in range(_RATE_LIMIT_MAX_RETRIES + 1):
            try:
                resp = self._create()
                break
            except self._openai.OpenAIError as e:  # pragma: no cover - network
                if self._is_rate_limit(e) and attempt < _RATE_LIMIT_MAX_RETRIES:
                    delay = min(_RATE_LIMIT_BASE_DELAY * (2 ** attempt),
                                _RATE_LIMIT_MAX_DELAY) + random.uniform(0, 1)
                    time.sleep(delay)
                    continue
                raise ProofError(f"{self.provider.name} API error: {e}") from e
        text = resp.choices[0].message.content or ""
        if not text:
            raise ProofError("model returned no text content")
        self.messages.append({"role": "assistant", "content": text})
        obj = _extract_json_object(text)
        if obj is None:
            raise ProofError(f"model returned invalid JSON: {text[:200]}")
        return obj


class _CLIBackend:
    def __init__(self, model: str, system_text: str, *, timeout: int = 240,
                 executable: str = "claude",
                 format_hint: str = _CLI_FORMAT_HINT):
        self.exe = shutil.which(executable)
        if self.exe is None:
            raise ProofError(
                f"the `{executable}` CLI was not found on PATH; install "
                "Claude Code or set ANTHROPIC_API_KEY to use the api backend")
        self.model = model
        self.system_text = system_text
        self.timeout = timeout
        self.format_hint = format_hint
        self.session_id: str | None = None

    def ask(self, user_text: str) -> dict:
        cmd = [self.exe, "-p", "--output-format", "json", "--model", self.model]
        if self.session_id:
            cmd += ["--resume", self.session_id]
        else:
            cmd += ["--system-prompt", self.system_text]
        try:
            proc = subprocess.run(
                cmd, input=user_text + self.format_hint,
                capture_output=True, text=True, timeout=self.timeout)
        except subprocess.TimeoutExpired as e:
            raise ProofError(
                f"claude CLI timed out after {self.timeout}s") from e
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip()
            raise ProofError(f"claude CLI failed: {detail}")
        try:
            envelope = json.loads(proc.stdout)
        except json.JSONDecodeError as e:
            raise ProofError(
                f"claude CLI returned non-JSON output: {proc.stdout[:200]}"
            ) from e
        if envelope.get("is_error"):
            raise ProofError(f"claude CLI error: {envelope.get('result')}")
        self.session_id = envelope.get("session_id") or self.session_id
        obj = _extract_json_object(envelope.get("result", ""))
        if obj is None:
            raise ProofError(
                "claude CLI did not return a JSON object: "
                f"{envelope.get('result', '')[:200]}")
        return obj



# --------------------------------------------------------------------------
# The agent
# --------------------------------------------------------------------------


def _trim_output(output: str, limit: int = 4000) -> str:
    """Lean output can be long; keep the head (where the first error lives)."""
    output = output.strip()
    return output if len(output) <= limit else output[:limit] + "\n…(truncated)"


class GeoProver:
    """Searches for a Lean proof of a GeoFormalizer-generated theorem."""

    def __init__(self, *, model: str | None = DEFAULT_MODEL,
                 api_key: str | None = None, max_attempts: int = 4,
                 max_tokens: int = 16000, backend: str = "auto",
                 timeout: int = 240, lean_timeout: int = 300):
        self.model = model or DEFAULT_MODEL
        self.max_attempts = max(1, max_attempts)
        self.max_tokens = max_tokens
        self.timeout = timeout
        self.lean_timeout = lean_timeout
        self._api_key = api_key
        self._system_text = build_system_prompt()
        self._planner_system_text = build_planner_prompt()
        self._grind_planner_system_text = build_grind_planner_prompt()
        self._subprover_system_text = build_subprover_prompt()
        self._feedback_system_text = build_feedback_prompt()
        self._freeform_system_text = build_freeform_prompt()
        self._cc_planner_system_text = build_cc_planner_prompt()

        if backend == "auto":
            backend = "api" if (api_key or os.environ.get("ANTHROPIC_API_KEY")
                                ) else "cli"
        self._provider = get_provider(backend)
        if backend not in ("api", "cli") and self._provider is None:
            raise ProofError(
                f"unknown backend {backend!r}; expected auto/api/cli or one "
                f"of {provider_names()}")
        self.backend = backend
        # The claude default model id leaks in through `model or DEFAULT_MODEL`;
        # swap it for the provider's default unless the caller picked a model.
        if self._provider is not None and self.model.startswith("claude"):
            self.model = self._provider.default_model
        self._make_backend()  # surface config errors eagerly

    def _make_backend(self, system_text: str | None = None,
                      schema: dict = _PROOF_SCHEMA,
                      fields: tuple[str, ...] = _PROOF_FIELDS,
                      max_tokens: int | None = None):
        system_text = system_text if system_text is not None else self._system_text
        mt = max_tokens or self.max_tokens
        if self.backend == "api":
            return _APIBackend(self.model, self._api_key, mt,
                               system_text, schema=schema)
        if self._provider is not None:
            return _OpenAICompatBackend(self._provider, self.model,
                                        self._api_key, mt,
                                        system_text,
                                        format_hint=_cli_format_hint(fields))
        return _CLIBackend(self.model, system_text, timeout=self.timeout,
                           format_hint=_cli_format_hint(fields))

    def _make_planner_backend(self):
        return self._make_backend(self._planner_system_text,
                                  schema=_PLAN_SCHEMA, fields=_PLAN_FIELDS)

    def _make_grind_planner_backend(self):
        return self._make_backend(self._grind_planner_system_text,
                                  schema=_PLAN_SCHEMA, fields=_PLAN_FIELDS)

    def _make_cc_planner_backend(self):
        # The claude-code advisory planner speaks EuclideanSpace/ToPoly, not
        # the old Point-structure IR of build_planner_prompt.
        return self._make_backend(self._cc_planner_system_text,
                                  schema=_PLAN_SCHEMA, fields=_PLAN_FIELDS)

    def _make_subprover_backend(self):
        return self._make_backend(self._subprover_system_text,
                                  schema=_PROOF_SCHEMA, fields=_PROOF_FIELDS)

    def _make_feedback_backend(self):
        return self._make_backend(self._feedback_system_text,
                                  schema=_FEEDBACK_SCHEMA, fields=_FEEDBACK_FIELDS)

    def _make_freeform_backend(self):
        # Whole-file answers from a reasoning model (deepseek-v4-pro) can consume
        # a large chunk of the token budget on chain-of-thought before the file;
        # give it the provider ceiling so the answer never comes back truncated
        # (the backend clamps to the provider max anyway).
        return self._make_backend(self._freeform_system_text,
                                  schema=_FREEFORM_SCHEMA,
                                  fields=_FREEFORM_FIELDS, max_tokens=65536)

    # -- internals ---------------------------------------------------------
    def _check_candidate(self, candidate: str, problem_id: str):
        """Write a candidate to a temp file beside the project and Lean-check
        it (so its imports resolve through the same lake env)."""
        root = project_root()
        with tempfile.NamedTemporaryFile(
                "w", suffix=".lean", prefix=f"geoprover_{problem_id}_",
                dir=root, delete=False, encoding="utf-8") as fh:
            fh.write(candidate)
            tmp = Path(fh.name)
        try:
            return check_file(tmp, problem_id, root=root, isolated=True,
                              timeout=self.lean_timeout)
        finally:
            tmp.unlink(missing_ok=True)

    # -- public API --------------------------------------------------------
    def prove_file(self, lean_file: str | Path, problem_id: str = "", *,
                   write_back: bool = True, out_path: str | Path | None = None,
                   log=lambda *_: None) -> ProofResult:
        """Prove the theorem in `lean_file`, iterating up to `max_attempts`.

        On success the proven file is saved and ``ProofResult.lean_file`` points
        at it: to ``out_path`` if given, otherwise the input file is rewritten
        in place (unless ``write_back=False``, which writes nothing). On failure
        nothing is written and the input is left untouched.
        """
        lean_file = Path(lean_file)
        out_path = Path(out_path) if out_path is not None else None
        problem_id = problem_id or lean_file.stem
        source = lean_file.read_text(encoding="utf-8")
        head, _ = split_theorem(source)

        backend = self._make_backend()    # fresh conversation per problem
        user = (f"Prove this theorem. Return the proof block.\n\n```lean\n"
                f"{source}\n```")

        history: list[dict] = []
        last = ProofResult(problem_id, str(lean_file), False, "error", "", 0)
        for attempt in range(1, self.max_attempts + 1):
            data = backend.ask(user)
            proof = (data.get("proof") or "").strip()
            comment = data.get("comment", "")
            candidate = splice_proof(head, proof)
            res = self._check_candidate(candidate, problem_id)
            log(f"  [attempt {attempt}] {res.status}: {res.message}")
            history.append({"attempt": attempt, "status": res.status,
                            "message": res.message, "proof": proof,
                            "comment": comment})
            saved_to = str(lean_file)
            if res.status == "solved":
                if out_path is not None:
                    out_path.parent.mkdir(parents=True, exist_ok=True)
                    out_path.write_text(candidate, encoding="utf-8")
                    saved_to = str(out_path)
                elif write_back:
                    lean_file.write_text(candidate, encoding="utf-8")
            last = ProofResult(
                problem_id, saved_to, res.status == "solved",
                res.status, proof, attempt, comment, res.message,
                _trim_output(res.output), history)
            if res.status == "solved":
                return last
            user = (
                "Lean did not accept that proof.\n\n"
                f"status: {res.status}\n"
                f"Lean output:\n```\n{_trim_output(res.output)}\n```\n\n"
                "Return a corrected full proof block as a JSON object with the "
                "same fields.")
        return last

    # -- model-driven feedback mode (numina proof-agent style) -------------
    def prove_file_feedback(self, lean_file: str | Path, problem_id: str = "", *,
                            write_back: bool = True,
                            out_path: str | Path | None = None,
                            max_rounds: int = 24, geoir: str | None = None,
                            log=lambda *_: None) -> ProofResult:
        """Prove by a single model-driven conversation that owns the WHOLE proof
        and iterates against live Lean goal-state feedback (numina-lean-agent's
        proof-agent loop, adapted to coordinate geometry).

        The contrast with :meth:`prove_file_agentic`: there a planner decomposes
        and a fixed grind ladder closes the leaves, so the hard polynomial core
        — when grind cannot close it — surfaces as an error on the theorem head,
        gets attributed to ``main`` (outside any ``have``), and triggers a
        *re-plan* rather than ever being handed to the model. Here there is no
        planner and no grind gate: every round the model sees the full goal
        state, decomposes with its own ``have``s, and writes the closing tactic
        (`linear_combination`/`nlinarith`/`ring`) for the core identity itself.

        Loops up to *max_rounds* (default 24, vs the agentic mode's 3 model
        retries). On success the proven file is written like the other modes.
        """
        lean_file = Path(lean_file)
        out_path = Path(out_path) if out_path is not None else None
        problem_id = problem_id or lean_file.stem
        source = lean_file.read_text(encoding="utf-8")
        head, _ = split_theorem(source)
        ir_src = geoir or extract_geoir(source)

        geo_block = (f"\n\nThe GeoIR this theorem was generated from (the point "
                     f"constructions, loci, and the goal) — use it to see which "
                     f"coordinate relations hold:\n{ir_src}\n" if ir_src else "")
        base_task = (
            f"Prove this Lean theorem. You have up to {max_rounds} rounds; after "
            f"each attempt I run Lean and return the full goal state + diagnostics "
            f"so you can revise. Decompose with `have` polynomial sub-equalities "
            f"and close each (ring / linear_combination / nlinarith / field_simp)."
            f"{geo_block}\n```lean\n{source}\n```")

        # A long feedback loop makes the OpenAI-compat conversation grow without
        # bound; a reasoning model (deepseek-v4-pro) then spends its whole token
        # budget re-reading history and returns empty ("no text content"). So we
        # cap the live conversation and, on an empty reply or every _CTX_RESET
        # rounds, start a fresh backend re-seeded with the best proof so far +
        # last goal state — the numina proof-agent works from a compact tmp file
        # rather than an ever-growing chat, for the same reason.
        _CTX_RESET = 6

        def _reseed(best_proof: str, last_output: str) -> str:
            block = (f"\n\nYour best attempt so far:\n```lean\n{best_proof}\n```\n\n"
                     f"Lean output on it (goal state + diagnostics):\n```\n"
                     f"{_trim_output(last_output, 6000)}\n```\n\nContinue from here: "
                     f"keep the steps that compiled, fix the smallest unsolved "
                     f"sub-goal, return the complete proof body."
                     if best_proof else "")
            return base_task + block

        backend = self._make_feedback_backend()
        user = base_task
        history: list[dict] = []
        last = ProofResult(problem_id, str(lean_file), False, "error", "", 0)
        best_proof, last_output, empty_streak = "", "", 0
        skip_reset = False
        for rnd in range(1, max_rounds + 1):
            # Periodic context reset keeps the reasoning model from truncating —
            # but never on the turn right after a tool reply / reseed, which
            # already carries the message the model must read next.
            if rnd > 1 and not skip_reset and (rnd - 1) % _CTX_RESET == 0:
                backend = self._make_feedback_backend()
                user = _reseed(best_proof, last_output)
            skip_reset = False
            try:
                data = backend.ask(user)
            except ProofError as e:
                # Empty/invalid reply (usually reasoning-token exhaustion on a
                # grown context): don't lose the run — reset and retry the round.
                empty_streak += 1
                log(f"  [feedback r{rnd}] backend error ({e}); resetting context")
                history.append({"round": rnd, "status": "backend_error",
                                "message": str(e)})
                if empty_streak >= 3:
                    return last                    # persistent failure, give up
                backend = self._make_feedback_backend()
                user = _reseed(best_proof, last_output)
                skip_reset = True
                continue
            empty_streak = 0
            # CAS-hammer turn: the model asks for a linear_combination certificate
            # for a stuck polynomial equality rather than running Lean this round.
            cas_req = data.get("cas_request")
            if isinstance(cas_req, dict) and cas_req.get("goal"):
                from GeoCert.cofactor import cofactor_certificate
                # Auto-supply the problem's pt_neq non-degeneracy factors so the
                # hammer saturates past spurious coincidences (K=A, …) on its
                # own — the model no longer has to discover the ×|K−A|² trick.
                ok, result = cofactor_certificate(
                    cas_req.get("goal", ""), cas_req.get("hyps") or [],
                    nondeg=pt_neq_nondeg_factors(ir_src))
                log(f"  [feedback r{rnd}] CAS hammer: "
                    f"{'OK ' + result[:60] if ok else 'no cert — ' + result[:60]}")
                history.append({"round": rnd, "status": "cas_request",
                                "goal": cas_req.get("goal", ""),
                                "cas_ok": ok, "cas_result": result})
                if ok:
                    user = (f"CAS hammer result for `{cas_req.get('goal','')}`:\n"
                            f"    {result}\n\nUse this closing tactic for that "
                            f"sub-goal (adjust hypothesis names to those actually "
                            f"in scope), then return the complete proof body.")
                else:
                    user = (f"CAS hammer could NOT certify `{cas_req.get('goal','')}`:"
                            f" {result}\n\nFix the sub-goal statement or supply the "
                            f"missing hypotheses, then try again or return a proof.")
                skip_reset = True
                continue
            proof = (data.get("proof") or "").strip()
            comment = data.get("comment", "")
            if proof:
                best_proof = proof
            candidate = splice_proof(head, proof)
            res = self._check_candidate(candidate, problem_id)
            last_output = res.output
            log(f"  [feedback r{rnd}] {res.status}: {res.message}")
            history.append({"round": rnd, "status": res.status,
                            "message": res.message, "proof": proof,
                            "comment": comment})
            saved_to = str(lean_file)
            if res.status == "solved":
                if out_path is not None:
                    out_path.parent.mkdir(parents=True, exist_ok=True)
                    out_path.write_text(candidate, encoding="utf-8")
                    saved_to = str(out_path)
                elif write_back:
                    lean_file.write_text(candidate, encoding="utf-8")
                return ProofResult(
                    problem_id, saved_to, True, res.status, proof, rnd, comment,
                    res.message, _trim_output(res.output), history)
            last = ProofResult(
                problem_id, saved_to, False, res.status, proof, rnd, comment,
                res.message, _trim_output(res.output), history)
            user = (
                f"Lean rejected that proof (status: {res.status}). Full output "
                f"(goal state + diagnostics):\n```\n{_trim_output(res.output, 6000)}"
                f"\n```\n\nRevise. Keep every step that compiled (split good work "
                f"into proven `have`s), isolate the SMALLEST unsolved sub-goal "
                f"shown above, and close it. Return the complete proof body.")
        return last

    # -- decomposed mode ---------------------------------------------------
    def _initial_sub_message(self, source: str, plan: Plan,
                             lemma: Lemma, earlier: list[Lemma]) -> str:
        """Build the first user turn for a sub-prover."""
        if earlier:
            scope = "\n".join(
                f"    {e.name} : {e.statement}" for e in earlier)
            earlier_block = (
                "Earlier `have`-hypotheses already in scope (you may use them "
                "by name):\n" + scope + "\n\n")
        else:
            earlier_block = (
                "No earlier `have`-hypotheses are in scope.\n\n")
        intros_block = (plan.intros.strip()
                        or "(no `intro` tactics — the goal has no binders)")
        return (
            "Parent theorem (for context):\n```lean\n"
            f"{source}\n```\n\n"
            f"The planner has already issued these intros:\n```\n"
            f"{intros_block}\n```\n\n"
            f"{earlier_block}"
            f"Prove this focused lemma:\n\n"
            f"    have {lemma.name} : {lemma.statement} := by ?\n\n"
            f"Planner's hint: {lemma.hint or '(none)'}\n\n"
            "Return the proof block as a JSON object with fields "
            '"proof" and "comment".')

    def _sub_retry_message(self, lemma: Lemma, output: str) -> str:
        return (
            f"Lean rejected the `have {lemma.name}` block.\n\n"
            f"Lean output:\n```\n{_trim_output(output)}\n```\n\n"
            "Return a corrected proof block as a JSON object with the same "
            "fields.")

    def _replan_message(self, plan: Plan, failing: str | None,
                        output: str) -> str:
        spec = (f"the lemma `{failing}` could not be closed"
                if failing else
                "the error did not land inside any lemma — `intros` or "
                "`main` is wrong, or a lemma is mis-stated")
        prior_lemmas = "\n".join(
            f"  - {l.name} : {l.statement}" for l in plan.lemmas) or "  (none)"
        return (
            f"The previous plan failed: {spec}.\n\n"
            f"Previous lemmas:\n{prior_lemmas}\n\n"
            f"Previous `main`: {plan.main!r}\n\n"
            f"Lean output:\n```\n{_trim_output(output)}\n```\n\n"
            "Return a fresh plan as a JSON object with the same fields. "
            "Split the offending lemma further, restate it more simply, or "
            "move work between `lemmas` and `main`.")

    def prove_file_decomposed(
            self, lean_file: str | Path, problem_id: str = "", *,
            write_back: bool = True, out_path: str | Path | None = None,
            max_replans: int = 2, max_subattempts: int = 3,
            log=lambda *_: None) -> ProofResult:
        """Prove the theorem by decomposing it into ``have``-lemmas, each
        proved by its own sub-prover conversation.

        Workflow:

        1. A *planner* conversation receives the full source and emits a JSON
           plan: an ``intros`` block, an ordered list of lemmas (name +
           statement + hint), and a final ``main`` tactic that uses them.
        2. For each lemma, a fresh *sub-prover* conversation is asked to
           supply the tactic block for `have <name> : <statement> := by …`.
           Sub-provers see only their focused lemma (with the parent source
           and earlier lemmas as context).
        3. The full file is assembled and Lean-checked. If Lean fails:

           * If the error sits inside a specific ``have`` block, that
             sub-prover is asked to retry — its own conversation continues
             so it sees its previous attempt. Up to *max_subattempts* per
             lemma per plan.
           * Otherwise (or if local retries are exhausted) the planner is
             re-asked with the failure context. Up to *max_replans*
             additional plans are tried.

        On success the proven file is written (to *out_path* if given, else
        the input is rewritten unless ``write_back=False``).
        """
        lean_file = Path(lean_file)
        out_path = Path(out_path) if out_path is not None else None
        problem_id = problem_id or lean_file.stem
        source = lean_file.read_text(encoding="utf-8")
        head, _ = split_theorem(source)

        planner = self._make_planner_backend()
        planner_user = (
            "Decompose this theorem into a plan (intros, ordered `have` "
            "lemmas, and a combining `main` tactic). If the goal is a "
            "one-liner, an empty `lemmas` list is fine — put the full proof "
            "in `main`.\n\n```lean\n"
            f"{source}\n```")

        history: list[dict] = []
        last_candidate = ""
        last_proof_text = ""
        last_res = None
        last_plan: Plan | None = None

        for replan in range(max_replans + 1):
            try:
                plan_data = planner.ask(planner_user)
                plan = Plan.from_dict(plan_data)
            except ProofError as e:
                # A malformed reply (bad JSON) or an invalid plan is a failed
                # attempt, not a fatal error: re-ask the planner instead of
                # aborting the whole problem.
                history.append({"kind": "planner_error", "replan": replan,
                                "error": str(e)})
                log(f"  [plan {replan}] planner failed: {e}")
                planner_user = (
                    f"Your previous response was rejected: {e}. Return a "
                    "corrected JSON plan with the same fields.")
                continue

            last_plan = plan
            log(f"  [plan {replan}] {len(plan.lemmas)} lemma(s); "
                f"{plan.comment}")
            history.append({"kind": "plan", "replan": replan,
                            "intros": plan.intros, "main": plan.main,
                            "comment": plan.comment,
                            "lemmas": [{"name": l.name,
                                        "statement": l.statement,
                                        "hint": l.hint}
                                       for l in plan.lemmas]})

            # Sub-prover pass: one conversation per lemma, sequential.
            sub_provers: dict[str, _APIBackend | _CLIBackend] = {}
            lemma_proofs: dict[str, str] = {}
            for i, lemma in enumerate(plan.lemmas):
                sp = self._make_subprover_backend()
                sub_provers[lemma.name] = sp
                msg = self._initial_sub_message(
                    source, plan, lemma, plan.lemmas[:i])
                try:
                    data = sp.ask(msg)
                    proof = (data.get("proof") or "").strip()
                    comment = data.get("comment", "")
                except ProofError as e:
                    # A malformed reply (e.g. an unescaped multi-line proof in
                    # the JSON) is a failed attempt, not fatal: leave the lemma
                    # empty so assembly inserts a placeholder, Lean flags it, and
                    # the local sub-retry / re-plan loop takes over.
                    proof, comment = "", f"sub-prover error: {e}"
                lemma_proofs[lemma.name] = proof
                history.append({
                    "kind": "subprover_initial", "replan": replan,
                    "lemma": lemma.name, "proof": proof, "comment": comment})
                log(f"  [plan {replan}] sub-prover[{lemma.name}] initial: "
                    f"{comment}")

            # Assembly + Lean check loop, with local retries on the failing
            # lemma. We re-check after each local retry; if no progress, fall
            # through to a re-plan.
            retries_used: dict[str, int] = {l.name: 0 for l in plan.lemmas}
            assembly_attempt = 0
            while True:
                assembly_attempt += 1
                candidate, ranges = assemble_decomposed(
                    head, plan, lemma_proofs)
                last_candidate = candidate
                last_proof_text = candidate[len(head):].lstrip("\n").rstrip()
                res = self._check_candidate(candidate, problem_id)
                last_res = res
                log(f"  [plan {replan}/asm {assembly_attempt}] "
                    f"{res.status}: {res.message}")
                history.append({
                    "kind": "assembly", "replan": replan,
                    "attempt": assembly_attempt, "status": res.status,
                    "message": res.message})

                if res.status == "solved":
                    saved_to = str(lean_file)
                    if out_path is not None:
                        out_path.parent.mkdir(parents=True, exist_ok=True)
                        out_path.write_text(candidate, encoding="utf-8")
                        saved_to = str(out_path)
                    elif write_back:
                        lean_file.write_text(candidate, encoding="utf-8")
                    return ProofResult(
                        problem_id, saved_to, True, res.status,
                        last_proof_text, replan + 1, plan.comment,
                        res.message, _trim_output(res.output), history)

                failing = _failing_lemma_from_output(res.output, ranges)
                if failing is None:
                    log(f"  [plan {replan}] error not in any lemma — "
                        "escalating to re-plan")
                    break
                if retries_used[failing] >= max_subattempts:
                    log(f"  [plan {replan}] sub-prover[{failing}] exhausted "
                        f"({max_subattempts} retries) — escalating to re-plan")
                    break

                retries_used[failing] += 1
                lemma = next(l for l in plan.lemmas if l.name == failing)
                sp = sub_provers[failing]
                try:
                    data = sp.ask(self._sub_retry_message(lemma, res.output))
                    lemma_proofs[failing] = (data.get("proof") or "").strip()
                    comment = data.get("comment", "")
                except ProofError as e:
                    # Spend this retry but keep the prior attempt; once retries
                    # are exhausted the loop escalates to a re-plan.
                    comment = f"sub-prover retry error: {e}"
                    log(f"  [plan {replan}] sub-prover[{failing}] retry "
                        f"errored: {e}; keeping prior attempt")
                history.append({
                    "kind": "subprover_retry", "replan": replan,
                    "lemma": failing,
                    "attempt": retries_used[failing],
                    "proof": lemma_proofs[failing], "comment": comment})

            # Out of the inner loop: prepare the re-plan message for the next
            # outer iteration (if any remain).
            if replan < max_replans:
                failing_at_break = _failing_lemma_from_output(
                    last_res.output if last_res else "", ranges)
                planner_user = self._replan_message(
                    plan, failing_at_break,
                    last_res.output if last_res else "")

        # Exhausted all replans.
        status = last_res.status if last_res else "error"
        msg = last_res.message if last_res else "no Lean check succeeded"
        out = _trim_output(last_res.output) if last_res else ""
        return ProofResult(
            problem_id, str(lean_file), False, status, last_proof_text,
            max_replans + 1, last_plan.comment if last_plan else "",
            msg, out, history)

    # -- grind-oriented decomposition (method M) ---------------------------
    def prove_file_grind_decomposed(
            self, lean_file: str | Path, problem_id: str = "", *,
            write_back: bool = True, out_path: str | Path | None = None,
            max_replans: int = 2, log=lambda *_: None) -> ProofResult:
        """Prove by decomposing into subgoals a *symbolic* tactic discharges.

        A grind-planner emits a plan whose ``have`` lemmas are STATEMENTS ONLY;
        each is closed by a fixed symbolic ladder (:func:`_grind_closer`) — no
        LLM sub-prover. The LLM only chooses the decomposition; ``grind`` /
        ``nlinarith`` / ``positivity`` do the proving. A failed assembly triggers
        a re-plan (up to *max_replans*). This is the paper's central proof-side
        method: decomposing into grind-solvable subgoals, rather than proving the
        whole theorem with one tactic or with free-form LLM steps.
        """
        lean_file = Path(lean_file)
        out_path = Path(out_path) if out_path is not None else None
        problem_id = problem_id or lean_file.stem
        source = lean_file.read_text(encoding="utf-8")
        head, _ = split_theorem(source)

        planner = self._make_grind_planner_backend()
        planner_user = (
            "Decompose this theorem into grind-solvable subgoals: an `intros` "
            "block, ordered `have` lemmas as STATEMENTS ONLY (no proofs — each "
            "is closed automatically by a symbolic tactic ladder), and an "
            "optional combining `main`. If the whole goal is already one "
            "polynomial identity, return an empty `lemmas` list and empty "
            "`main`.\n\n```lean\n"
            f"{source}\n```")

        closer = _grind_closer()
        history: list[dict] = []
        last_proof_text = ""
        last_res = None
        last_plan: Plan | None = None

        for replan in range(max_replans + 1):
            try:
                plan_data = planner.ask(planner_user)
                plan = Plan.from_dict(plan_data)
            except ProofError as e:
                history.append({"kind": "planner_error", "replan": replan,
                                "error": str(e)})
                log(f"  [grind-plan {replan}] planner failed: {e}")
                planner_user = (
                    f"Your previous response was rejected: {e}. Return a "
                    "corrected JSON plan with the same fields.")
                continue

            last_plan = plan
            log(f"  [grind-plan {replan}] {len(plan.lemmas)} subgoal(s); "
                f"{plan.comment}")
            history.append({"kind": "plan", "replan": replan,
                            "intros": plan.intros, "main": plan.main,
                            "comment": plan.comment,
                            "lemmas": [{"name": l.name, "statement": l.statement,
                                        "hint": l.hint} for l in plan.lemmas]})

            # The core of method M: discharge every subgoal — and, when the
            # planner gives no `main`, the remaining goal — with the fixed
            # symbolic ladder. The LLM never writes a tactic.
            lemma_proofs = {l.name: closer for l in plan.lemmas}
            if not plan.main.strip():
                plan.main = closer
            candidate, ranges = assemble_decomposed(head, plan, lemma_proofs)
            last_proof_text = candidate[len(head):].lstrip("\n").rstrip()
            res = self._check_candidate(candidate, problem_id)
            last_res = res
            log(f"  [grind-plan {replan}] {res.status}: {res.message}")
            history.append({"kind": "assembly", "replan": replan,
                            "status": res.status, "message": res.message})

            if res.status == "solved":
                saved_to = str(lean_file)
                if out_path is not None:
                    out_path.parent.mkdir(parents=True, exist_ok=True)
                    out_path.write_text(candidate, encoding="utf-8")
                    saved_to = str(out_path)
                elif write_back:
                    lean_file.write_text(candidate, encoding="utf-8")
                return ProofResult(
                    problem_id, saved_to, True, res.status, last_proof_text,
                    replan + 1, plan.comment, res.message,
                    _trim_output(res.output), history)

            if replan < max_replans:
                failing = _failing_lemma_from_output(res.output, ranges)
                planner_user = self._replan_message(
                    plan, failing, _trim_output(res.output))

        status = last_res.status if last_res else "error"
        msg = last_res.message if last_res else "no Lean check succeeded"
        out = _trim_output(last_res.output) if last_res else ""
        return ProofResult(
            problem_id, str(lean_file), False, status, last_proof_text,
            max_replans + 1, last_plan.comment if last_plan else "",
            msg, out, history)

    # -- agentic mode (numina-style: grind closes the easy holes, the model
    #    fills the residual with Lean feedback) -----------------------------
    def _agentic_fill_message(self, source: str, plan: Plan, lemma: Lemma,
                              earlier: list[Lemma], output: str) -> str:
        """First sub-prover turn for a hole grind could not close: the focused
        lemma (its statement *is* the goal) plus the Lean output that shows why
        the symbolic ladder failed (the unsolved goal state lives there)."""
        return (
            self._initial_sub_message(source, plan, lemma, earlier)
            + "\n\nThe symbolic `grind`/`nlinarith` ladder could NOT close this "
            "subgoal on its own. Lean's output on the current attempt (the "
            "unsolved goal is shown here):\n```\n"
            f"{_trim_output(output)}\n```")

    def prove_file_agentic(
            self, lean_file: str | Path, problem_id: str = "", *,
            write_back: bool = True, out_path: str | Path | None = None,
            max_replans: int = 2, max_subattempts: int = 3,
            max_rounds: int = 12, mcp: bool = False,
            log=lambda *_: None) -> ProofResult:
        """Borrow numina-lean-agent's incremental, feedback-driven loop.

        A planner builds the *framework* (intros + ordered ``have`` subgoals +
        a combining ``main``); the fixed symbolic ladder (:func:`_grind_closer`)
        closes every subgoal it can; the residual holes grind cannot close are
        filled by the model — one at a time, with the failing Lean goal /
        diagnostic fed back — until the file is sorry-free or the round budget
        (*max_rounds*) is spent. Grind handles the easy obligations; the model
        is spent only on the hard holes.

        This strictly extends method M: round 1 is exactly the grind-decomposed
        attempt; only the subgoals that fail escalate to the model. ``mcp=True``
        hands the grind-closed residual to a Claude-CLI + lean-lsp MCP agentic
        session (numina-style, Claude only); ``mcp=False`` (default) fills each
        hole with a harness-driven sub-prover conversation, which is backend-
        agnostic (DeepSeek/Xiaomi/GPT/Claude).
        """
        lean_file = Path(lean_file)
        out_path_p = Path(out_path) if out_path is not None else None
        problem_id = problem_id or lean_file.stem
        source = lean_file.read_text(encoding="utf-8")
        head, _ = split_theorem(source)

        planner = self._make_grind_planner_backend()
        planner_user = (
            "Decompose this theorem into subgoals: an `intros` block, ordered "
            "`have` lemmas as STATEMENTS ONLY (no proofs), and an optional "
            "combining `main`. Prefer subgoals a symbolic tactic "
            "(grind/nlinarith/positivity) can close; state the rest so they can "
            "be proved in isolation. If the whole goal is one polynomial "
            "identity, return an empty `lemmas` list and empty `main`.\n\n"
            f"```lean\n{source}\n```")

        closer = _grind_closer()
        history: list[dict] = []
        last_proof_text = ""
        last_res = None
        last_plan: Plan | None = None
        ranges: dict[str, tuple[int, int]] = {}

        def _save(candidate: str) -> str:
            saved_to = str(lean_file)
            if out_path_p is not None:
                out_path_p.parent.mkdir(parents=True, exist_ok=True)
                out_path_p.write_text(candidate, encoding="utf-8")
                saved_to = str(out_path_p)
            elif write_back:
                lean_file.write_text(candidate, encoding="utf-8")
            return saved_to

        for replan in range(max_replans + 1):
            try:
                plan = Plan.from_dict(planner.ask(planner_user))
            except ProofError as e:
                history.append({"kind": "planner_error", "replan": replan,
                                "error": str(e)})
                log(f"  [agentic-plan {replan}] planner failed: {e}")
                planner_user = (
                    f"Your previous response was rejected: {e}. Return a "
                    "corrected JSON plan with the same fields.")
                continue

            last_plan = plan
            log(f"  [agentic-plan {replan}] {len(plan.lemmas)} subgoal(s); "
                f"{plan.comment}")
            history.append({"kind": "plan", "replan": replan,
                            "intros": plan.intros, "main": plan.main,
                            "comment": plan.comment,
                            "lemmas": [{"name": l.name, "statement": l.statement,
                                        "hint": l.hint} for l in plan.lemmas]})

            # Every subgoal starts grind-closed; `main` defaults to the ladder.
            kinds = {l.name: "grind" for l in plan.lemmas}
            lemma_proofs = {l.name: closer for l in plan.lemmas}
            if not plan.main.strip():
                plan.main = closer
            sub_provers: dict[str, object] = {}
            retries = {l.name: 0 for l in plan.lemmas}

            if mcp:
                # B1 — hand the grind-closed residual to a Claude+MCP session.
                res, candidate = self._fill_residual_mcp(
                    head, plan, lemma_proofs, problem_id, log=log,
                    history=history)
                last_res = res
                if candidate is not None:
                    last_proof_text = candidate[len(head):].lstrip("\n").rstrip()
                if res is not None and res.status == "solved" and candidate:
                    saved_to = _save(candidate)
                    return ProofResult(
                        problem_id, saved_to, True, res.status,
                        last_proof_text, replan + 1, plan.comment,
                        res.message, _trim_output(res.output), history)
                if replan < max_replans:
                    planner_user = self._replan_message(
                        plan, None, _trim_output(res.output) if res else "")
                continue

            # B2 — harness loop: grind first everywhere, escalate failing holes
            # to the model one at a time with Lean feedback.
            for rnd in range(1, max_rounds + 1):
                candidate, ranges = assemble_decomposed(
                    head, plan, lemma_proofs)
                last_proof_text = candidate[len(head):].lstrip("\n").rstrip()
                res = self._check_candidate(candidate, problem_id)
                last_res = res
                n_model = sum(1 for k in kinds.values() if k == "model")
                log(f"  [agentic {replan}/r{rnd}] {res.status}: {res.message} "
                    f"({n_model}/{len(plan.lemmas)} hole(s) on model)")
                history.append({"kind": "round", "replan": replan, "round": rnd,
                                "status": res.status, "message": res.message,
                                "model_holes": n_model})

                if res.status == "solved":
                    saved_to = _save(candidate)
                    return ProofResult(
                        problem_id, saved_to, True, res.status, last_proof_text,
                        replan + 1, plan.comment, res.message,
                        _trim_output(res.output), history)

                failing = _failing_lemma_from_output(res.output, ranges)
                if failing is None:
                    log(f"  [agentic {replan}/r{rnd}] error outside any hole "
                        "(intros/main) — re-plan")
                    break

                if kinds[failing] == "grind":
                    # grind could not close this one → escalate to the model.
                    kinds[failing] = "model"
                    lemma = next(l for l in plan.lemmas if l.name == failing)
                    earlier = plan.lemmas[:plan.lemmas.index(lemma)]
                    sp = self._make_subprover_backend()
                    sub_provers[failing] = sp
                    try:
                        data = sp.ask(self._agentic_fill_message(
                            source, plan, lemma, earlier, res.output))
                        lemma_proofs[failing] = (data.get("proof") or "").strip()
                        comment = data.get("comment", "")
                    except ProofError as e:
                        lemma_proofs[failing] = ""
                        comment = f"sub-prover error: {e}"
                    log(f"  [agentic {replan}/r{rnd}] grind→model `{failing}`: "
                        f"{comment}")
                    history.append({"kind": "escalate", "replan": replan,
                                    "round": rnd, "lemma": failing,
                                    "proof": lemma_proofs[failing],
                                    "comment": comment})
                else:
                    # already on the model — retry with feedback, else re-plan.
                    if retries[failing] >= max_subattempts:
                        log(f"  [agentic {replan}/r{rnd}] `{failing}` exhausted "
                            f"{max_subattempts} model retries — re-plan")
                        break
                    retries[failing] += 1
                    sp = sub_provers[failing]
                    lemma = next(l for l in plan.lemmas if l.name == failing)
                    try:
                        data = sp.ask(self._sub_retry_message(lemma, res.output))
                        lemma_proofs[failing] = (data.get("proof") or "").strip()
                        comment = data.get("comment", "")
                    except ProofError as e:
                        comment = f"sub-prover retry error: {e}"
                    log(f"  [agentic {replan}/r{rnd}] retry `{failing}` "
                        f"({retries[failing]}/{max_subattempts}): {comment}")
                    history.append({"kind": "retry", "replan": replan,
                                    "round": rnd, "lemma": failing,
                                    "attempt": retries[failing],
                                    "proof": lemma_proofs[failing],
                                    "comment": comment})

            # exhausted this plan's rounds → re-plan with the last failure.
            if replan < max_replans:
                failing_now = _failing_lemma_from_output(
                    last_res.output if last_res else "", ranges)
                planner_user = self._replan_message(
                    plan, failing_now, last_res.output if last_res else "")

        status = last_res.status if last_res else "error"
        msg = last_res.message if last_res else "no Lean check succeeded"
        out = _trim_output(last_res.output) if last_res else ""
        return ProofResult(
            problem_id, str(lean_file), False, status, last_proof_text,
            max_replans + 1, last_plan.comment if last_plan else "",
            msg, out, history)

    def _fill_residual_mcp(self, head: str, plan: Plan,
                           lemma_proofs: dict[str, str], problem_id: str, *,
                           log=lambda *_: None, history: list[dict] | None = None):
        """B1 filler — hand the grind-closed residual (holes grind could not
        close left as ``sorry``) to a Claude-CLI + lean-lsp MCP agentic session,
        numina-style, and return ``(CheckResult, candidate)``.

        Implemented in :mod:`GeoProver.mcp_filler`; imported lazily so the
        backend-agnostic B2 path never depends on the ``claude`` CLI.
        """
        from .mcp_filler import fill_residual_mcp
        return fill_residual_mcp(
            self, head, plan, lemma_proofs, problem_id, log=log,
            history=history if history is not None else [])

    def _transpiled_grind_candidate(self, problem_id: str,
                                    geoir: str) -> str | None:
        """The transpiler's exact targeted-grind proof for this GeoIR, or None.

        Reproduces the ``reprove`` whole-theorem-grind baseline per file: the
        tactic intros the right binders and unfolds *only* the definitions the
        problem uses (``dsimp [defs_for(keywords)]``) before ``grind`` — avoiding
        the over-unfolding a generic closer would do (e.g. exposing ``Real.sqrt``
        from ``dist``)."""
        try:
            from GeoIR.Transpile import transpile
            return transpile(problem_id, geoir, backend="direct",
                             prove=True).lean_code
        except Exception:   # noqa: BLE001 - malformed GeoIR just skips this shot
            return None

    # -- free-form whole-file prover (numina-style, backend-agnostic) -------
    def _diagnose_seed(self, geoir: str | None, *, n_restarts: int = 80):
        """Run the GeoCert model-finder on the problem's GeoIR.

        Returns ``(verdict, seed_text)`` where verdict is
        ``sound`` | ``false`` | ``vacuous`` | ``inconclusive`` | ``None`` and
        seed_text is an instruction block appended to the first freeform prompt:
        proof guidance when sound, a counterexample-driven refutation directive
        when false, an ex-falso directive when vacuous."""
        if not geoir:
            return None, ""
        try:
            from GeoCert.diagnose import diagnose
            from GeoCert.model_finder import analyze
            res = analyze(geoir, n_restarts=n_restarts)
            diag = diagnose(geoir, result=res, n_restarts=n_restarts)
        except Exception:                                # noqa: BLE001
            return None, ""
        verdict = diag.verdict
        findings = "\n".join(f"  - {f}" for f in diag.findings)
        if verdict == "false":
            wit = getattr(res, "counterexample", None) or {}
            wit_txt = ", ".join(
                f"{k}=({v[0]:.4g},{v[1]:.4g})" if isinstance(v, (tuple, list))
                else f"{k}={v:.4g}" for k, v in wit.items())
            seed = (
                "\n\n# IMPORTANT — this formalization is FALSE\n"
                "A numerical model-finder found a configuration that satisfies "
                "EVERY hypothesis yet violates the goal, so the theorem as stated "
                "is not provable. Do NOT attempt the positive statement.\n"
                f"Counterexample witness: {wit_txt}\n"
                + (f"Diagnosis:\n{findings}\n" if findings else "")
                + _REFUTE_RECIPE)
            return verdict, seed
        if verdict == "vacuous":
            seed = (
                "\n\n# IMPORTANT — the hypotheses are CONTRADICTORY (vacuous)\n"
                "A model-finder found the premises have no non-degenerate model, "
                "so the goal holds vacuously. Keep the ORIGINAL statement and "
                "prove it ex-falso: `intro`s, then derive `False` from the "
                "conflicting hypotheses (`exfalso`) and close.\n"
                + (f"Diagnosis:\n{findings}\n" if findings else ""))
            return verdict, seed
        if verdict == "sound":
            seed = (
                "\n\n# The model-finder found no counterexample (likely TRUE)\n"
                "Prove the original statement. If the raw coordinate goal blows up "
                "`ring`/`nlinarith`, factor a reusable identity into a top-level "
                "helper lemma and/or translate a point to the origin first.")
            return verdict, seed
        return verdict, ""

    def prove_file_freeform(
            self, lean_file: str | Path, problem_id: str = "", *,
            write_back: bool = True, out_path: str | Path | None = None,
            max_rounds: int = 20, geoir: str | None = None,
            diagnose: bool = True, log=lambda *_: None) -> ProofResult:
        """Backend-agnostic free-form whole-file prover (numina-lean-agent style).

        The model owns the ENTIRE file and returns it in full each round; the
        harness compiles it with Lean and feeds the diagnostics back until it is
        sorry-free or *max_rounds* is spent. Unlike the hole-filler this can add
        top-level helper lemmas, gauge-fix, and — seeded by the GeoCert
        model-finder (``diagnose``) — refute a FALSE statement or discharge a
        vacuous one. The outcome is classified genuine / vacuous / refuted so a
        refutation is never miscounted as a genuine proof.
        """
        lean_file = Path(lean_file)
        out_path_p = Path(out_path) if out_path is not None else None
        problem_id = problem_id or lean_file.stem
        source = lean_file.read_text(encoding="utf-8")
        ir_src = geoir or extract_geoir(source)

        verdict, seed = (self._diagnose_seed(ir_src) if diagnose
                         else (None, ""))
        if verdict:
            log(f"  [freeform] model-finder verdict: {verdict}")

        # Stateless per-round: a FRESH backend each round, fed the current best
        # file + last Lean errors in the prompt. This is robust to a reasoning
        # model returning an empty completion (which would otherwise leave a
        # dangling user turn in a persistent conversation) — an empty round just
        # retries next round instead of killing the loop.
        task = (
            "Here is the complete Lean file. Return the COMPLETE file with a "
            "finished, sorry-free proof (JSON field `file`).\n\n"
            f"```lean\n{source}\n```" + seed)

        history: list[dict] = []
        last_out = ""
        last_status = "error"
        last_candidate = ""
        current_file = source           # best/last file to iterate from
        empties = 0                     # consecutive empty completions
        for rnd in range(1, max_rounds + 1):
            if rnd == 1 or not last_out:
                user = task
            else:
                user = (
                    "Your current file below did not compile. Fix the SPECIFIC "
                    "errors and return the COMPLETE corrected file.\n\n"
                    f"```lean\n{current_file}\n```\n\n"
                    f"Lean status: {last_status}\nLean output:\n{last_out}"
                    + seed)
            backend = self._make_freeform_backend()
            try:
                data = backend.ask(user)
            except ProofError as e:
                empties += 1
                log(f"  [freeform r{rnd}] backend error: {e}")
                history.append({"kind": "freeform_error", "round": rnd,
                                "error": str(e)})
                if empties >= 5:
                    log("  [freeform] 5 consecutive backend errors — stopping")
                    break
                continue
            empties = 0
            candidate = _strip_code_fence((data.get("file") or "").strip())
            comment = data.get("comment", "")
            if not candidate:
                log(f"  [freeform r{rnd}] empty file returned")
                last_status = "empty"
                last_out = ("You returned an empty `file`. Return the COMPLETE "
                            "Lean file with the finished proof.")
                continue
            last_candidate = candidate
            current_file = candidate
            # Reject forbidden escapes up front (cheaper than a Lean round).
            bad = next((t for t in ("sorry", "admit", "native_decide", "axiom ")
                        if t in candidate), None)
            if bad is not None:
                log(f"  [freeform r{rnd}] rejected: contains `{bad.strip()}`")
                last_status = "forbidden"
                last_out = (f"Your file uses `{bad.strip()}`, which is forbidden. "
                            "Return a complete proof with no sorry/admit/axiom/"
                            "native_decide.")
                history.append({"kind": "freeform_reject", "round": rnd,
                                "reason": bad.strip(), "comment": comment})
                continue

            res = self._check_candidate(candidate, problem_id)
            last_out, last_status = _trim_output(res.output), res.status
            n_lemmas = len(re.findall(r"^\s*(?:theorem|lemma)\s", candidate,
                                      re.MULTILINE))
            log(f"  [freeform r{rnd}] {res.status}: {res.message} "
                f"({n_lemmas} top-level decl(s)); {comment}")
            history.append({"kind": "freeform_round", "round": rnd,
                            "status": res.status, "message": res.message,
                            "comment": comment})

            if res.status == "solved":
                category, changed = classify_freeform_outcome(
                    source, candidate, verdict)
                saved_to = str(lean_file)
                if out_path_p is not None:
                    out_path_p.parent.mkdir(parents=True, exist_ok=True)
                    out_path_p.write_text(candidate, encoding="utf-8")
                    saved_to = str(out_path_p)
                elif write_back:
                    lean_file.write_text(candidate, encoding="utf-8")
                log(f"  [freeform r{rnd}] SOLVED — category={category} "
                    f"(statement_changed={changed})")
                return ProofResult(
                    problem_id, saved_to, True, res.status, candidate, rnd,
                    comment or f"freeform {category}", res.message,
                    last_out, history, category=category,
                    statement_changed=changed)
            # else: loop top rebuilds the prompt from current_file + last_out.

        return ProofResult(
            problem_id, str(lean_file), False, last_status, last_candidate,
            max_rounds, "freeform: not closed", "no sorry-free file produced",
            last_out, history)

    # -- cascade: grind first, decompose the residual (the full pipeline) ---
    def prove_file_cascade(
            self, lean_file: str | Path, problem_id: str = "", *,
            write_back: bool = True, out_path: str | Path | None = None,
            max_replans: int = 2, geoir: str | None = None,
            agentic: bool = False, mcp: bool = False, freeform: bool = False,
            max_subattempts: int = 3, max_rounds: int = 12,
            log=lambda *_: None) -> ProofResult:
        """The paper's full pipeline: try whole-theorem symbolic grind first
        (no LLM), and only decompose the residual it cannot close.

        The 636-problem study found whole-theorem ``grind`` to be a strong
        baseline (it alone beats LLM-driven proving) while decomposition reaches
        a *complementary* set grind cannot. The cascade unions them: a cheap,
        LLM-free grind attempt — the transpiler's exact targeted tactic when the
        problem's ``geoir`` is supplied, plus a generic closer — then
        grind-oriented decomposition (method M) only when that fails, so the LLM
        is spent solely on the hard residual.

        ``freeform=True`` swaps the rigid hole-filler residual (method M +
        agentic) for the backend-agnostic free-form whole-file prover
        (:meth:`prove_file_freeform`), seeded by the GeoCert model-finder: it can
        add top-level helper lemmas, gauge-fix, and refute/ex-falso a broken
        formalization — the capabilities the hole-filler structurally lacked.
        """
        lean_file = Path(lean_file)
        out_path_p = Path(out_path) if out_path is not None else None
        problem_id = problem_id or lean_file.stem
        source = lean_file.read_text(encoding="utf-8")
        head, _ = split_theorem(source)

        # ── Symbolic tier (no LLM) ──────────────────────────────────────────
        # grind and the CAS certificate are the same tier: both are LLM-free
        # symbolic shots tried before any model call. grind goes first — it is a
        # single, time-bounded Lean call — then the CAS certificate, which is the
        # complementary `linear_combination` closer for polynomial-equality goals
        # grind misses but which can be costlier (sympy Gröbner), so it is run
        # under a hard timeout and never pre-empts the cheap grind.

        # Stage 1 — whole-theorem symbolic grind. Try the exact targeted tactic
        # (== reprove/B0) first, then a generic closer.
        attempts: list[tuple[str, str]] = []
        if geoir:
            exact = self._transpiled_grind_candidate(problem_id, geoir)
            if exact is not None:
                attempts.append(("grind-exact", exact))
        attempts.append(
            ("grind", splice_proof(head, "intros\n" + _grind_closer())))

        for tag, candidate in attempts:
            res = self._check_candidate(candidate, problem_id)
            log(f"  [cascade/{tag}] {res.status}: {res.message}")
            if res.status == "solved":
                saved_to = str(lean_file)
                if out_path_p is not None:
                    out_path_p.parent.mkdir(parents=True, exist_ok=True)
                    out_path_p.write_text(candidate, encoding="utf-8")
                    saved_to = str(out_path_p)
                elif write_back:
                    lean_file.write_text(candidate, encoding="utf-8")
                # The exact-tactic candidate is a whole file; the generic one is
                # head+body. Either way report the body that closed it.
                proof_text = (candidate[len(head):].lstrip("\n").rstrip()
                              if tag == "grind" else candidate)
                return ProofResult(
                    problem_id, saved_to, True, res.status, proof_text, 1,
                    f"closed by whole-theorem {tag}", res.message,
                    _trim_output(res.output),
                    [{"kind": "cascade_grind", "tag": tag,
                      "status": res.status}])

        # Stage 1b — CAS certificate (GeoCert, no LLM), under a hard
        # timeout. The complementary `linear_combination` closer for the
        # polynomial-equality goals grind cannot find a certificate for. IR
        # source from the caller's `geoir`, else recovered from the file.
        ir_src = geoir or extract_geoir(source)
        if ir_src:
            got = cas_certify_timeout(ir_src, problem_id, timeout=self.lean_timeout)
            if got is not None and got[0] and got[2]:
                _tactic = got[1]
                _lean_file = head + split_theorem(got[2])[1]
                res0 = self._check_candidate(_lean_file, problem_id)
                log(f"  [cascade/cas] {res0.status}: {res0.message}")
                if res0.status == "solved":
                    saved_to = str(lean_file)
                    if out_path_p is not None:
                        out_path_p.parent.mkdir(parents=True, exist_ok=True)
                        out_path_p.write_text(_lean_file, encoding="utf-8")
                        saved_to = str(out_path_p)
                    elif write_back:
                        lean_file.write_text(_lean_file, encoding="utf-8")
                    return ProofResult(
                        problem_id, saved_to, True, res0.status, _tactic, 1,
                        "closed by CAS certificate (GeoCert, no LLM)",
                        res0.message, _trim_output(res0.output),
                        [{"kind": "cascade_cas", "tactic": _tactic,
                          "status": res0.status}])

        # Stage 2 — free-form whole-file residual (numina-style). Skips the
        # rigid hole-filler entirely: hands the residual the symbolic tier could
        # not close to the model as a whole file, seeded by the model-finder.
        if freeform:
            log("  [cascade] whole-theorem grind did not close; free-form "
                "whole-file proving…")
            return self.prove_file_freeform(
                lean_file, problem_id, write_back=write_back, out_path=out_path,
                max_rounds=max_rounds, geoir=ir_src, log=log)

        # Stage 2 (legacy) — decompose the residual (method M).
        log("  [cascade] whole-theorem grind did not close; decomposing…")
        res2 = self.prove_file_grind_decomposed(
            lean_file, problem_id, write_back=write_back, out_path=out_path,
            max_replans=max_replans, log=log)
        if res2.proved or not agentic:
            return res2

        # Stage 3 — agentic: the model fills the holes grind + method M could
        # not close, one at a time, with Lean feedback (numina-style).
        log("  [cascade] method M did not close; agentic hole-filling…")
        return self.prove_file_agentic(
            lean_file, problem_id, write_back=write_back, out_path=out_path,
            max_replans=max_replans, max_subattempts=max_subattempts,
            max_rounds=max_rounds, mcp=mcp, log=log)

    # -- claude-code: a headless Claude Code session owns the whole loop ----
    def prove_file_claude_code(
            self, lean_file: str | Path, problem_id: str = "", *,
            informal: str | None = None, planner: bool = False,
            write_back: bool = True, out_path: str | Path | None = None,
            agent_timeout: int = 21600, max_resumes: int = 5,
            claude_exe: str = "claude", no_web: bool = False,
            claude_settings: str | Path | None = None, bwrap: bool = False,
            log=lambda *_: None) -> ProofResult:
        """The IMO-2025-P2 recipe as a first-class GeoProver mode.

        No grind pre-pass, and by default no planner: a headless `claude`
        (Claude Code) agentic session owns the entire proving loop on a
        private work copy —
        it derives the informal solution (or formalizes the supplied
        *informal* statement), structures the proof as helper lemmas above
        the theorem, edits, compiles, and iterates, including CAS-lifted
        `linear_combination` certificates for hard polynomial cores. The
        harness contributes exactly two things, and never trusts the agent:

        * independent verification after every agent exit — the file
          compiles, the theorem statement is byte-identical (modulo
          whitespace) to the input's, no `sorry`, and `#print axioms` lists
          nothing beyond propext / Classical.choice / Quot.sound;
        * a resume loop — when the CLI returns without a verified proof and
          budget remains, the SAME session is resumed with the verification
          verdict (up to *max_resumes* times within *agent_timeout* wall
          seconds total).

        ``planner=True`` re-enables the paper's Proof Decomposition step in
        an ADVISORY role: the planner's intros/`have`-lemma plan is injected
        into the agent's prompt as one candidate roadmap, which the agent may
        adopt, adapt, or discard — it is never instantiated as a rigid
        hole-filling skeleton. A planner failure only logs and falls back to
        the plain prompt.

        Clean-room controls for contamination-sensitive (post-cutoff)
        problems, ported from the autoprove driver's sandbox runs:
        ``no_web=True`` disallows WebSearch/WebFetch and appends the
        clean-room prompt rule; ``claude_settings`` supplies a Claude Code
        settings JSON (sandboxed permissions) instead of
        --dangerously-skip-permissions; ``bwrap=True`` wraps the CLI in a
        Bubblewrap namespace that hides the user's home, data/, aaai_runs/
        and results/, exposing only the read-only repo, the toolchain
        (~/.local, ~/.elan, ~/.cache/mathlib, ~/miniconda3 for Singular),
        the problem at /tmp/work, and a private per-problem Claude state
        dir. Verification always runs OUTSIDE the sandbox.

        `self.model` is passed straight to `claude --model`; the configured
        LLM backend is used only for the optional planner call. Requires the
        `claude` CLI on PATH.
        """
        lean_file = Path(lean_file)
        out_path_p = Path(out_path) if out_path is not None else None
        problem_id = problem_id or lean_file.stem
        if shutil.which(claude_exe) is None:
            raise ProofError(
                f"claude-code mode needs the {claude_exe!r} CLI on PATH")
        source = strip_comments(lean_file.read_text(encoding="utf-8"))
        name, frozen_stmt, source = _cc_frozen_statement(source, problem_id)
        root = project_root()

        # Private work copy: the agent edits only this file; the input stub
        # (and, on failure, out_path) are never clobbered.
        sid = re.sub(r"[^A-Za-z0-9_.-]", "_", problem_id)
        base = out_path_p.parent if out_path_p is not None else lean_file.parent
        work = base / f"{sid}_ccwork"
        work.mkdir(parents=True, exist_ok=True)
        work_file = (work / f"{sid}.lean").resolve()
        work_file.write_text(source, encoding="utf-8")

        # Under bwrap the agent sees the work dir at /tmp/work; its prompt
        # must use those paths. Session state lives OUTSIDE the work bind so
        # the agent cannot read its own transcripts.
        agent_file = Path("/tmp/work") / work_file.name if bwrap else work_file
        agent_workdir = Path("/tmp/work") if bwrap else work
        sandbox_state = private_state(work) if bwrap else None

        t0 = time.time()
        deadline = t0 + agent_timeout
        session_id: str | None = None
        v: dict | None = None
        history: list[dict] = []
        rounds, total_turns, total_cost = 0, 0, 0.0
        timed_out, agent_err, result_tail = False, None, ""

        plan_text: str | None = None
        if planner:
            try:
                plan = Plan.from_dict(self._make_cc_planner_backend().ask(
                    "Decompose this theorem into subgoals: an `intros` block, "
                    "ordered `have` lemmas as STATEMENTS ONLY (no proofs), and "
                    "an optional combining `main`. The plan is advisory "
                    "guidance for a downstream proving agent, so prefer "
                    "geometrically meaningful intermediate facts that mirror "
                    "an informal proof. If the whole goal is one tractable "
                    "identity, return an empty `lemmas` list and empty "
                    "`main`.\n\n```lean\n" + source + "\n```"))
                plan_text = _cc_format_plan(plan)
                history.append({
                    "kind": "claude-code-plan", "comment": plan.comment,
                    "intros": plan.intros, "main": plan.main,
                    "lemmas": [{"name": l.name, "statement": l.statement,
                                "hint": l.hint} for l in plan.lemmas]})
                log(f"  [claude-code] planner: {len(plan.lemmas)} advisory "
                    f"subgoal(s); {plan.comment}")
            except ProofError as e:
                history.append({"kind": "claude-code-plan-error",
                                "error": str(e)})
                log(f"  [claude-code] planner failed ({e}); continuing "
                    "without a plan")

        while True:
            remaining = deadline - time.time()
            if remaining < 60:
                break
            rounds += 1
            if session_id is None:
                text = build_claude_code_prompt(
                    lean_file=agent_file, name=name, root=root,
                    workdir=agent_workdir, informal=informal, plan=plan_text,
                    cleanroom=no_web)
            else:
                text = build_claude_code_resume_prompt(
                    lean_file=agent_file, name=name, root=root,
                    verdict=_cc_describe_verify(v))
            log(f"  [claude-code r{rounds}] {'resume' if session_id else 'start'}"
                f" (budget {remaining/60:.0f}m)")
            envelope, timed_out, agent_err = _cc_run_claude(
                text, self.model, claude_exe, work, remaining,
                work / f"{sid}.r{rounds}.agentlog", resume=session_id,
                no_web=no_web, settings=claude_settings, bwrap=bwrap,
                sandbox_state=sandbox_state, root=root)
            if envelope:
                session_id = envelope.get("session_id") or session_id
                total_turns += envelope.get("num_turns") or 0
                total_cost += envelope.get("total_cost_usd") or 0.0
                result_tail = str(envelope.get("result", ""))[-500:]

            # Verify regardless of how the agent exited — a timeout may still
            # have left a finished proof on disk.
            v = _cc_verify(work_file, name, frozen_stmt, root,
                           self.lean_timeout)
            history.append({
                "kind": "claude-code-round", "round": rounds,
                "session_id": session_id, "timed_out": timed_out,
                "agent_error": agent_err, "verify": dict(v)})
            log(f"  [claude-code r{rounds}] verify: "
                f"proved={v['proved']} compile_ok={v['compile_ok']} "
                f"sorry_free={v['sorry_free']} statement_ok={v['statement_ok']}")
            if v["proved"] or timed_out:
                break
            if envelope is None or session_id is None:
                break  # CLI broke or no session to resume — don't loop blindly
            if rounds > max_resumes:
                break

        if v is None:
            v = _cc_verify(work_file, name, frozen_stmt, root,
                           self.lean_timeout)

        if v["proved"]:
            status = "solved"
        elif timed_out and not v["compile_ok"]:
            status = "agent_timeout"
        elif agent_err and not v["compile_ok"]:
            status = "agent_error"
        elif not v["statement_ok"]:
            status = "statement_changed"
        elif not v["compile_ok"]:
            status = "compile_fail"
        elif not v["sorry_free"]:
            status = "still_sorry"
        else:
            status = "axiom_violation"

        produced = work_file.read_text(encoding="utf-8")
        saved_to = str(work_file)
        if v["proved"]:
            if out_path_p is not None:
                out_path_p.parent.mkdir(parents=True, exist_ok=True)
                out_path_p.write_text(produced, encoding="utf-8")
                saved_to = str(out_path_p)
            elif write_back:
                lean_file.write_text(produced, encoding="utf-8")
                saved_to = str(lean_file)

        comment = (f"claude-code: {rounds} round(s), {total_turns} turn(s), "
                   f"${total_cost:.2f}, axioms={v['axioms']}")
        return ProofResult(
            problem_id, saved_to, v["proved"], status, produced, rounds,
            comment, result_tail, str(v.get("error") or ""), history,
            statement_changed=not v["statement_ok"])


# --------------------------------------------------------------------------
# claude-code mode helpers (module level, kernel-side verification — the
# harness never trusts the agent's own claims)
# --------------------------------------------------------------------------

_CC_ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _cc_norm_ws(s: str) -> str:
    return " ".join(s.split())


def _cc_extract_statement(src: str, name: str) -> str | None:
    m = re.search(rf"(theorem\s+{re.escape(name)}\b.*?):=\s*by\b", src, re.S)
    return m.group(1).rstrip() if m else None


def _cc_frozen_statement(source: str, problem_id: str) -> tuple[str, str, str]:
    """Return ``(theorem_name, frozen_statement, canonical_source)``.

    The frozen statement is what the verifier later requires byte-identical
    (modulo whitespace) in the agent's final file. A bare ``:= sorry`` body is
    canonicalized to ``:= by sorry`` so `split_theorem`-style tooling and the
    prompt's "replace the sorry" instruction both apply.
    """
    m = re.search(r"\btheorem\s+([A-Za-z_][A-Za-z0-9_'.]*)\b", source)
    if m is None:
        raise ProofError(f"{problem_id}: cannot find a theorem declaration")
    name = m.group(1)
    stmt = _cc_extract_statement(source, name)
    if stmt is None:
        bare = re.search(
            rf"(theorem\s+{re.escape(name)}\b.*?):=\s*sorry\b", source, re.S)
        if bare is None:
            raise ProofError(
                f"{problem_id}: cannot extract the statement of {name}")
        stmt = bare.group(1).rstrip()
        source = (source[:bare.start()] + stmt + ":= by\n  sorry"
                  + source[bare.end():])
    return name, stmt, source


def _cc_verify(lean_path: Path, name: str, frozen_stmt: str, root: Path,
               lean_timeout: int) -> dict:
    """Independent check of the agent's final file (autoprove-equivalent):
    compile + sorry-free + frozen statement + kernel axiom probe."""
    out: dict = {"compile_ok": False, "sorry_free": False,
                 "statement_ok": False, "axioms": None, "axioms_ok": False,
                 "proved": False, "error": None}
    try:
        src = read_agent_file(lean_path)
    except OSError as e:
        out["error"] = f"cannot read final file: {e}"
        return out

    out["sorry_free"] = not re.search(r"\b(sorry|admit)\b",
                                      strip_comments(src))
    stmt = _cc_extract_statement(strip_comments(src), name)
    out["statement_ok"] = (stmt is not None
                           and _cc_norm_ws(stmt) == _cc_norm_ws(frozen_stmt))

    # Single compile pass with the kernel axiom probe appended.
    probe = src.rstrip() + f"\n\n#print axioms {name}\n"
    try:
        proc = check_source(root, probe, lean_timeout)
    except subprocess.TimeoutExpired:
        out["error"] = f"verify compile timed out after {lean_timeout}s"
        return out
    log = (proc.stdout or "") + (proc.stderr or "")
    out["compile_ok"] = proc.returncode == 0
    if "declaration uses 'sorry'" in log:
        out["sorry_free"] = False
    out["axioms"] = axioms_of(log, name)
    out["axioms_ok"] = out["axioms"] is not None and set(out["axioms"]) <= _CC_ALLOWED_AXIOMS
    if not out["compile_ok"]:
        out["error"] = log[-2000:]
    out["proved"] = (out["compile_ok"] and out["sorry_free"]
                     and out["statement_ok"] and out["axioms_ok"])
    return out


def _cc_format_plan(plan: Plan) -> str:
    """Render a planner decomposition as the advisory prompt section."""
    lines = []
    if plan.comment:
        lines.append(f"planner's reading: {plan.comment}")
    if plan.intros:
        lines.append(f"intros: {plan.intros}")
    for i, l in enumerate(plan.lemmas, 1):
        hint = f"   -- hint: {l.hint}" if l.hint else ""
        lines.append(f"{i}. have {l.name} : {l.statement}{hint}")
    if plan.main:
        lines.append(f"combine: {plan.main}")
    return "\n".join(lines)


def _cc_describe_verify(v: dict | None) -> str:
    if v is None:
        return "no verification result yet"
    s = (f"compile_ok={v['compile_ok']}, sorry_free={v['sorry_free']}, "
         f"statement_ok={v['statement_ok']}, axioms={v['axioms']}")
    if v.get("error"):
        s += "\ncompiler output (tail):\n" + str(v["error"])[-1800:]
    return s


def _cc_bwrap_prefix(cwd: Path, sandbox_state: Path, root: Path) -> list[str]:
    """Bubblewrap prefix for a clean-room agent turn (ported from the
    autoprove driver's sandbox runs).

    Hide the user's entire home, then expose only the read-only project,
    the toolchain/caches (plus ~/miniconda3, where Singular lives — the
    autoprove sandbox omitted it, silently killing the CAS-certificate
    route), the current problem at /tmp/work, and this problem's private
    Claude state. data/, aaai_runs/, runs/ and all sibling experiments stay
    invisible inside the namespace."""
    bwrap = shutil.which("bwrap")
    if bwrap is None:
        raise ProofError("Bubblewrap (`bwrap`) is required for bwrap=True")
    sandbox_state.mkdir(parents=True, exist_ok=True)
    credential_mount = sandbox_state / ".credentials.json"
    credential_mount.touch(exist_ok=True)
    host_credentials = Path.home() / ".claude" / ".credentials.json"
    if not host_credentials.is_file():
        raise ProofError(f"Claude credentials not found: {host_credentials}")

    prefix = [
        bwrap, "--die-with-parent", "--new-session",
        "--ro-bind", "/", "/",
        "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
        "--tmpfs", str(Path.home()),
        "--dir", str(root), "--tmpfs", str(root),
    ] + project_mounts(root)
    for tool_dir in (Path.home() / ".local/bin", Path.home() / ".local/share/claude",
                     Path.home() / ".elan",
                     Path.home() / "miniconda3"):
        if tool_dir.is_dir():
            prefix += ["--dir", str(tool_dir),
                       "--ro-bind", str(tool_dir), str(tool_dir)]
    mathlib_cache = Path.home() / ".cache" / "mathlib"
    prefix += ["--dir", str(Path.home() / ".cache")]
    if mathlib_cache.is_dir():
        prefix += ["--dir", str(mathlib_cache),
                   "--ro-bind", str(mathlib_cache), str(mathlib_cache)]
    prefix += [
        "--dir", "/tmp/sandbox-home", "--dir", "/tmp/sandbox-home/.claude",
        "--bind", str(sandbox_state), "/tmp/sandbox-home/.claude",
        "--ro-bind", str(host_credentials),
        "/tmp/sandbox-home/.claude/.credentials.json",
        "--dir", "/tmp/work", "--bind", str(cwd), "/tmp/work",
        "--chdir", "/tmp/work",
        "--setenv", "PY", sys.executable,
        "--setenv", "HOME", "/tmp/sandbox-home",
        "--setenv", "CLAUDE_CONFIG_DIR", "/tmp/sandbox-home/.claude",
        "--",
    ]
    return prefix


def _cc_run_claude(prompt: str, model: str, exe: str, cwd: Path,
                   timeout: float, log_path: Path,
                   resume: str | None = None, no_web: bool = False,
                   settings: str | Path | None = None, bwrap: bool = False,
                   sandbox_state: Path | None = None,
                   root: Path | None = None
                   ) -> tuple[dict | None, bool, str | None]:
    """Spawn one headless Claude Code turn; returns (envelope, timed_out, err).

    The raw CLI transcript is written to *log_path* for post-hoc audit."""
    cmd = [exe, "-p", "--output-format", "json", "--model", model]
    if settings is not None:
        cmd += ["--settings", str(settings), "--permission-mode", "acceptEdits"]
    else:
        cmd += ["--dangerously-skip-permissions"]
    if resume:
        cmd += ["--resume", resume]
    if no_web:
        # Belt and braces with the settings-file deny list: post-cutoff
        # problems stay uncontaminated only if the agent cannot fetch
        # published solutions.
        cmd += ["--disallowedTools", "WebSearch", "WebFetch"]
    if bwrap:
        if sandbox_state is None or root is None:
            raise ProofError("bwrap=True needs sandbox_state and root")
        cmd = _cc_bwrap_prefix(cwd, sandbox_state, root) + cmd
    timed_out, err, envelope = False, None, None
    proc = subprocess.Popen(
        cmd, cwd=str(cwd), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        stdout, stderr = proc.communicate(input=prompt, timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        try:
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        stdout, stderr = proc.communicate()
    log_path.write_text(
        f"### cmd: {' '.join(cmd)}\n### timed_out: {timed_out}\n"
        f"### stdout:\n{stdout}\n### stderr:\n{stderr}\n", encoding="utf-8")
    if not timed_out and proc.returncode != 0:
        err = f"claude CLI exit {proc.returncode}: {(stderr or stdout)[:500]}"
    if stdout:
        try:
            envelope = json.loads(stdout)
        except json.JSONDecodeError:
            pass
    return envelope, timed_out, err
