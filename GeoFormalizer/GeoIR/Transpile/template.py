"""
Lean templates for the external GeoIR syntax and the plain Lean statements
used by the formalization benchmark, faithfulness judge, and proof tools.
"""

from __future__ import annotations

import re

# Tactic budgets, matching the GeoExample benchmarks.
HEARTBEATS = 1_000_000
REC_DEPTH = 100_000


def lean_ident(problem_id: str) -> str:
    """A safe Lean theorem name derived from a problem id."""
    s = re.sub(r"[^0-9A-Za-z_]", "_", problem_id)
    if not s or not s[0].isalpha():
        s = "geo_" + s
    return s


def escape_lean_string(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def proof_block(intro_names: list[str], dsimp_set: list[str],
                strategy: str, ring_steps: int,
                simp_grind: bool = False, tolerant: bool = False) -> str:
    """The `by` block: intro everything, algebraize, run the solver.

    `strategy == "sorry"` emits a pure-formalization stub: the statement is
    left for a downstream prover (DESIGN.md §2, principle 3 — GeoFormalizer is
    "silent about the proof"). No `intro`/unfolding is needed since `sorry`
    closes any goal.

    ir-mathlib backend: statements elaborate to raw Mathlib over
    `EuclideanSpace ℝ (Fin 2)`, so algebraization is the single
    `geo_algebraize` macro (GeoTheorem/Euclidean.lean), whose simp set covers
    exactly this raw-Mathlib vocabulary (`+zetaDelta` for `let`-bound points,
    `Nat.cast` literal normalisation, opaque `Geo.px/py` coordinate atoms) and
    rewrites the predicates in goal *and* context down to polynomial
    coordinate arithmetic. `dsimp_set` and `simp_grind` are accepted for
    call-site compatibility but no longer affect the unfolding.
    Conjunctions produced by point-equality algebraization (`P = midpoint ℝ
    A B` ↦ two coordinate equations) are split with `casesm* _ ∧ _` — grind's
    own splitter is unreliable on them and `nlinarith` ignores conjunctive
    hypotheses.
    """
    if strategy == "sorry":
        return "  sorry"
    if strategy == "tauto":
        # Triviality probe: introduce everything, then a purely propositional
        # closer. No `dsimp`/`simp` unfolding — we want to detect goals that are
        # a propositional consequence of the premises *as written* (e.g. a goal
        # `P ∨ Q` whose disjunct `P` is literally a hypothesis). `tauto` reasons
        # only over the boolean structure + `assumption`, so it can never close
        # a goal that needs genuine geometric/algebraic content.
        lines = []
        if intro_names:
            lines.append("  intro " + " ".join(intro_names))
        # `try` so that a failed `tauto` leaves the goal open (→ "unsolved
        # goals", classified proof_fail = "not trivial") instead of raising a
        # tactic error (which would be misread as an inconclusive probe).
        lines.append("  try tauto")
        return "\n".join(lines)
    lines: list[str] = []
    if intro_names:
        lines.append("  intro " + " ".join(intro_names))
    # `tolerant` wraps the algebraization in `try` so a "simp made no progress"
    # error (e.g. when the contradiction is pure arithmetic and mentions none of
    # the geometric predicates) doesn't abort before the closing tactic runs.
    # Used by the vacuity probe, where we must always reach the solver.
    pre = "try " if tolerant else ""
    lines.append(f"  {pre}geo_algebraize")
    lines.append("  try casesm* _ ∧ _")
    # `all_goals` because `geo_algebraize` is simp-based and may close the goal
    # outright; a closing tactic run with no goals left would raise an error.
    if strategy == "nlinarith":
        lines.append("  all_goals nlinarith [sq_nonneg (0:ℝ)]")
    elif strategy == "positivity":
        lines.append("  all_goals positivity")
    else:  # 'grind'
        lines.append(f"  all_goals grind (ringSteps := {ring_steps})")
    return "\n".join(lines)


def informal_comment(problem_nl: str) -> str:
    """A Lean block comment carrying the informal problem statement.

    Embedding it in the generated file makes each ``.lean`` a self-contained
    (informal, formal) pair. ``/-`` / ``-/`` inside the text are neutralized so
    the natural-language statement (which may include `[asy]` figures or stray
    slashes) can't terminate the comment early.
    """
    text = (problem_nl or "").strip()
    if not text:
        return ""
    safe = text.replace("/-", "/ -").replace("-/", "- /")
    return "/- Informal statement:\n" + safe + "\n-/\n"


def with_informal(lean_code: str, problem_nl: str) -> str:
    """Splice the informal statement into ``lean_code`` as a block comment.

    Keeps the ``-- GeoFormalizer generated proof`` marker as the first line (so
    `head -1`/grep tooling still finds the id) and places the informal block
    directly beneath it, ahead of the imports.
    """
    block = informal_comment(problem_nl)
    if not block:
        return lean_code
    if lean_code.startswith("--"):
        first, sep, rest = lean_code.partition("\n")
        if sep:
            return first + "\n" + block + rest
    return block + lean_code


def header(problem_id: str, backend: str, imports: list[str],
           opens: list[str] | None = None) -> str:
    return "\n".join(
        [f"-- GeoFormalizer generated proof: {problem_id}  (backend: {backend})"]
        + [f"import {m}" for m in imports]
        + ([f"open {' '.join(opens)}"] if opens else [])
        + ["",
           f"set_option maxHeartbeats {HEARTBEATS}",
           f"set_option maxRecDepth {REC_DEPTH}",
           ""]
    )


def irlean_file(problem_id: str, geoir_oneline: str, intro_names: list[str],
                dsimp_set: list[str], strategy: str, ring_steps: int,
                simp_grind: bool = False, tolerant: bool = False) -> str:
    """A proof file whose statement is `fromExternal GeoIR "<geoir>"`."""
    name = lean_ident(problem_id)
    body = escape_lean_string(geoir_oneline)
    imports = ["GeoIR.IR.GeoIR"]
    if strategy != "sorry":
        # the proof block algebraizes with `geo_algebraize`
        imports.append("GeoTheorem.Euclidean")
    return (
        header(problem_id, "irlean", imports)
        + f"theorem {name} :\n"
        + f'    fromExternal GeoIR\n      "{body}" := by\n'
        + proof_block(intro_names, dsimp_set, strategy, ring_steps, simp_grind,
                      tolerant)
        + "\n"
    )


def plain_file(problem_id: str, statement: str, intro_names: list[str],
               strategy: str, ring_steps: int,
               simp_grind: bool = False, tolerant: bool = False) -> str:
    """A proof file whose statement is plain Lean emitted by the transpiler
    (probe / judge-rendering form; the pipeline output is `irlean_file`).

    The statement carries its own quantifiers/lets (ir-mathlib statements
    may interleave binders and hypotheses), so there is no separate binder
    list. Imports: GeoIR.IR.GeoIR for the grammar-level definitions
    (`IsConvexQuad`) and GeoTheorem.Euclidean for the `geo_algebraize`
    probe tactic."""
    name = lean_ident(problem_id)
    return (
        header(problem_id, "plain",
               ["GeoIR.IR.GeoIR", "GeoTheorem.Euclidean"])
        + f"theorem {name} :\n"
        + f"    {statement} := by\n"
        + proof_block(intro_names, [], strategy, ring_steps, simp_grind,
                      tolerant)
        + "\n"
    )
