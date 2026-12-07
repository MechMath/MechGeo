"""
GeoProver — LLM proof-search agent for GeoFormalizer's Lean output.

GeoFormalizer formalises a problem and (by default) leaves the proof as
`sorry`. GeoProver is the downstream agent that fills it in: it asks Claude for
a tactic proof, runs Lean, and repairs from the error output until the goal
closes (DESIGN.md §2, principle 3 — "silent about the proof").

Two proving strategies are exposed on ``GeoProver``:

* ``prove_file`` — original single-shot mode: one conversation produces a full
  tactic block; Lean errors are fed back for up to ``max_attempts`` retries.
* ``prove_file_decomposed`` — planner + per-lemma sub-prover mode: one
  planner conversation emits a list of ``have``-lemmas and a combining
  tactic; each lemma is then proved by its own sub-prover conversation, with
  local retries on the failing lemma before escalating to a re-plan.
* ``prove_file_grind_decomposed`` — method M: a planner proposes grind-solvable
  subgoals (statements only) and a fixed symbolic ladder (grind/nlinarith/
  positivity) closes each — the LLM only decomposes, the symbolic engine proves.
* ``prove_file_cascade`` — the full pipeline: whole-theorem grind first (no LLM),
  decomposing only the residual it cannot close (grind ∪ method M).
"""

from .agent import (
    DEFAULT_MODEL,
    GeoProver,
    Lemma,
    Plan,
    ProofError,
    ProofResult,
    assemble_decomposed,
    splice_proof,
    split_theorem,
)
from .prompt import (
    build_grind_planner_prompt,
    build_planner_prompt,
    build_subprover_prompt,
    build_system_prompt,
)

__all__ = [
    "DEFAULT_MODEL", "GeoProver", "Lemma", "Plan", "ProofError", "ProofResult",
    "assemble_decomposed", "build_grind_planner_prompt", "build_planner_prompt",
    "build_subprover_prompt", "build_system_prompt", "splice_proof",
    "split_theorem",
]
