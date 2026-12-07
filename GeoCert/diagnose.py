"""
Diagnosis layer: turn a model-finder verdict into a *directed* repair signal.

`analyze` (model_finder) tells you a formalization is FALSE or VACUOUS and hands
back a witness; that alone is a pile of coordinates the LLM may not know what to
do with.  This module runs deterministic probes over the same sampled models and
maps the failure to the error *taxonomy*, producing a concrete, actionable
message to feed back into the generation loop.

Probes (each targets one taxonomy class):

  B  unconstrained point     -- a declared point occurs in the goal but in no
                               hypothesis -> goal must hold ∀ that point.
  C  goal arg permutation    -- the goal predicate fails as written, but a
                               permutation of its arguments holds on every
                               non-degenerate model satisfying the hypotheses
                               -> wrong argument order in the goal.
  D  leave-one-out (vacuous) -- dropping one (order-sensitive) hypothesis makes
                               the contradictory system satisfiable.
  D' hyp arg permutation     -- re-ordering one hypothesis's arguments makes the
                               vacuous system satisfiable -> that hypothesis had
                               the wrong argument order (gives the fix directly).
  A  coincident points       -- two named points collide in the witness -> a
                               dropped distinctness (reported as a fallback /
                               first repair step when C and D find nothing).

This module only diagnoses; it does not edit the GeoIR.  The repair loop feeds
the message to the LLM and re-verifies with `analyze`; diagnoses that need a
non-degenerate model surface over successive turns (add distinctness first, then
the arg-order shows up).
"""
from __future__ import annotations

import itertools
from dataclasses import dataclass, field

from GeoIR.IR.parser import App, Group, Program, iter_nodes, parse

from .model_finder import (
    GOAL_LOOSE,
    FinderResult,
    _setup_from_prog,
    _witness,
    analyze,
    sample_feasible,
)
from .render import render

# predicates whose meaning depends on argument order, with arity small enough to
# enumerate permutations.
_ORDER_SENSITIVE = {
    "is_strictly_between": 3, "is_weakly_between": 3, "in_convex_hull": 4,
    "are_concyclic_with_center": 5, "convex_quad": 4, "is_tangent": 3,
}
# predicates that are almost always correct base facts — not the likely bug, so
# leave-one-out culprits of these kinds are filtered out (they participate in the
# contradiction but are not where the error is).
_BASE_PREDS = {"noncollinear", "collinear", "right_angle", "right_angle!",
               "perp", "perp!", "parallel", "parallel!",
               "nondegenerate_of_line", "nondegenerate_of_triangle",
               "nondegenerate_of_angle", "nondegenerate_of_dist_line",
               "nondegenerate_of_parallel", "nondegenerate_of_right_angle",
               "nondegenerate_of_parallelogram", "nondegenerate_of_incircle",
               "nondegenerate_circle"}
_MAX_PERM_ARITY = 5


@dataclass
class Diagnosis:
    verdict: str
    findings: list = field(default_factory=list)
    fixes: list = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return self.verdict == "sound"

    def feedback(self) -> str:
        if self.ok or not self.findings:
            return ""
        head = ("Your GeoIR type-checks but is NOT faithful — a numerical check "
                "found a problem:")
        body = "\n".join(f"  - {f}" for f in self.findings)
        fix = ("\n".join(f"  * {x}" for x in self.fixes) if self.fixes
               else "  * Re-examine the predicate above and return a corrected translation.")
        return (f"{head}\n{body}\n\nLikely fix:\n{fix}\n\nReturn a corrected "
                "GeoIR translation as a JSON object with the same fields.")


# --------------------------------------------------------------------------
# rendering
# --------------------------------------------------------------------------
def _render(node) -> str:
    n = node.inner if isinstance(node, Group) else node
    try:
        return render(n)
    except TypeError:
        return "(…)"


def _unwrap(node):
    return node.inner if isinstance(node, Group) else node


# --------------------------------------------------------------------------
# helpers over models
# --------------------------------------------------------------------------
def _point_names(prog: Program) -> list[str]:
    return [d.name for d in prog.decls if d.kind == "point"]


def _names_in(node) -> set[str]:
    return {nd.name for nd in iter_nodes(node) if type(nd).__name__ == "Ident"}


def _coincident_pairs(witness: dict, tol: float = 1e-4) -> list[tuple[str, str]]:
    pts = [(k, v) for k, v in witness.items() if isinstance(v, tuple)]
    return [(na, nb) for (na, a), (nb, b) in itertools.combinations(pts, 2)
            if (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 < tol]


def _nondegenerate(prog, setup, models, tol: float = 4e-3) -> list:
    """Keep only models in which all named points are pairwise distinct."""
    out = []
    for vec in models:
        w = _witness(prog, vec, setup.free_syms, setup.pinned)
        if not _coincident_pairs(w, tol):
            out.append(vec)
    return out


def _frac_holds(setup, app: App, models) -> float:
    if not models:
        return 0.0
    return sum(1 for vec in models if setup.num.holds(vec, app, tol=GOAL_LOOSE)) / len(models)


def _satisfiable(prog) -> bool:
    s = _setup_from_prog(prog)
    if s is None:
        return False
    models, _ = sample_feasible(s, n_restarts=35, max_models=1)
    return bool(models)


def _assume_stmt_indices(prog: Program) -> list[int]:
    return [j for j, s in enumerate(prog.stmts)
            if isinstance(s, tuple) and s[0] == "assume"]


def _replace_hyp(prog: Program, i: int, new_node) -> Program:
    """A copy of `prog` with its `i`-th hypothesis replaced by `new_node`
    (hypotheses are a read-only view over `stmts` in the new AST)."""
    stmts = list(prog.stmts)
    stmts[_assume_stmt_indices(prog)[i]] = ("assume", new_node)
    return Program(stmts=stmts, goal=prog.goal, source=prog.source)


def _drop_hyp(prog: Program, i: int) -> Program:
    """A copy of `prog` with its `i`-th hypothesis removed."""
    stmts = list(prog.stmts)
    del stmts[_assume_stmt_indices(prog)[i]]
    return Program(stmts=stmts, goal=prog.goal, source=prog.source)


# --------------------------------------------------------------------------
# probes
# --------------------------------------------------------------------------
def _probe_unconstrained(prog: Program) -> list[str]:
    constrained: set[str] = set()
    for h in prog.hypotheses:
        constrained |= _names_in(h)
    for c in prog.constructs:
        constrained |= _names_in(c.expr) | {c.name}
    for ib in prog.incircles:
        constrained |= {ib.name}
        for a in ib.args:
            constrained |= _names_in(a)
    goal_names = _names_in(prog.goal) if prog.goal is not None else set()
    return [p for p in _point_names(prog) if p in goal_names and p not in constrained]


def _probe_goal_permutation(setup, models) -> list[str]:
    out = []
    for nd in iter_nodes(setup.prog.goal):
        if not isinstance(nd, App):
            continue
        if nd.head not in _ORDER_SENSITIVE or len(nd.args) > _MAX_PERM_ARITY:
            continue
        if _frac_holds(setup, nd, models) >= 0.5:
            continue
        best_perm, best = None, 0.8
        for perm in itertools.permutations(range(len(nd.args))):
            if list(perm) == list(range(len(nd.args))):
                continue
            cand = App(nd.head, [nd.args[i] for i in perm], nd.pos)
            f = _frac_holds(setup, cand, models)
            if f > best:
                best, best_perm = f, perm
        if best_perm is not None:
            orig = _render(nd)
            fixed = _render(App(nd.head, [nd.args[i] for i in best_perm],
                                nd.pos))
            out.append(f"the goal `{orig}` fails on every configuration "
                       f"that satisfies the hypotheses, but `{fixed}` "
                       f"holds on all of them — the argument order should be "
                       f"`{fixed}`.")
    return out


def _probe_leave_one_out(prog: Program) -> list[tuple[int, App]]:
    """Order-sensitive hypotheses whose removal makes the system satisfiable."""
    out = []
    for i, h in enumerate(prog.hypotheses):
        node = _unwrap(h)
        if not isinstance(node, App) or node.head in _BASE_PREDS:
            continue
        if _satisfiable(_drop_hyp(prog, i)):
            out.append((i, node))
    return out


def _probe_hyp_permutation(prog: Program) -> list[str]:
    """For a vacuous system, find an order-sensitive hypothesis a permutation of
    whose arguments makes the system satisfiable — gives the fix directly."""
    out = []
    for i, h in enumerate(prog.hypotheses):
        node = _unwrap(h)
        if (not isinstance(node, App) or node.head not in _ORDER_SENSITIVE
                or len(node.args) > _MAX_PERM_ARITY):
            continue
        for perm in itertools.permutations(range(len(node.args))):
            if list(perm) == list(range(len(node.args))):
                continue
            cand = App(node.head, [node.args[i] for i in perm], node.pos)
            if _satisfiable(_replace_hyp(prog, i, cand)):
                orig = _render(node)
                fixed = _render(cand)
                out.append(f"the hypothesis `{orig}` makes the "
                           f"hypotheses contradictory, but `{fixed}` "
                           f"makes them satisfiable — its argument order should be "
                           f"`{fixed}`.")
                break
    return out


# --------------------------------------------------------------------------
def diagnose(src: str, result: FinderResult | None = None,
             n_restarts: int = 80) -> Diagnosis:
    if result is None:
        result = analyze(src, n_restarts=n_restarts)
    d = Diagnosis(verdict=result.verdict)
    if result.verdict == "sound":
        return d
    if result.verdict == "inconclusive":
        d.findings.append("the statement could not be analysed numerically.")
        return d

    try:
        prog = parse(src)
        setup = _setup_from_prog(prog)
    except Exception as e:                       # noqa: BLE001
        d.findings.append(f"diagnosis setup error: {e}")
        return d

    # Probe B — unconstrained point (structural; both verdicts)
    for p in _probe_unconstrained(prog):
        d.findings.append(f"point `{p}` appears in the goal but in NO hypothesis "
                          f"— it is unconstrained, so the goal must hold for EVERY "
                          f"position of `{p}` (almost never intended).")
        d.fixes.append(f"add the hypothesis that defines `{p}` (circumcenter / "
                       f"intersection / foot), or remove `{p}` from the goal.")

    if result.verdict == "false":
        models, _ = sample_feasible(setup, n_restarts=n_restarts, max_models=16)
        nd = _nondegenerate(prog, setup, models)
        perm_lines = _probe_goal_permutation(setup, nd) if nd else []
        for line in perm_lines:
            d.findings.append(line)
            d.fixes.append("reorder the goal predicate's arguments as shown above.")
        if not perm_lines and result.counterexample:
            coinc = _coincident_pairs(result.counterexample)
            if coinc:
                pts = sorted({p for pair in coinc for p in pair})
                d.findings.append(f"in the counterexample these named points "
                                  f"coincide: {', '.join(pts)} — a distinctness or "
                                  f"'second intersection' constraint is missing "
                                  f"(or a predicate's arguments are swapped).")
                d.fixes.append("add the missing distinctness (`assume ( A != B ) ;`) "
                               "/ arc constraints so these points stay distinct, "
                               "then re-check.")
            else:
                wit = ", ".join(f"{k}=({v[0]:.2f},{v[1]:.2f})" if isinstance(v, tuple)
                                else f"{k}={v:.2f}"
                                for k, v in result.counterexample.items())
                d.findings.append(f"a configuration satisfies every hypothesis yet "
                                  f"violates the goal: {wit} — a hypothesis is "
                                  f"missing or the goal is misstated.")

    if result.verdict == "vacuous":
        perm = _probe_hyp_permutation(prog)
        if perm:
            for line in perm:
                d.findings.append(line)
                d.fixes.append("reorder that hypothesis's arguments as shown above.")
        else:
            culprits = _probe_leave_one_out(prog)
            for _, node in culprits:
                d.findings.append(f"the hypotheses are contradictory; dropping "
                                  f"`{_render(node)}` makes them satisfiable — it is "
                                  f"the conflicting constraint, likely with a wrong "
                                  f"argument order or reversed direction.")
                d.fixes.append(f"re-check `{_render(node)}` (argument order / "
                               f"between-direction).")
            if not culprits:
                d.findings.append("the hypotheses have no non-degenerate model "
                                  "(vacuously true) and no single order-sensitive "
                                  "hypothesis is solely responsible — re-examine the "
                                  "angle/length conditions for a misencoded constraint.")
    return d
