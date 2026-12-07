"""Sub-goal cofactor certificate hammer.

`GeoCert.certify` works only on a whole GeoIR program whose *goal* is already a
single polynomial equality — which none of the raw `fromExternal` IMO goals are
(they carry `dist`/sqrt, multi-step loci, `∨`-degeneracy). The model-driven
feedback prover instead decomposes by hand into intermediate polynomial `have`
equalities and gets stuck exactly where `nlinarith`/`linarith` cannot find the
certificate. This module is the tool it calls for those sub-goals: given a
polynomial equality goal and the polynomial equalities already in scope (by
name), compute cofactors `cⱼ` with `goal_lhs - goal_rhs = Σ cⱼ·(hypⱼ_lhs -
hypⱼ_rhs)` and emit `linear_combination Σ cⱼ * hⱼ` — the same ideal-membership
reduction `find_certificate` uses, but on an arbitrary Lean sub-goal rather than
the program goal.
"""

from __future__ import annotations

import re
import time

import sympy

from .certify import _poly_safe, _to_lean

# Wall-clock cap on the auto-saturation search (step 2 of cofactor_certificate),
# so a pathological `sympy.reduced` on a large multivariate product can never
# stall the in-process caller (the feedback prover calls this synchronously).
_SAT_BUDGET_SEC = 20.0

# `A.x` / `Point.x` → the sympy symbol `A_x`; the reverse of `_to_lean`.
_COORD = re.compile(r"\b([A-Za-z][A-Za-z0-9_]*)\.(x|y)\b")


def _parse(expr_str: str) -> sympy.Expr:
    """Parse a Lean coordinate arithmetic expression into a sympy expression.

    Handles `A.x`/`A.y` atoms, `^` powers, and ordinary `+ - * /` arithmetic.
    Anything else (unexpanded `dist_sq`, `mid`, function calls) will raise, which
    the caller reports back so the model expands it first.
    """
    s = _COORD.sub(r"\1_\2", expr_str.strip())
    s = s.replace("^", "**")
    return sympy.sympify(s)


def _split_eq(s: str) -> tuple[str, str]:
    """Split `lhs = rhs` on its single top-level `=` (rejecting `==`/`≤`/…)."""
    # normalise unicode/relational forms that are not plain equalities
    for bad in ("≠", "≤", "≥", "<", ">", "==", ":="):
        if bad in s:
            raise ValueError(f"not a plain equality (found {bad!r})")
    parts = s.split("=")
    if len(parts) != 2:
        raise ValueError("expected exactly one '=' in an equality")
    return parts[0], parts[1]


def _reduce_cert(q: sympy.Expr, p_list: list[sympy.Expr], refs: list[str],
                 gens: list) -> list[str] | None:
    """Ideal-membership test: is *q* in ⟨p_list⟩? Return the `linear_combination`
    pieces (``["(c1) * ref1", …]``; empty list means the combination is `0`, i.e.
    close with ``ring``) or ``None`` if *q* is not in the ideal."""
    for order in ("grevlex", "lex"):
        try:
            quotients, remainder = sympy.reduced(q, p_list, *gens, order=order)
        except Exception:                                    # noqa: BLE001
            continue
        if sympy.expand(remainder) != 0:
            continue
        pieces = []
        for c, ref in zip(quotients, refs):
            c = sympy.expand(c)
            if c == 0:
                continue
            pieces.append(f"({_to_lean(c)}) * {ref}")
        return pieces
    return None


def cofactor_certificate(goal: str, hyps: list[dict],
                         nondeg: list[dict] | None = None) -> tuple[bool, str]:
    """Find a `linear_combination` proof of *goal* from *hyps*.

    ``goal`` is ``"lhs = rhs"``; ``hyps`` is a list of ``{"name", "eq"}`` where
    ``eq`` is another ``"lhs = rhs"`` equality currently in scope. Returns
    ``(ok, result)``: on success ``result`` is the closing tactic
    (``"linear_combination …"`` or ``"ring"``); on failure it is a short reason
    the model can act on.

    *nondeg* enables AUTOMATIC saturation. A raw point-construction sub-goal is
    often NOT in the ideal directly, because a spurious coincidence (e.g. the
    chord's second intersection K equalling the vertex A) is an extra solution of
    ⟨hyps⟩; the true relation only holds after multiplying by the squared
    distance of that coincidence. Those squared distances are exactly the
    problem's own ``pt_neq`` non-degeneracy hypotheses. *nondeg* is a list of
    ``{"name", "factor"}`` where ``factor`` is such a squared-distance polynomial
    (``"(K.x-A.x)^2+(K.y-A.y)^2"``) known ``≠ 0`` by hypothesis ``name`` (a
    ``pt_neq``). When the direct membership test fails, each factor (and small
    products) is tried as a multiplier; on success the returned ``result`` is a
    complete `have … := by linear_combination …; rcases mul_eq_zero …` block that
    proves the ORIGINAL goal — the caller/model never has to discover the
    saturation itself.
    """
    try:
        gl, gr = _split_eq(goal)
        q = sympy.expand(_parse(gl) - _parse(gr))
    except Exception as e:                                   # noqa: BLE001
        return False, f"could not parse goal ({e}); give a plain polynomial equality over coordinates like `A.x`, and expand dist_sq/mid first"
    if not _poly_safe(q):
        return False, "goal is not a pure polynomial (radical or variable in a denominator); reason on dist_sq / clear denominators first"
    if q == 0:
        return True, "ring"

    terms: list[tuple[sympy.Expr, str]] = []
    for h in hyps or []:
        name = (h.get("name") or "").strip()
        eq = (h.get("eq") or "").strip()
        if not name or not eq:
            continue
        try:
            hl, hr = _split_eq(eq)
            p = sympy.expand(_parse(hl) - _parse(hr))
        except Exception:                                    # noqa: BLE001
            continue
        if _poly_safe(p) and p != 0:
            terms.append((p, name))
    if not terms:
        return False, "no usable polynomial hypotheses supplied; pass the have-equalities in scope as {name, eq}"

    p_list = [t[0] for t in terms]
    refs = [t[1] for t in terms]

    def _gens_for(*extra):
        return sorted(set().union(q.free_symbols, *[p.free_symbols for p in p_list],
                                  *extra), key=str)

    # 1) direct ideal membership
    pieces = _reduce_cert(q, p_list, refs, _gens_for())
    if pieces is not None:
        return (True, "ring") if not pieces else \
            (True, "linear_combination " + " + ".join(pieces))

    # 2) automatic saturation by the problem's pt_neq squared-distance factors.
    # Only RELEVANT factors are considered — a factor that shares no variable
    # with the goal, or introduces a variable absent from goal+hyps, can never
    # help ideal membership and only inflates the reduction's variable count
    # (which makes `sympy.reduced` blow up / hang). This keeps every reduction
    # in a bounded number of variables, and a wall-clock deadline caps the
    # overall search so the hammer can never stall the caller.
    scope_syms = set(q.free_symbols).union(*[p.free_symbols for p in p_list])
    facs: list[tuple[sympy.Expr, str, str]] = []   # (poly, lean_str, pt_neq_type)
    for nd in nondeg or []:
        fstr = (nd.get("factor") or "").strip()
        nm = (nd.get("name") or "").strip()      # e.g. "pt_neq K A" — a Lean TYPE
        if not fstr or not nm:
            continue
        try:
            fp = sympy.expand(_parse(fstr))
        except Exception:                                    # noqa: BLE001
            continue
        if not (_poly_safe(fp) and fp != 0):
            continue
        fsyms = set(fp.free_symbols)
        # must touch the goal and stay within the goal+hyps variable universe
        if fsyms & set(q.free_symbols) and fsyms <= scope_syms:
            facs.append((fp, fstr, nm))
    # try single factors first, then pairwise products (a second spurious
    # coincidence sometimes needs two saturations, e.g. K=A and a denominator).
    trials: list[list[tuple[sympy.Expr, str, str]]] = [[f] for f in facs]
    for i in range(len(facs)):
        for j in range(i, len(facs)):
            trials.append([facs[i], facs[j]])
    deadline = time.time() + _SAT_BUDGET_SEC
    for combo in trials:
        if time.time() > deadline:
            break
        fp = sympy.expand(sympy.prod([c[0] for c in combo]))
        pieces = _reduce_cert(sympy.expand(q * fp), p_list, refs,
                              _gens_for(fp.free_symbols))
        if pieces is None:
            continue
        body = "ring" if not pieces else "linear_combination " + " + ".join(pieces)
        gl_s, gr_s = gl.strip(), gr.strip()
        fprod = " * ".join(f"({c[1]})" for c in combo)      # ((f1) * (f2) …)
        # each factor ≠ 0 by its pt_neq, found by TYPE via ‹…› (name-independent,
        # so it works whether or not the model renamed/kept the hypothesis):
        def _ne(c):
            return f"(by simpa only [pt_neq] using ‹{c[2]}›)"
        hne = _ne(combo[0])
        for c in combo[1:]:
            hne = f"mul_ne_zero {hne} {_ne(c)}"
        block = (
            f"-- CAS saturated certificate: the goal is not in the ideal directly,\n"
            f"-- but goal·({fprod}) is; that factor ≠ 0 by the pt_neq non-degeneracy.\n"
            f"have hne : ({fprod}) ≠ 0 := {hne}\n"
            f"have hsat : (({gl_s}) - ({gr_s})) * ({fprod}) = 0 := by\n"
            f"  {body}\n"
            f"have hgoal : ({gl_s}) - ({gr_s}) = 0 := by\n"
            f"  rcases mul_eq_zero.mp hsat with h | h\n"
            f"  · exact h\n"
            f"  · exact absurd h hne\n"
            f"linear_combination hgoal")
        return True, block
    return False, "goal is not in the ideal generated by the given hypotheses; the equality does not follow from them alone — add the missing hypothesis/have, or check the statement"
