"""CAS service backing the `geo_cert` Lean tactic (block 2 of the prover).

The tactic reflects its goal and the equality hypotheses in context into
Lean-pretty-printed coordinate polynomials and passes them as one JSON argument:

    {"goal": ["<lhs>", "<rhs>"],
     "hyps": [{"name": "h1", "lhs": "<lhs>", "rhs": "<rhs>"}, ...]}

We turn each `lhs = rhs` into the polynomial `lhs - rhs`, then express the goal
polynomial as a combination `Σ cᵢ·hᵢ` of the hypothesis polynomials (cofactors
via `sympy.reduced`; a zero remainder is the certificate). On success we print
the `linear_combination` term `(c₁) * h1 + (c₂) * h2 + …`; otherwise `FAIL: …`
on stderr with a non-zero exit.

This is the deterministic, search-free half: the model (the agentic session)
does the creative setup and assembly, and calls this for the exact cofactors it
must not guess.
"""
from __future__ import annotations

import json
import re
import sys

import sympy

from .certify import _to_lean


def _parse(s: str) -> sympy.Expr:
    """Lean pretty-printed coordinate expression → sympy. `A.x`/`A.y` become the
    atoms `A_x`/`A_y`; `^` becomes `**`."""
    s = s.replace("^", "**")
    s = re.sub(r"([A-Za-z_][A-Za-z0-9_']*)\.x\b", r"\1_x", s)
    s = re.sub(r"([A-Za-z_][A-Za-z0-9_']*)\.y\b", r"\1_y", s)
    return sympy.sympify(s)


def _cofactors_reduced(q, polys, gens):
    """Fast first try: multivariate division by the hypothesis list. A zero
    remainder gives valid cofactors, but the list is not a Gröbner basis, so a
    nonzero remainder is inconclusive (the goal may still be in the ideal)."""
    for order in ("grevlex", "lex"):
        try:
            quo, rem = sympy.reduced(q, polys, *gens, order=order)
        except Exception:               # noqa: BLE001
            continue
        if sympy.expand(rem) == 0:
            return [sympy.expand(c) for c in quo]
    return None


def _cofactors_undetermined(q, polys, gens, max_deg):
    """Robust: posit each cofactor as a degree-≤`max_deg` polynomial with unknown
    coefficients and solve the linear system `q = Σ cᵢ·polyᵢ`. Returns the exact
    cofactors w.r.t. the original generators, or None if no solution at this
    degree. (`sympy.reduced` is unreliable off a Gröbner basis; this is not.)"""
    monos = list(sympy.itermonomials(gens, max_deg)) if gens else [sympy.Integer(1)]
    coeff_syms, ansatz = [], []
    for i in range(len(polys)):
        cs = list(sympy.symbols(f"_k{i}_0:{len(monos)}"))
        coeff_syms.append(cs)
        ansatz.append(sum(c * m for c, m in zip(cs, monos)))
    expr = sympy.expand(q - sum(a * p for a, p in zip(ansatz, polys)))
    unknowns = [c for cs in coeff_syms for c in cs]
    eqs = sympy.Poly(expr, *gens).coeffs() if gens else [expr]
    sol = sympy.linsolve(eqs, unknowns)
    if not sol:
        return None
    sub = dict(zip(unknowns, list(sol)[0]))
    zero = {u: 0 for u in unknowns}          # free parameters → 0
    out = []
    for cs in coeff_syms:
        cof = sum(sub.get(c, c) * m for c, m in zip(cs, monos))
        out.append(sympy.expand(sympy.sympify(cof).subs(zero)))
    return out


def cofactor_term(goal: list[str], hyps: list[dict]) -> str | None:
    """`Σ cᵢ·hᵢ` proving `goal[0] = goal[1]` from the hyps, or None."""
    q = sympy.expand(_parse(goal[0]) - _parse(goal[1]))
    polys, names = [], []
    for h in hyps:
        polys.append(sympy.expand(_parse(h["lhs"]) - _parse(h["rhs"])))
        names.append(h["name"])
    if sympy.expand(q) == 0:
        return "0"                       # goal is a ring identity
    if not polys:
        return None
    gens = sorted(set().union(q.free_symbols, *[p.free_symbols for p in polys]),
                  key=str)
    quotients = _cofactors_reduced(q, polys, gens)
    if quotients is None:                # fall back to undetermined coefficients
        qdeg = sympy.Poly(q, *gens).total_degree() if gens else 0
        for max_deg in range(max(qdeg, 2), max(qdeg, 2) + 4):
            quotients = _cofactors_undetermined(q, polys, gens, max_deg)
            if quotients is not None:
                break
    if quotients is None:
        return None
    pieces = []
    for c, name in zip(quotients, names):
        if sympy.expand(c) == 0:
            continue
        pieces.append(f"({_to_lean(sympy.expand(c))}) * {name}")
    return " + ".join(pieces) if pieces else "0"


def main() -> int:
    try:
        query = json.loads(sys.argv[1] if len(sys.argv) > 1 else sys.stdin.read())
    except Exception as e:              # noqa: BLE001
        print(f"FAIL: bad query: {e}", file=sys.stderr)
        return 1
    try:
        term = cofactor_term(query["goal"], query.get("hyps", []))
    except Exception as e:              # noqa: BLE001
        print(f"FAIL: {e}", file=sys.stderr)
        return 1
    if term is None:
        print("FAIL: no certificate in the polynomial-equality fragment",
              file=sys.stderr)
        return 1
    print(term)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
