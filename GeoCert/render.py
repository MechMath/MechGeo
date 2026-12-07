"""
Render a GeoIR AST node back to concrete GeoIR surface syntax
(dsl-mathlib grammar).

The transpiler and linter only ever consume the AST, but `GeoCert` needs
to *emit* GeoIR again: the non-degeneracy conditions it computes are spliced
back into the program as `assume ( … ) ;` clauses (see `extractor.py`).  This
module is the inverse of `GeoIR.IR.parser` for the fragment we produce.

Rendering is conservative: every operator application is wrapped in
parentheses and every non-atomic argument of a keyword form is wrapped in
parentheses, so a rendered snippet always re-parses (the parser only accepts
identifiers, numbers, and parenthesised expressions in argument slots).
"""

from __future__ import annotations

from GeoIR.IR.parser import (
    App,
    Binop,
    Group,
    Ident,
    Num,
    PointLit,
    Unary,
)

# Mixfix `is X <sep> A B` forms: FORMS key -> separator word.
_IS_BETWEEN = {
    "is_strictly_between": "strictly_between",
    "is_weakly_between": "weakly_between",
}


def _atom(node) -> str:
    """Render `node` so it is valid in a form's *argument* slot (which only
    accepts identifiers, numbers, and parenthesised expressions)."""
    s = render(node)
    if isinstance(node, (Ident, Num, Group, PointLit)):
        return s                       # already a valid atom
    if isinstance(node, App) and not node.args:
        return s                       # nullary form (`pi`) is a valid atom
    return f"( {s} )"


def render(node) -> str:
    """A GeoIR string that re-parses to a node equivalent to `node`."""
    if isinstance(node, Ident):
        return node.name
    if isinstance(node, Num):
        return node.value
    if isinstance(node, PointLit):
        return f"( {render(node.x)} , {render(node.y)} )"
    if isinstance(node, Group):
        return f"( {render(node.inner)} )"
    if isinstance(node, Unary):
        return f"( {node.op} {render(node.operand)} )"
    if isinstance(node, Binop):
        return f"( {render(node.left)} {node.op} {render(node.right)} )"
    if isinstance(node, App):
        if node.head in _IS_BETWEEN:
            x, a, b = node.args
            return (f"is {_atom(x)} {_IS_BETWEEN[node.head]} "
                    f"{_atom(a)} {_atom(b)}")
        if node.head == "in_convex_hull":
            pts = " ".join(_atom(a) for a in node.args[1:])
            return f"is {_atom(node.args[0])} in_convex_hull {pts}"
        if node.head == "are_concyclic_with_center":
            p, a, b, c, o = node.args
            return (f"are {_atom(p)} {_atom(a)} {_atom(b)} {_atom(c)} "
                    f"concyclic_with_center {_atom(o)}")
        if not node.args:              # nullary form: `pi`
            return node.head
        return node.head + " " + " ".join(_atom(a) for a in node.args)
    raise TypeError(f"cannot render node of type {type(node).__name__}")
