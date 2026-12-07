"""
Tokenizer + recursive-descent parser for GeoIR (ir-mathlib grammar).

Surface grammar (mirrors GeoIR/IR/GeoIR.lean)::

    program    ::= stmt* goal
    stmt       ::= ("point" | "real" | "circle") ident ";"
                 | "let" ident "=" expr ";"
                 | "assume" expr ";"
                 | "incircle" ident "of" atom atom atom ";"
    goal       ::= "prove" expr | expr

Statements may interleave (the Lean grammar is continuation-passing), but a
name must be introduced before it is used.

Expressions: `+ - * /` are infix with the usual priorities and unary `-` is
prefix; every other operation is either a comparison (`= != < <= > >=`,
non-chaining), a logical connective (`and or iff ->`, same-operator chains only —
mixing requires parentheses), `not`, or a keyword-headed prefix/mixfix form
whose arguments are atoms (identifier, number, or a parenthesised expression).
`( x , y )` with a comma is a coordinate point literal.

The parser produces a `Program` consumed by the linter and the transpiler.
It is a *pre-check*: Lean elaboration of `fromExternal GeoIR "..."` remains
the ground truth, so this parser accepts a conservative, fully-parenthesised
style that the Lean grammar also accepts.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any

from .mapping import (
    BINOP_WORDS,
    CMP_OPS,
    CONNECTIVE_OPS,
    FORMS,
    HEAD_FORMS,
    IN_CONVEX_HULL_MAX,
    MIXFIX_SEPS,
    PROP_BINOPS,
    QUANTIFIERS,
    STRUCT_KEYWORDS,
)

_FORM_KEYWORDS = set(HEAD_FORMS)          # leading surface tokens of all forms


@dataclass
class Ident:
    name: str
    pos: int


@dataclass
class Num:
    value: str
    pos: int


@dataclass
class PointLit:
    """A coordinate point literal `( x , y )`."""

    x: Any
    y: Any
    pos: int


@dataclass
class App:
    """A keyword-headed form. `head` is the FORMS key (for a mixfix form this
    differs from the leading surface token, e.g. `is_strictly_between`)."""

    head: str
    args: list
    pos: int


@dataclass
class Group:
    """A parenthesised expression `( e )` — semantically identity."""

    inner: Any
    pos: int


@dataclass
class Unary:
    op: str           # '-' | 'not'
    operand: Any
    pos: int


@dataclass
class Binop:
    op: str           # GeoIR token, e.g. '+', '=', 'and'
    left: Any
    right: Any
    pos: int


@dataclass
class Decl:
    name: str
    kind: str         # 'point' | 'real' | 'circle'
    pos: int


@dataclass
class Construct:
    name: str
    expr: Any
    pos: int


@dataclass
class IncircleBind:
    """`incircle S of A B C ;` — binds S to the incircle of triangle ABC
    (universally quantified over the noncollinearity proof)."""

    name: str
    args: list        # the three atoms A B C
    pos: int


@dataclass
class Program:
    stmts: list = field(default_factory=list)   # Decl|Construct|IncircleBind|('assume', expr)
    goal: Any = None
    source: str = ""

    # -- convenience views -------------------------------------------------
    @property
    def decls(self) -> list:
        return [s for s in self.stmts if isinstance(s, Decl)]

    @property
    def constructs(self) -> list:
        return [s for s in self.stmts if isinstance(s, Construct)]

    @property
    def hypotheses(self) -> list:
        return [s[1] for s in self.stmts
                if isinstance(s, tuple) and s[0] == "assume"]

    @property
    def incircles(self) -> list:
        return [s for s in self.stmts if isinstance(s, IncircleBind)]

    @property
    def points(self) -> list[str]:
        return [d.name for d in self.decls if d.kind == "point"]

    @property
    def reals(self) -> list[str]:
        return [d.name for d in self.decls if d.kind == "real"]

    @property
    def circles(self) -> list[str]:
        return [d.name for d in self.decls if d.kind == "circle"]

    @property
    def binder_names(self) -> list[str]:
        """All names introduced, in `intro` order (statement order)."""
        names: list[str] = []
        h = 0
        for s in self.stmts:
            if isinstance(s, (Decl, Construct)):
                names.append(s.name)
            elif isinstance(s, IncircleBind):
                names.append(f"h_{s.name}")
                names.append(s.name)
            else:                       # ('assume', expr)
                h += 1
                names.append(f"h{h}")
        return names


# ==========================================================================
# Errors
# ==========================================================================


class GeoIRSyntaxError(Exception):
    """A lexical or grammatical error, carrying a character offset."""

    def __init__(self, message: str, pos: int):
        super().__init__(message)
        self.message = message
        self.pos = pos

    def located(self, source: str) -> str:
        """`line:col: message` plus the offending line and a caret."""
        line = source.count("\n", 0, self.pos) + 1
        col = self.pos - (source.rfind("\n", 0, self.pos) + 1) + 1
        start = source.rfind("\n", 0, self.pos) + 1
        end = source.find("\n", self.pos)
        if end == -1:
            end = len(source)
        snippet = source[start:end]
        caret = " " * (col - 1) + "^"
        return f"{line}:{col}: {self.message}\n    {snippet}\n    {caret}"


# ==========================================================================
# Tokenizer
# ==========================================================================

_TOKEN_RE = re.compile(
    r"""
      (?P<WS>\s+)
    | (?P<NUM>\d+)
    | (?P<WORD>[A-Za-z][A-Za-z0-9_]*!?'*)
    | (?P<OP>!=|<=|>=|->|[+\-*/<>])
    | (?P<EQ>=)
    | (?P<LPAREN>\()
    | (?P<RPAREN>\))
    | (?P<COMMA>,)
    | (?P<SEMI>;)
    """,
    re.VERBOSE,
)


@dataclass
class Token:
    kind: str
    value: str
    pos: int


def tokenize(src: str) -> list[Token]:
    toks: list[Token] = []
    i = 0
    n = len(src)
    while i < n:
        m = _TOKEN_RE.match(src, i)
        if not m:
            ch = src[i]
            hint = ""
            if ch == "^":
                hint = " — GeoIR has no '^'; use ( sq x )"
            elif ch in "≤≥≠∧∨¬↔→":
                hint = (" — use ASCII GeoIR tokens "
                        "(<=, >=, !=, and, or, not, iff, ->)")
            raise GeoIRSyntaxError(f"unexpected character {ch!r}{hint}", i)
        kind = m.lastgroup
        i = m.end()
        if kind == "WS":
            continue
        toks.append(Token(kind, m.group(), m.start()))
    toks.append(Token("EOF", "", n))
    return toks


# ==========================================================================
# Parser
# ==========================================================================

_ATOM_STARTERS = {"NUM", "LPAREN"}


class _Parser:
    # Cap on expression nesting, to turn pathological input (hundreds of
    # nested parens from a runaway model) into a clean syntax error instead
    # of a RecursionError.
    MAX_DEPTH = 200

    def __init__(self, src: str):
        self.src = src
        self.toks = tokenize(src)
        self.i = 0
        self.depth = 0

    # -- token helpers -----------------------------------------------------
    def peek(self, ahead: int = 0) -> Token:
        return self.toks[min(self.i + ahead, len(self.toks) - 1)]

    def advance(self) -> Token:
        t = self.toks[self.i]
        if t.kind != "EOF":
            self.i += 1
        return t

    def expect(self, kind: str, what: str) -> Token:
        t = self.peek()
        if t.kind != kind:
            got = "end of input" if t.kind == "EOF" else repr(t.value)
            raise GeoIRSyntaxError(f"expected {what}, got {got}", t.pos)
        return self.advance()

    def expect_word(self, word: str, what: str) -> Token:
        t = self.peek()
        if t.kind != "WORD" or t.value != word:
            got = "end of input" if t.kind == "EOF" else repr(t.value)
            raise GeoIRSyntaxError(f"expected {what}, got {got}", t.pos)
        return self.advance()

    # -- program ----------------------------------------------------------
    def parse_program(self) -> Program:
        prog = Program(source=self.src)

        while self.peek().kind != "EOF":
            t = self.peek()
            if t.kind == "WORD" and t.value in ("point", "real"):
                self.advance()
                name = self.expect("WORD", f"a name after `{t.value}`")
                self.expect("SEMI", "`;`")
                prog.stmts.append(Decl(name.value, t.value, name.pos))
                continue
            if (t.kind == "WORD" and t.value == "circle"
                    and self.peek(1).kind == "WORD"
                    and self.peek(2).kind == "SEMI"):
                # `circle S ;` quantifier (vs the `circle O r` constructor,
                # which only occurs inside expressions).
                self.advance()
                name = self.advance()
                self.advance()
                prog.stmts.append(Decl(name.value, "circle", name.pos))
                continue
            if t.kind == "WORD" and t.value == "let":
                self.advance()
                name = self.expect("WORD", "a name after `let`")
                self.expect("EQ", "`=`")
                expr = self.parse_expr()
                self.expect("SEMI", "`;`")
                prog.stmts.append(Construct(name.value, expr, name.pos))
                continue
            if t.kind == "WORD" and t.value == "assume":
                self.advance()
                expr = self.parse_expr()
                self.expect("SEMI", "`;`")
                prog.stmts.append(("assume", expr))
                continue
            if t.kind == "WORD" and t.value == "incircle":
                self.advance()
                name = self.expect("WORD", "a name after `incircle`")
                self.expect_word("of", "`of` (incircle S of A B C)")
                args = [self.parse_atom() for _ in range(3)]
                self.expect("SEMI", "`;`")
                prog.stmts.append(IncircleBind(name.value, args, name.pos))
                continue
            # goal: `prove <expr>` or a bare final proposition
            if t.kind == "WORD" and t.value == "prove":
                self.advance()
            prog.goal = self.parse_expr()
            trailing = self.peek()
            if trailing.kind != "EOF":
                raise GeoIRSyntaxError(
                    "the goal must be the last statement; "
                    f"unexpected {trailing.value!r}", trailing.pos)
            break

        if prog.goal is None:
            raise GeoIRSyntaxError(
                "program has no goal (`prove <proposition>`)", len(self.src))
        return prog

    # -- expressions --------------------------------------------------------
    def _enter(self, pos: int):
        if self.depth >= self.MAX_DEPTH:
            raise GeoIRSyntaxError(
                f"expression nested too deeply (over {self.MAX_DEPTH} levels)",
                pos)
        self.depth += 1

    def parse_expr(self) -> Any:
        """Logical level: `not x`, or same-operator and/or/iff/-> chains."""
        t = self.peek()
        self._enter(t.pos)
        try:
            if t.kind == "WORD" and t.value == "not":
                self.advance()
                return Unary("not", self.parse_cmp(), t.pos)
            node = self.parse_cmp()
            op = None
            while ((self.peek().kind == "WORD"
                    and self.peek().value in BINOP_WORDS)
                   or (self.peek().kind == "OP"
                       and self.peek().value in CONNECTIVE_OPS)):
                nxt = self.advance()
                if op is not None and nxt.value != op:
                    raise GeoIRSyntaxError(
                        f"mixing `{op}` and `{nxt.value}` needs parentheses, "
                        f"e.g. ((p {op} q) {nxt.value} r)", nxt.pos)
                op = nxt.value
                right = self.parse_cmp()
                node = Binop(op, node, right, nxt.pos)
            return node
        finally:
            self.depth -= 1

    def parse_cmp(self) -> Any:
        """Comparison level (non-chaining): arith (= != < <= > >=) arith."""
        left = self.parse_arith()
        t = self.peek()
        if t.kind == "EQ" or (t.kind == "OP" and t.value in CMP_OPS):
            self.advance()
            right = self.parse_arith()
            return Binop(t.value, left, right, t.pos)
        return left

    def parse_arith(self) -> Any:
        node = self.parse_mul()
        while self.peek().kind == "OP" and self.peek().value in ("+", "-"):
            t = self.advance()
            node = Binop(t.value, node, self.parse_mul(), t.pos)
        return node

    def parse_mul(self) -> Any:
        node = self.parse_unary()
        while self.peek().kind == "OP" and self.peek().value in ("*", "/"):
            t = self.advance()
            node = Binop(t.value, node, self.parse_unary(), t.pos)
        return node

    def parse_unary(self) -> Any:
        t = self.peek()
        if t.kind == "OP" and t.value == "-":
            self.advance()
            return Unary("-", self.parse_unary(), t.pos)
        return self.parse_primary()

    def parse_primary(self) -> Any:
        t = self.peek()
        if t.kind == "LPAREN":
            return self.parse_paren()
        if t.kind == "NUM":
            self.advance()
            return Num(t.value, t.pos)
        if t.kind == "WORD":
            if t.value in _FORM_KEYWORDS:
                return self.parse_app()
            if t.value in STRUCT_KEYWORDS:
                raise GeoIRSyntaxError(
                    f"unexpected keyword {t.value!r} inside an expression",
                    t.pos)
            if t.value in MIXFIX_SEPS:
                raise GeoIRSyntaxError(
                    f"{t.value!r} must follow `is`/`are`, e.g. "
                    f"is X {t.value} ...", t.pos)
            if t.value == "not" or t.value in BINOP_WORDS:
                raise GeoIRSyntaxError(
                    f"operator {t.value!r} is missing its left operand "
                    f"(or needs parentheses)", t.pos)
            self.advance()
            return Ident(t.value, t.pos)
        got = "end of input" if t.kind == "EOF" else repr(t.value)
        raise GeoIRSyntaxError(f"expected an expression, got {got}", t.pos)

    def parse_atom(self) -> Any:
        """An argument slot: identifier, number, or a parenthesised form."""
        t = self.peek()
        if t.kind == "LPAREN":
            return self.parse_paren()
        if t.kind == "NUM":
            self.advance()
            return Num(t.value, t.pos)
        if t.kind == "WORD":
            if t.value in _FORM_KEYWORDS:
                keys = HEAD_FORMS.get(t.value, [])
                if len(keys) == 1 and FORMS[keys[0]].arity == 0:
                    self.advance()          # nullary form (`pi`)
                    return App(keys[0], [], t.pos)
                raise GeoIRSyntaxError(
                    f"{t.value!r} is a GeoIR form; to use it as an argument "
                    f"wrap it in parentheses: ( {t.value} ... )", t.pos)
            if (t.value in STRUCT_KEYWORDS or t.value in MIXFIX_SEPS
                    or t.value == "not" or t.value in BINOP_WORDS):
                raise GeoIRSyntaxError(
                    f"expected a point/value argument, got keyword "
                    f"{t.value!r}", t.pos)
            self.advance()
            return Ident(t.value, t.pos)
        got = "end of input" if t.kind == "EOF" else repr(t.value)
        raise GeoIRSyntaxError(
            f"expected a point name, number, or ( … ), got {got}", t.pos)

    def _at_atom_start(self) -> bool:
        t = self.peek()
        if t.kind in _ATOM_STARTERS:
            return True
        return (t.kind == "WORD"
                and t.value not in STRUCT_KEYWORDS
                and t.value not in MIXFIX_SEPS
                and t.value not in BINOP_WORDS
                and t.value != "not")

    def parse_app(self) -> App:
        head = self.advance()           # the leading keyword

        if head.value == "is":
            subject = self.parse_atom()
            sep = self.peek()
            if sep.kind != "WORD" or sep.value not in (
                    "weakly_between", "strictly_between", "in_convex_hull"):
                raise GeoIRSyntaxError(
                    "`is` must continue with weakly_between / "
                    "strictly_between / in_convex_hull", sep.pos)
            self.advance()
            if sep.value == "in_convex_hull":
                pts = []
                while self._at_atom_start() and len(pts) < IN_CONVEX_HULL_MAX:
                    pts.append(self.parse_atom())
                if not pts:
                    raise GeoIRSyntaxError(
                        "in_convex_hull needs at least one point", sep.pos)
                return App("in_convex_hull", [subject] + pts, head.pos)
            key = f"is_{sep.value}"
            a = self.parse_atom()
            b = self.parse_atom()
            return App(key, [subject, a, b], head.pos)

        if head.value == "are":
            args = [self.parse_atom() for _ in range(4)]
            self.expect_word("concyclic_with_center",
                             "`concyclic_with_center` after `are P A B C`")
            args.append(self.parse_atom())
            return App("are_concyclic_with_center", args, head.pos)

        form = FORMS[head.value]
        args = [self.parse_atom() for _ in range(form.arity)]
        return App(head.value, args, head.pos)

    def parse_paren(self) -> Any:
        lp = self.expect("LPAREN", "`(`")
        self._enter(lp.pos)
        try:
            first = self.parse_expr()
            nxt = self.peek()
            if nxt.kind == "COMMA":
                self.advance()
                second = self.parse_expr()
                self.expect("RPAREN", "`)`")
                return PointLit(first, second, lp.pos)
            self.expect("RPAREN", "`)` (or `,` for a coordinate point)")
            return Group(first, lp.pos)
        finally:
            self.depth -= 1


def parse(src: str) -> Program:
    """Parse a GeoIR string, raising `GeoIRSyntaxError` on failure."""
    return _Parser(src).parse_program()


# ==========================================================================
# AST walking helpers
# ==========================================================================


def iter_nodes(node):
    """Depth-first traversal of every AST node under `node`."""
    yield node
    if isinstance(node, App):
        for a in node.args:
            yield from iter_nodes(a)
    elif isinstance(node, PointLit):
        yield from iter_nodes(node.x)
        yield from iter_nodes(node.y)
    elif isinstance(node, Group):
        yield from iter_nodes(node.inner)
    elif isinstance(node, Unary):
        yield from iter_nodes(node.operand)
    elif isinstance(node, Binop):
        yield from iter_nodes(node.left)
        yield from iter_nodes(node.right)


def program_exprs(prog: Program) -> list:
    """Every expression in the program: let bodies, incircle args,
    hypotheses, and the goal."""
    exprs: list = []
    for s in prog.stmts:
        if isinstance(s, Construct):
            exprs.append(s.expr)
        elif isinstance(s, IncircleBind):
            exprs.extend(s.args)
        elif isinstance(s, tuple) and s[0] == "assume":
            exprs.append(s[1])
    if prog.goal is not None:
        exprs.append(prog.goal)
    return exprs


def used_keywords(prog: Program) -> list[str]:
    """Every keyword-headed form appearing anywhere in the program."""
    seen: list[str] = []
    for e in program_exprs(prog):
        for node in iter_nodes(e):
            if isinstance(node, App) and node.head not in seen:
                seen.append(node.head)
    return seen


def classify(node) -> str:
    """Light type classification:
    'prop' | 'real' | 'point' | 'circle' | 'unknown'."""
    if isinstance(node, App):
        return FORMS[node.head].result_kind
    if isinstance(node, PointLit):
        return "point"
    if isinstance(node, Group):
        return classify(node.inner)
    if isinstance(node, Unary):
        return "prop" if node.op == "not" else "real"
    if isinstance(node, Binop):
        return "prop" if node.op in PROP_BINOPS else "real"
    if isinstance(node, Num):
        return "real"
    return "unknown"   # bare identifier — point, real, or circle
