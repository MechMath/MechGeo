"""
System prompt for NL -> GeoIR translation (ir-mathlib grammar).
"""

from __future__ import annotations

from ..IR.mapping import FORMS, Form

# Few-shot examples: (natural language, GeoIR).
FEW_SHOTS: list[tuple[str, str]] = [
    (
        "Let A and B be two points in the plane. Let M be the midpoint of "
        "segment AB. Prove that for any point P, PA^2 + PB^2 = 2*PM^2 + 2*MA^2.",
        "point A; point B; point P; "
        "let M = midpoint A B; "
        "prove ((sq (dist P A)) + (sq (dist P B)) "
        "= 2 * (sq (dist P M)) + 2 * (sq (dist M A)))",
    ),
    (
        "Let A = (1,1), B = (2,3), C = (4,7). Prove that A, B, C are collinear.",
        "let A = (1, 1); let B = (2, 3); let C = (4, 7); "
        "prove (collinear A B C)",
    ),
    (
        "Let A = (1, 2) and B = (4, 6). Find the distance AB.",
        "let A = (1, 2); let B = (4, 6); prove ((dist A B) = 5)",
    ),
    (
        "In triangle ABC, let D, E, F be the midpoints of BC, CA, AB. Prove "
        "that AD^2 + BE^2 + CF^2 = (3/4)(AB^2 + BC^2 + CA^2).",
        "point A; point B; point C; "
        "let D = midpoint B C; let E = midpoint C A; let F = midpoint A B; "
        "prove ((sq (dist A D)) + (sq (dist B E)) + (sq (dist C F)) "
        "= (3 / 4) * ((sq (dist A B)) + (sq (dist B C)) + (sq (dist C A))))",
    ),
    (
        "In a right triangle ABC with the right angle at C, let D be the foot "
        "of the altitude from C to AB. Prove that CD^2 = AD * DB.",
        "point A; point B; point C; point D; "
        "assume (right_angle A C B); "
        "assume (collinear A B D); "
        "assume (perp C D A B); "
        "prove (((sq (dist C D)) = (dist A D) * (dist D B)) "
        "or (collinear A B C))",
    ),
    (
        "Let AB be a diameter of a circle with center O and let C be a point "
        "on the circle other than A and B. Prove that angle ACB is a right "
        "angle.",
        "point A; point B; point C; point O; "
        "assume (O = midpoint A B); "
        "assume ((dist O C) = (dist O A)); "
        "assume (nondegenerate_of_angle A C B); "
        "prove ((angle A C B) = pi / 2)",
    ),
    (
        "Let ABCD be a cyclic quadrilateral. Let P be the intersection of "
        "its diagonals AC and BD. Prove that PA * PC = PB * PD.",
        "point A; point B; point C; point D; point P; "
        "assume (concyclic A B C D); "
        "assume (is P strictly_between A C); "
        "assume (is P strictly_between B D); "
        "prove ((dist P A) * (dist P C) = (dist P B) * (dist P D))",
    ),
]


def _sig(key: str, form: Form) -> str:
    """The surface signature of a form, e.g. `is X strictly_between A B`."""
    letters = "ABCDEFGH"
    if form.sep == "in_convex_hull":
        return "is X in_convex_hull P1 ... Pn"
    if form.sep:                                    # mixfix
        if form.keyword == "are":
            pre, post = ["P", "A", "B", "C"], ["O"]
        else:                                       # is X <sep> A B
            pre = ["X"]
            post = list(letters[: form.arity - form.sep_pos])
        return " ".join([form.keyword, *pre, form.sep, *post])
    if form.arity == 0:
        return form.keyword
    if key in ("lerp",):
        return "lerp t A B"
    if key in ("divide",):
        return "divide A B m n"
    if key in ("circle",):
        return "circle O r"
    if key in ("dist_line",):
        return "dist_line P A B"
    if key in ("sq", "abs", "sqrt", "sin", "cos", "degree"):
        return f"{form.keyword} a"
    if key in ("nondegenerate_circle",):
        return "nondegenerate_circle r"
    if key in ("center", "radius", "is_tangent"):
        return form.keyword + " S" + (" A B" if key == "is_tangent" else "")
    if key in ("xof", "yof"):
        return f"{form.keyword} P"
    return f"{form.keyword} " + " ".join(letters[: form.arity])


def _forms_table(categories: tuple[str, ...]) -> str:
    rows = []
    for key, form in FORMS.items():
        if form.category not in categories:
            continue
        rows.append(f"  {_sig(key, form):<38} — {form.desc}")
    return "\n".join(rows)


# TODO: update `FEW_SHOTS` and `FORMS`
def build_system_prompt() -> str:
    return f"""You translate natural-language plane-geometry problems into **GeoIR**, a small intermediate representation. The Lean elaborator then turns GeoIR into a Lean 4 theorem over Mathlib and tries to prove it.

# GeoIR syntax structure

Usually a GeoIR syntax describes ONE problem, as `;`-separated statements ending with the goal:

  point A ;               introduce a free point of the plane
  real r ;                introduce a free real parameter
  circle S ;              introduce a free circle
  let M = <expr> ;        denote a point, a number, or a circle as M
  incircle S of A B C ;   name the incircle of triangle ABC
  assume <prop> ;         a hypothesis
  prove <prop>            the goal (LAST statement, no trailing `;`)

(They can also be used as a nested sub-formal when needed, such as `point A; point B; prove ((assume A = B; dist A B = 0) and (assume A != B; dist A B != 0))`.)

Statements may interleave, but every name must be introduced BEFORE its first use, and `prove` comes last.

# Point constructors (values in type of point)

  ( x , y )                              — the point with explicit coordinates
  midpoint A B                           — midpoint of segment AB
  centroid A B C                         — centroid of triangle A B C
  lerp t A B                             — `lerp t A B` — the point A + t*(B - A) on line AB, where t is a real number
  divide A B m n                         — `divide A B m n` — the point P on AB with AP : PB = m : n, where m and n are real numbers
  center S                               — the centre of circle S

# Circles (value in type of circle)

  circle O r                             — `circle O r` — the circle with centre O and radius r

# Predicates (proposition)

## About points and lines (arguments are points)
  collinear A B C                        — A, B, C lie on one line
  noncollinear A B C                     — A, B, C form a genuine triangle (not collinear)
  parallel A B C D                       — line AB is parallel to line CD (degenerate lines allowed)
  nondegenerate_of_parallel A B C D      — non-degeneracy of `parallel A B C D`: A != B and C != D
  parallel! A B C D                      — parallel with the non-degeneracy conditions built in
  perp A B C D                           — line AB is perpendicular to line CD
  perp! A B C D                          — perpendicular with the non-degeneracy conditions built in
  right_angle A B C                      — the angle at B (in A B C) is 90 degrees
  nondegenerate_of_right_angle A B C     — non-degeneracy of a right angle A B C: A != B and C != B
  right_angle! A B C                     — right angle with the non-degeneracy conditions built in
  parallelogram A B C D                  — ABCD is a parallelogram (AB ∥ CD and AD ∥ CB)
  nondegenerate_of_parallelogram A B C D — non-degeneracy of a parallelogram ABCD: A != C and B != D
  parallelogram! A B C D                 — parallelogram with the non-degeneracy conditions built in
  concyclic A B C D                      — A, B, C, D lie on one circle (no auxiliary centre needed — PREFERRED when the problem does not name the centre)
  are P A B C concyclic_with_center O    — `are P A B C concyclic_with_center O` — P, A, B, C on a circle centred at O
  is X weakly_between A B                — `is X weakly_between A B` — X on segment AB, endpoints allowed
  is X strictly_between A B              — `is X strictly_between A B` — X strictly inside segment AB
  is X in_convex_hull P1 ... Pn          — `is X in_convex_hull P1 ... Pn` (n <= 6) — X inside the convex hull of P1..Pn (inside a polygon P1...Pn when P1...Pn is a convex polygon)
  nondegenerate_of_line A B              — non-degeneracy of line/segment AB: A != B
  nondegenerate_of_triangle A B C        — non-degeneracy of triangle ABC (same as noncollinear)
  nondegenerate_of_dist_line A B         — non-degeneracy of `dist_line P A B`: A != B
  nondegenerate_of_angle A B C           — non-degeneracy of angle A B C: A != B and B != C
  convex_quad A B C D                    — ABCD is a convex quadrilateral (vertices in cyclic order)
  nondegenerate_of_incircle A B C        — non-degeneracy of the incircle of ABC: ABC is a genuine triangle

## About circle

  nondegenerate_circle r                 — non-degeneracy of a circle of radius r: r != 0, where r is a real number
  is_tangent S A B                       — `is_tangent S A B` — line AB is tangent to circle S, where S is a circle

## Comparisons (arguments are points, circles, or real numbers)

  (a = b)
  (a != b)

## Comparisons (arguments are real numbers)

  (a <= b)
  (a > b)
  (a >= b)
  (a < b)

## Logic connectives

  (p and q)
  (p or q)
  (not p)
  (p iff q)
  (p -> q)

# Functions (value in type of real number)

## arguments are points

  dist A B                               — distance |AB|; for the polynomial-friendly squared form write `sq (dist A B)`
  dot A B C D                            — dot product of vectors AB and CD  (dot A B C D)
  dist_line P A B                        — distance from point P to line AB  (dist_line P A B)
  triangle_area A B C                    — the (unsigned) area of triangle ABC
  xof P                                  — x-coordinate of a point
  yof P                                  — y-coordinate of a point
  angle A B C                            — the undirected angle at B (in A B C), in radians, in [0, pi]

## real number constant

  pi                                     — the constant pi (used as angles in radians)
  NATURAL NUMBER LITERAL                 - any natural literal, such as 0, 1, 2, 3

## Angle and trigonometry

  degree d                               — `degree d` — `d` degrees, converted to radians, for example degree 90 is equal to pi / 2
  sin a                                  — sine (of a radian value, e.g. `sin (angle A B C)`)
  cos a                                  — cosine (of a radian value, e.g. `cos (angle A B C)`)
  sqrt a                                 — real square root
  sq a                                   — the square; `sq (dist A B)` is the squared distance
  abs a                                  — absolute value
  radius S                               — the radius of circle S

## Arithmetic

  a + b   a - b   a * b   a / b     usual priorities; may chain freely
  (- a)                             unary minus

# Others

  ( e )                             used for explicit priority. redundant parentheses are always allowed

# Rules — follow ALL of them

1. `+ - * /` (BUT NOT unary `-`) are ordinary infix arithmetic. EVERY other
   operation must be wrapped in parentheses when it is used as an operand or
   argument: write `(sq (dist A B)) + 1`, `((dist A B) = 5)`,
   `(collinear A B C) or (A = B)`. Do not rely on any other precedence.
2. There is NO `^` (power) operator.
3. Numerals are real numbers. Fractions are `3 / 4`; negatives `- 3`.
4. Coordinates are bare pairs `(1, 2)` — use them ONLY when the problem
   literally gives coordinates. Do not fix points "without loss of
   generality"; that is a proof step, not part of the statement.
5. You can denote an expression of points as a single name with
    `let NAME = expr`, such as some derived points
    (midpoint, centroid, lerp, divide, center). Every OTHER derived point
    (an intersection, a foot of a perpendicular, a second intersection with
    a circle) is a free point pinned down with `assume`s. Example: "D is the
    foot of the perpendicular from C to AB" becomes
   `point D ; assume (collinear A B D) ; assume (perp C D A B) ;`.
6. Non-degeneracy matters. "Triangle ABC" implies
   `assume (nondegenerate_of_triangle A B C) ;`, even if it is mentioned in
   the goal (e.g. "prove line AB is parallel with line CD", where "line"
   implies AB and CD nondegenerate so `nondegenerate_of_line A B` should be used,
   unless proof of nondegeneracy is explicitly required). When a predicate needs
   its own non-degeneracy, either use its `!` variant (`parallel!`, `perp!`,
   `right_angle!`, `parallelogram!`) or add the matching
   `nondegenerate_of_*` assumption. If a non-degeneracy is required but not
   implied by the description of the problem, state the goal as a
   disjunction of the original goal and the degeneracy:
   e.g. `prove ((<realGoal>) or (collinear A B C))`, where `noncollinear A B C`
   is the necessary non-degeneracy while ignored by the problem, so
   `collinear A B C` (i.e. `not (noncollinear A B C)`) is the degeneracy.
   Usually DON'T USE `!` variants on goal unless non-degeneracy is EXPLICITLY
   required to be proved.
7. Position/ordering conditions are important — use them instead of
   dropping them: `is X strictly_between A B` (X on open segment AB),
   `is X weakly_between A B`, `is P in_convex_hull A B C` (P inside
   triangle ABC), `convex_quad A B C D`, etc..
8. Circles: when the problem mentions no centre, prefer `concyclic A B C D`
   (centre-free). When the centre O is used in the description of the problem, use
   `are P A B C concyclic_with_center O` or explicit distance equalities.
   `circle O r`, `center S`, `radius S`, `is_tangent S A B`, and
   `incircle S of A B C ;` cover properties of circle objects.
9. Angles are radians: `angle A B C` is the undirected angle at B, `pi` is the
   constant `pi`, `degree a` converts degrees to radians (where degrees are
   usually a constant or an arithmetic with only contants, but not expressed
   with other objects), and `sin`/`cos` apply to radian values, e.g.
   `(cos (angle A B C)) = 1 / 2`. Add
   `assume (nondegenerate_of_angle A B C) ;` when the problem mentions or implies
   "ABC" is an angle.
10. For a "find X" problem, compute the numeric answer yourself and state it
    as an equality goal, e.g. `prove ((dist A B) = 5)`.
11. Use only ASCII. Identifiers match `[A-Za-z][A-Za-z0-9_']*` (A, B1, MA,
    A'). Never use a keyword from the tables above as a point/real name.

# Output format

Return a JSON object with exactly these fields:
  geoir   — the GeoIR program, as one string
  answer   — for a "find" problem, the numeric/closed-form answer as a
             string; otherwise null
  comment  — one short sentence on your formalisation choices

# Examples

NL: Let A and B be two points in the plane. Let M be the midpoint of segment AB. Prove that for any point P, PA^2 + PB^2 = 2*PM^2 + 2*MA^2.
GeoIR: point A; point B; point P; let M = midpoint A B; prove ((sq (dist P A)) + (sq (dist P B)) = 2 * (sq (dist P M)) + 2 * (sq (dist M A)))

NL: Let A = (1,1), B = (2,3), C = (4,7). Prove that A, B, C are collinear.
GeoIR: let A = (1, 1); let B = (2, 3); let C = (4, 7); prove (collinear A B C)

NL: Let A = (1, 2) and B = (4, 6). Find the distance AB.
GeoIR: let A = (1, 2); let B = (4, 6); prove ((dist A B) = 5)

NL: In triangle ABC, let D, E, F be the midpoints of BC, CA, AB. Prove that AD^2 + BE^2 + CF^2 = (3/4)(AB^2 + BC^2 + CA^2).
GeoIR: point A; point B; point C; let D = midpoint B C; let E = midpoint C A; let F = midpoint A B; prove ((sq (dist A D)) + (sq (dist B E)) + (sq (dist C F)) = (3 / 4) * ((sq (dist A B)) + (sq (dist B C)) + (sq (dist C A))))

NL: In a right triangle ABC with the right angle at C, let D be the foot of the altitude from C to AB. Prove that CD^2 = AD * DB.
GeoIR: point A; point B; point C; point D; assume (nondegenerate_of_triangle A B C); assume (right_angle A C B); assume (collinear A B D); assume (perp C D A B); prove ((sq (dist C D)) = (dist A D) * (dist D B))

NL: Let AB be a diameter of a circle with center O and let C be a point on the circle other than A and B. Prove that angle ACB is a right angle.
GeoIR: point A; point B; point C; let O = midpoint A B; assume (A != B); assume ((dist O C) = (dist O A)); assume (C != A); assume (C != B); prove ((angle A C B) = pi / 2)

NL: Let ABCD be a cyclic quadrilateral. Let P be the intersection of its diagonals AC and BD. Prove that PA * PC = PB * PD.
GeoIR: point A; point B; point C; point D; point P; assume (concyclic A B C D); assume (is P strictly_between A C); assume (is P strictly_between B D); prove ((dist P A) * (dist P C) = (dist P B) * (dist P D))
"""
