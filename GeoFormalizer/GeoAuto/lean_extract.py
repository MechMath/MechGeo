from __future__ import annotations
import json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "GeoFormalizer"))
sys.path.insert(0, str(ROOT))
from GeoAuto import bench_poly_equiv as B
from lean_sandbox import check_source
import sympy

_PRELUDE = r'''import Mathlib
import GeoTheorem.Basic
open Lean Elab Meta
namespace GeoExtract
def geoDefs : List Name :=
  [``_root_.isParallel, ``_root_.lengthEq, ``_root_.mid, ``_root_.not_collinear,
   ``_root_.isParallelogram, ``_root_.isPerp, ``_root_.isRightAngle,
   ``_root_.equidistFrom, ``_root_.dist, ``_root_.dist_sq_to_line,
   ``_root_.is_incenter, ``_root_.is_tangent_to_incircle, ``_root_.cos_angle,
   ``_root_.sin_angle, ``_root_.cos_sum, ``_root_.sin_sum, ``_root_.on_circumcircle,
   ``_root_.collinear, ``_root_.pt_neq, ``_root_.dist_sq, ``_root_.cross_area,
   ``_root_.is_incenter_poly, ``_root_.is_tangent_to_incircle_poly,
   ``_root_.cos_eq_neg_cos_poly, ``_root_.scalarproduct, ``_root_.is_convex_quad,
   ``_root_.is_inside_triangle, ``_root_.dot_product, ``_root_.is_between,
   ``_root_.is_inside_quad, ``_root_.is_convex_pentagon, ``_root_.is_inside_pentagon,
   ``_root_.is_convex_hexagon, ``_root_.is_acute, ``_root_.same_side,
   ``_root_.concyclic4, ``_root_.is_incenter_oriented, ``_root_.centroid,
   ``_root_.lerp, ``_root_.section_pt]
def unfoldGeo (e : Expr) : MetaM Expr := do
  let mut s : SimpTheorems := {}
  for n in geoDefs do s ← s.addDeclToUnfold n
  let ctx ← Simp.mkContext (simpTheorems := #[s])
  let (r, _) ← Lean.Meta.dsimp e ctx
  return r
def ppStr (e : Expr) : MetaM String := do
  return ((toString (← Lean.PrettyPrinter.ppExpr e)).replace "\n" " ")
def atom (op : String) (l r : Expr) : MetaM Json := do
  return Json.mkObj [("op", Json.str op), ("lhs", Json.str (← ppStr l)),
                     ("rhs", Json.str (← ppStr r))]
partial def atoms (p0 : Expr) : MetaM (Array Json) := do
  let p ← instantiateMVars (← unfoldGeo p0)
  match p.getAppFnArgs with
  | (``And, #[a, b]) => return (← atoms a) ++ (← atoms b)
  | (``Iff, #[a, b]) => return #[Json.mkObj [("op", Json.str "iff"),
        ("left", Json.arr (← atoms a)), ("right", Json.arr (← atoms b))]]
  | (``Or, #[a, b]) => return #[Json.mkObj [("op", Json.str "or"),
        ("left", Json.arr (← atoms a)), ("right", Json.arr (← atoms b))]]
  | (``Not, #[a]) =>
      match a.getAppFnArgs with
      | (``Eq, #[_, l, r]) => return #[← atom "!=" l r]
      | _ => return #[Json.mkObj [("op", Json.str "not"), ("inner", Json.arr (← atoms a))]]
  | (``Ne, #[_, l, r]) => return #[← atom "!=" l r]
  | (``Eq, #[ty, l, r]) =>
      -- Point-level equality (e.g. `M = mid B C`): decompose into the two
      -- coordinate equations instead of dropping it as unsupported, so
      -- binder+defining-hypothesis statements extract the definition.
      if ty.isConstOf ``_root_.Point then
        let lx ← unfoldGeo (Expr.app (Expr.const ``Point.x []) l)
        let rx ← unfoldGeo (Expr.app (Expr.const ``Point.x []) r)
        let ly ← unfoldGeo (Expr.app (Expr.const ``Point.y []) l)
        let ry ← unfoldGeo (Expr.app (Expr.const ``Point.y []) r)
        return #[← atom "=" lx rx, ← atom "=" ly ry]
      else
        return #[← atom "=" l r]
  | (``LT.lt, #[_, _, l, r]) => return #[← atom "<" l r]
  | (``LE.le, #[_, _, l, r]) => return #[← atom "<=" l r]
  | (``GT.gt, #[_, _, l, r]) => return #[← atom ">" l r]
  | (``GE.ge, #[_, _, l, r]) => return #[← atom ">=" l r]
  | (``Exists, _) => return #[Json.mkObj [("op", Json.str "exists"), ("repr", Json.str (← ppStr p))]]
  | _ => return #[Json.mkObj [("op", Json.str "unknown"), ("repr", Json.str (← ppStr p))]]
def extractType (type : Expr) : MetaM Json :=
  forallTelescopeReducing type fun args body => do
    let mut points : Array Json := #[]
    let mut reals : Array Json := #[]
    let mut assumptions : Array Json := #[]
    for a in args do
      let t ← inferType a
      if t.isConstOf ``Point then points := points.push (Json.str (← ppStr a))
      else if t.isConstOf ``Real then reals := reals.push (Json.str (← ppStr a))
      else if (← Meta.isProp t) then assumptions := assumptions ++ (← atoms t)
      else pure ()
    let goal ← atoms body
    return Json.mkObj [("points", Json.arr points), ("reals", Json.arr reals),
                       ("assumptions", Json.arr assumptions), ("goal", Json.arr goal)]
end GeoExtract
elab "#geo_extract_local" : command => do
  let env ← getEnv
  for (nm, info) in env.constants.map₂.toList do
    match info with
    | .thmInfo ti =>
        Elab.Command.liftTermElabM do
          try
            let j ← GeoExtract.extractType ti.type
            IO.println s!"@@GEO@@{nm}@@{j.compress}"
          catch e => IO.println s!"@@GEOERR@@{nm}@@{← e.toMessageData.toString}"
    | _ => pure ()
'''

_GEO_PRELUDE = r'''import Mathlib
import GeoTheorem.Euclidean
open Lean Elab Meta
namespace GeoExtract
def geoSimpLemmas : List Name :=
  [``Geo.collinear_coord, ``Geo.not_collinear_coord, ``Geo.lengthEq_coord,
   ``Geo.isPerp_coord, ``Geo.isParallel_coord, ``Geo.pt_neq_coord,
   ``Geo.is_between_coord, ``Geo.dot_product_coord, ``Geo.scalarproduct_coord,
   ``Geo.dist_sq_coord, ``Geo.mid_coord, ``Geo.centroid_coord, ``Geo.lerp_coord,
   ``Geo.section_pt_coord, ``Geo.cos_angle_coord, ``Geo.sin_angle_coord,
   ``Geo.dist_coord, ``Geo.pt_zero, ``Geo.pt_one,
   ``PiLp.ext_iff, ``Fin.forall_fin_two, ``PiLp.sub_apply, ``PiLp.add_apply,
   ``PiLp.smul_apply, ``Fin.sum_univ_two, ``ne_eq, ``smul_eq_mul,
   ``vsub_eq_sub]
def geoDefsToUnfold : List Name :=
  [``Geo.equidistFrom, ``Geo.isRightAngle, ``Geo.isParallelogram,
   ``Geo.on_circumcircle, ``Geo.cos_sum, ``Geo.sin_sum, ``Geo.cross_area,
   ``Geo.dist_sq_to_line, ``Geo.is_incenter, ``Geo.is_tangent_to_incircle,
   ``Geo.is_incenter_poly, ``Geo.is_tangent_to_incircle_poly,
   ``Geo.cos_eq_neg_cos_poly, ``Geo.is_convex_quad, ``Geo.is_inside_triangle,
   ``Geo.is_inside_quad, ``Geo.is_convex_pentagon, ``Geo.is_inside_pentagon,
   ``Geo.is_convex_hexagon, ``Geo.is_acute, ``Geo.same_side, ``Geo.concyclic4,
   ``Geo.dist_sq_orig, ``Geo.cross_area3, ``Geo.is_incenter_oriented]
def unfoldGeo (e : Expr) : MetaM Expr := do
  let mut s : SimpTheorems := {}
  for n in geoSimpLemmas do s ← s.addConst n
  for n in geoDefsToUnfold do s ← s.addDeclToUnfold n
  let ctx ← Simp.mkContext (simpTheorems := #[s])
  let (r, _) ← Lean.Meta.simp e ctx
  return r.expr
def ppStr (e : Expr) : MetaM String := do
  return ((toString (← Lean.PrettyPrinter.ppExpr e)).replace "\n" " ")
def atom (op : String) (l r : Expr) : MetaM Json := do
  return Json.mkObj [("op", Json.str op), ("lhs", Json.str (← ppStr l)),
                     ("rhs", Json.str (← ppStr r))]
partial def atoms (p0 : Expr) : MetaM (Array Json) := do
  let p ← instantiateMVars (← unfoldGeo p0)
  match p.getAppFnArgs with
  | (``And, #[a, b]) => return (← atoms a) ++ (← atoms b)
  | (``Iff, #[a, b]) => return #[Json.mkObj [("op", Json.str "iff"),
        ("left", Json.arr (← atoms a)), ("right", Json.arr (← atoms b))]]
  | (``Or, #[a, b]) => return #[Json.mkObj [("op", Json.str "or"),
        ("left", Json.arr (← atoms a)), ("right", Json.arr (← atoms b))]]
  | (``Not, #[a]) =>
      match a.getAppFnArgs with
      | (``Eq, #[_, l, r]) => return #[← atom "!=" l r]
      | _ => return #[Json.mkObj [("op", Json.str "not"), ("inner", Json.arr (← atoms a))]]
  | (``Ne, #[_, l, r]) => return #[← atom "!=" l r]
  | (``Eq, #[_, l, r]) => return #[← atom "=" l r]
  | (``LT.lt, #[_, _, l, r]) => return #[← atom "<" l r]
  | (``LE.le, #[_, _, l, r]) => return #[← atom "<=" l r]
  | (``GT.gt, #[_, _, l, r]) => return #[← atom ">" l r]
  | (``GE.ge, #[_, _, l, r]) => return #[← atom ">=" l r]
  | (``Exists, _) => return #[Json.mkObj [("op", Json.str "exists"), ("repr", Json.str (← ppStr p))]]
  | _ => return #[Json.mkObj [("op", Json.str "unknown"), ("repr", Json.str (← ppStr p))]]
def extractType (type : Expr) : MetaM Json :=
  forallTelescopeReducing type fun args body => do
    let mut points : Array Json := #[]
    let mut reals : Array Json := #[]
    let mut assumptions : Array Json := #[]
    for a in args do
      let t ← inferType a
      if ← isDefEq t (Lean.mkConst ``Geo.Point) then points := points.push (Json.str (← ppStr a))
      else if t.isConstOf ``Real then reals := reals.push (Json.str (← ppStr a))
      else if (← Meta.isProp t) then assumptions := assumptions ++ (← atoms t)
      else pure ()
    let goal ← atoms body
    return Json.mkObj [("points", Json.arr points), ("reals", Json.arr reals),
                       ("assumptions", Json.arr assumptions), ("goal", Json.arr goal)]
end GeoExtract
elab "#geo_extract_local" : command => do
  let env ← getEnv
  for (nm, info) in env.constants.map₂.toList do
    match info with
    | .thmInfo ti =>
        Elab.Command.liftTermElabM do
          try
            let j ← GeoExtract.extractType ti.type
            IO.println s!"@@GEO@@{nm}@@{j.compress}"
          catch e => IO.println s!"@@GEOERR@@{nm}@@{← e.toMessageData.toString}"
    | _ => pure ()
'''

# mode="mathlib": ir-mathlib statements — raw Mathlib vocabulary over
# `EuclideanSpace ℝ (Fin 2)` as emitted by the rewritten GeoIR grammar
# (Collinear ℝ {A,B,C}, AffineIndependent ![A,B,C], Inner.inner ℝ (A -ᵥ B)
# (C -ᵥ D), Dist.dist, midpoint ℝ, AffineMap.lineMap, …). The simp set is the
# `to_poly` lemma list (GeoTheorem/ToPolyMacros).  Keep the list here rather
# than invoking the tactic: extraction runs in Meta on theorem *types*, not in
# a tactic goal.  This makes the evaluator follow the same algebraic semantics
# as proofs using `to_poly`, instead of maintaining a second, older expansion
# based only on EuclideanSpaceMacros.
_MATHLIB_PRELUDE = r'''import Mathlib
import GeoIR.IR.GeoIR
import GeoTheorem.EuclideanSpace
import GeoTheorem.ToPolyMacros
open Lean Elab Meta
namespace GeoExtract
def geoSimpLemmas : List Name :=
  [``ToPoly.midpoint, ``ToPoly.centroid, ``ToPoly.centroidMass,
   ``ToPoly.collinear, ``ToPoly.affineIndependent, ``ToPoly.dist,
   ``ToPoly.concyclic, ``ToPoly.dist_orthogonalProjection,
   ``ToPoly.isTangent, ``Affine.Simplex.insphere_center,
   ``Affine.Simplex.insphere_radius, ``EuclideanGeometry.Sphere.mk_center,
   ``EuclideanGeometry.Sphere.mk_radius,
   ``ToPoly.sameRay, ``ToPoly.wbtw, ``ToPoly.sbtw,
   ``ToPoly.angle_eq_pi_div_two, ``ToPoly.angle_eq_pi_div_two',
   ``ToPoly.cos_angle, ``ToPoly.sin_angle, ``ToPoly.cos_angle',
   ``ToPoly.sin_angle', ``ToPoly.areaForm, ``ToPoly.sin_oangle,
   ``ToPoly.IsConvexQuad,
   ``ToPoly.sqrt_sq_add_sq, ``ToPoly.zero_apply, ``ToPoly.apply_zero,
   ``ToPoly.apply_one, ``ToPoly.apply_zero', ``ToPoly.apply_one',
   ``ToPoly.add_apply, ``ToPoly.sub_apply, ``ToPoly.vsub_apply,
   ``ToPoly.real_smul_apply, ``ToPoly.nat_smul_apply,
   ``ToPoly.int_smul_apply, ``ToPoly.eq, ``ToPoly.inner,
   ``ToPoly.norm_eq_norm, ``ToPoly.norm_eq_abs, ``ToPoly.norm,
   ``ToPoly.lineMap, ``ToPoly.not_linearIndependent,
   ``ToPoly.linearIndependent,
   ``Real.dist_eq, ``sq_abs, ``invOf_eq_inv,
   ``PiLp.ext_iff, ``Fin.forall_fin_two, ``PiLp.sub_apply, ``PiLp.add_apply,
   ``PiLp.smul_apply, ``Fin.sum_univ_two, ``ne_eq, ``smul_eq_mul,
   ``vsub_eq_sub, ``not_not]
def geoDefsToUnfold : List Name :=
  [``dotProduct]
def unfoldGeo (e : Expr) : MetaM Expr := do
  let mut s : SimpTheorems := {}
  for n in geoSimpLemmas do s ← s.addConst n
  for n in geoDefsToUnfold do s ← s.addDeclToUnfold n
  let ctx ← Simp.mkContext (simpTheorems := #[s])
  let (r, _) ← Lean.Meta.simp e ctx
  return r.expr
def ppStr (e : Expr) : MetaM String := do
  return ((toString (← Lean.PrettyPrinter.ppExpr e)).replace "\n" " ")
def atom (op : String) (l r : Expr) : MetaM Json := do
  return Json.mkObj [("op", Json.str op), ("lhs", Json.str (← ppStr l)),
                     ("rhs", Json.str (← ppStr r))]
partial def atoms (p0 : Expr) : MetaM (Array Json) := do
  let p ← instantiateMVars (← unfoldGeo p0)
  match p.getAppFnArgs with
  | (``And, #[a, b]) => return (← atoms a) ++ (← atoms b)
  | (``Iff, #[a, b]) => return #[Json.mkObj [("op", Json.str "iff"),
        ("left", Json.arr (← atoms a)), ("right", Json.arr (← atoms b))]]
  | (``Or, #[a, b]) => return #[Json.mkObj [("op", Json.str "or"),
        ("left", Json.arr (← atoms a)), ("right", Json.arr (← atoms b))]]
  | (``Not, #[a]) =>
      match a.getAppFnArgs with
      | (``Eq, #[_, l, r]) => return #[← atom "!=" l r]
      | _ => return #[Json.mkObj [("op", Json.str "not"), ("inner", Json.arr (← atoms a))]]
  | (``Ne, #[_, l, r]) => return #[← atom "!=" l r]
  | (``Eq, #[_, l, r]) => return #[← atom "=" l r]
  | (``LT.lt, #[_, _, l, r]) => return #[← atom "<" l r]
  | (``LE.le, #[_, _, l, r]) => return #[← atom "<=" l r]
  | (``GT.gt, #[_, _, l, r]) => return #[← atom ">" l r]
  | (``GE.ge, #[_, _, l, r]) => return #[← atom ">=" l r]
  | (``Exists, _) => return #[Json.mkObj [("op", Json.str "exists"), ("repr", Json.str (← ppStr p))]]
  | _ => return #[Json.mkObj [("op", Json.str "unknown"), ("repr", Json.str (← ppStr p))]]
def extractType (type : Expr) : MetaM Json :=
  forallTelescopeReducing type fun args body => do
    let ptTy ← mkAppM ``EuclideanSpace #[mkConst ``Real, mkApp (mkConst ``Fin) (mkNatLit 2)]
    let mut points : Array Json := #[]
    let mut reals : Array Json := #[]
    let mut assumptions : Array Json := #[]
    for a in args do
      let t ← inferType a
      if ← isDefEq t ptTy then points := points.push (Json.str (← ppStr a))
      else if t.isConstOf ``Real then reals := reals.push (Json.str (← ppStr a))
      else if (← Meta.isProp t) then assumptions := assumptions ++ (← atoms t)
      else pure ()
    let goal ← atoms body
    return Json.mkObj [("points", Json.arr points), ("reals", Json.arr reals),
                       ("assumptions", Json.arr assumptions), ("goal", Json.arr goal)]
end GeoExtract
elab "#geo_extract_local" : command => do
  let env ← getEnv
  for (nm, info) in env.constants.map₂.toList do
    match info with
    | .thmInfo ti =>
        Elab.Command.liftTermElabM do
          try
            let j ← GeoExtract.extractType ti.type
            IO.println s!"@@GEO@@{nm}@@{j.compress}"
          catch e => IO.println s!"@@GEOERR@@{nm}@@{← e.toMessageData.toString}"
    | _ => pure ()
'''

_LINE = re.compile(r"@@GEO@@([^@]+)@@(.*)")
_ERR = re.compile(r"@@GEOERR@@([^@]+)@@(.*)")


def run_lean_batch(sources: dict[str, str], *, timeout: int = 1800,
                   mode: str = "basic") -> dict[str, dict]:
    """sources: {short_lean_ident: full `theorem <ident> ... := by sorry`}.
    Returns {Batch.<ident>: extracted_json}. Requires each source's declared
    name to equal its key so we can map results back. ``mode`` picks the IR:
    "basic" (GeoTheorem.Basic), "geo" (GeoTheorem.Euclidean, `open Geo`), or
    "mathlib" (ir-mathlib statements in raw Mathlib vocabulary)."""
    prelude = {"geo": _GEO_PRELUDE, "mathlib": _MATHLIB_PRELUDE}.get(
        mode, _PRELUDE)
    open_geo = "open Geo\n" if mode == "geo" else ""
    body = "\n\n".join(sources.values())
    text = prelude + "\nnamespace Batch\n" + open_geo + body + "\nend Batch\n#geo_extract_local\n"
    out = check_source(ROOT, text, timeout)
    result: dict[str, dict] = {}
    for line in out.stdout.splitlines():
        m = _LINE.match(line)
        if m:
            try:
                result[m.group(1)] = json.loads(m.group(2))
            except Exception:
                pass
        elif _ERR.match(line):
            me = _ERR.match(line)
            result[me.group(1)] = {"error": me.group(2)[:200]}
    return result


_COORD_APP = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\s+([01])\b")


def _geo_coords(s: str, points: list[str]) -> str:
    """Rewrite EuclideanSpace coordinate applications `A 0` / `A 1` of known
    point names to the old-IR accessors `A.x` / `A.y`. Newer Mathlib pretty-
    prints the PiLp coercion explicitly (`A.ofLp 0`); strip it first."""
    s = s.replace(".ofLp", "")
    pts = set(points)

    def sub(m: re.Match) -> str:
        if m.group(1) in pts:
            return f"{m.group(1)}.{'x' if m.group(2) == '0' else 'y'}"
        return m.group(0)

    return _COORD_APP.sub(sub, s)


_ANGLE_TRIG = re.compile(
    r"Real\.(cos|sin)\s+\((?:EuclideanGeometry\.)?angle\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)\s+([A-Za-z_][A-Za-z0-9_']*)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)\)")
_ANGLE_SYM = re.compile(
    r"(?:EuclideanGeometry\.)?∠|EuclideanGeometry\.angle")


def _mathlib_trig(s: str) -> str:
    """Rewrite `Real.cos (EuclideanGeometry.angle A B C)` to the checker's
    3-arg `cos_angle A B C` (resp. sin), which LeanModel already
    polynomialises the same way the old Geo lemmas did."""
    return _ANGLE_TRIG.sub(lambda m: f"{m.group(1)}_angle "
                           f"{m.group(2)} {m.group(3)} {m.group(4)}", s)


_INV_NUM = re.compile(r"(\d+)⁻¹")


def _side(model: B.LeanModel, s: str, points: list[str] | None = None,
          geo: bool = False) -> sympy.Expr:
    s = s.replace("√", " Real.sqrt ")  # Mathlib prints Real.sqrt as √
    s = _INV_NUM.sub(r"(1/\1)", s)     # midpoint unfolds print 2⁻¹
    if geo:
        s = _mathlib_trig(s)
        s = _geo_coords(s, points or [])
    expr = B.ExprParser(s).parse()
    return model.real(expr)


def json_to_system(ex: dict, *, source_kind: str = "lean_simp",
                   geo: bool = False) -> B.PolySystem:
    points = list(ex.get("points", []))
    reals = list(ex.get("reals", []))
    model = B.LeanModel(points, reals)
    sysm = B.PolySystem(source_kind=source_kind, points=points, reals=reals)

    def take(atoms: list, into_goal: bool) -> None:
        for a in atoms:
            op = a.get("op")
            try:
                if op == "not":
                    # A negated conjunction of equalities is a point (or
                    # tuple) disequality — e.g. `A ≠ B` after `PiLp.ext_iff`
                    # becomes ¬(A₀ = B₀ ∧ A₁ = B₁). Encode it as the
                    # sum-of-squares side condition Σ (lᵢ - rᵢ)² ≠ 0.
                    inner = a.get("inner") or []
                    if inner and all(i.get("op") == "=" for i in inner):
                        sq_sum = sympy.Integer(0)
                        for i in inner:
                            d = (_side(model, i["lhs"], points, geo)
                                 - _side(model, i["rhs"], points, geo))
                            sq_sum = sq_sum + d ** 2
                        sysm.side_conditions.append(sq_sum)
                        continue
                if op in ("iff", "or", "not", "exists", "unknown"):
                    where = "goal" if into_goal else "assumption"
                    sysm.unsupported.append(f"{where}: structured `{op}` node not reduced to a polynomial system")
                    # Flag so the verdict abstains (undetermined); do NOT flatten
                    # the sub-atoms into the poly lists (that would change meaning,
                    # e.g. `L ↔ R` is not `L ∧ R`).
                    if into_goal:
                        sysm.goal_structured = True
                    else:
                        sysm.assumption_structured = True
                    continue
                poly = (_side(model, a["lhs"], points, geo)
                        - _side(model, a["rhs"], points, geo))
                if op == "=":
                    (sysm.goals if into_goal else sysm.assumptions).append(poly)
                elif op == "!=":
                    sysm.side_conditions.append(poly)
                elif op in ("<", "<="):
                    sysm.inequalities.append(poly)
                elif op in (">", ">="):
                    sysm.inequalities.append(-poly)
            except Exception as exc:  # noqa: BLE001
                sysm.unsupported.append(f"parse `{a.get('lhs','')[:60]}`: {exc}")

    take(ex.get("assumptions", []), into_goal=False)
    take(ex.get("goal", []), into_goal=True)
    B._mark_non_polynomial(sysm)
    return sysm


if __name__ == "__main__":
    want = {"double_two": "theorem double_two (a : ℝ) (h : a = 2) : 2 * a = 4 := by sorry"}
    ext = run_lean_batch(want, mode="mathlib")
    for name, ex in ext.items():
        print(f"\n=== {name} ===")
        if "error" in ex:
            print("  ERROR", ex["error"]); continue
        s = json_to_system(ex)
        print(f"  points={s.points}")
        print(f"  #assumptions={len(s.assumptions)} #goals={len(s.goals)} "
              f"#side={len(s.side_conditions)} #ineq={len(s.inequalities)} "
              f"#unsupported={len(s.unsupported)}")
        for u in s.unsupported[:4]:
            print("   unsupported:", u[:90])
