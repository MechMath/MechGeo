from __future__ import annotations

import json
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path

from ..IR import App, Binop, Group, Program, Unary, parse

DEFAULT_WEIGHTS = {"judge": 0.7, "struct": 0.3, "cos": 0.0}
FLOOR_DELTA = 0.3


_DEGENERATE_HEADS = {"collinear", "noncollinear",
                     "is_strictly_between", "is_weakly_between"}


_CAP_RUN = re.compile(r"[A-Z][A-Za-z0-9_]*")
_LABEL = re.compile(r"[A-Z][0-9]?")

_NOT_POINTS = {"I"}

_ENGLISH = {
    "If", "The", "Then", "Show", "Prove", "Suppose", "Let", "We", "Consider",
    "Denote", "Find", "Given", "It", "In", "Is", "Of", "On", "So", "To", "Be",
    "By", "An", "As", "At", "Or", "And", "For", "That", "This", "Such", "With",
    "Are", "Has", "Its", "Line", "Point", "IMO",
}


@dataclass
class FaithfulnessResult:
    problem_id: str
    score: float | None              # None when a requested judge failed
    faithful: bool | None            # F >= threshold for scored candidates
    veto: int                        # 0 if vacuous/trivial else 1
    s_judge: float | None = None     # None when the judge backend is absent
    s_struct: float = 0.0
    s_cos: float | None = None
    weights: dict = field(default_factory=dict)
    detail: dict = field(default_factory=dict)

    def to_dict(self) -> dict:
        return asdict(self)



def _strip(node):
    while isinstance(node, Group):
        node = node.inner
    return node


def _alpha_eq(a, b) -> bool:
    a, b = _strip(a), _strip(b)
    if type(a) is not type(b):
        return False
    if isinstance(a, App):
        return (a.head == b.head and len(a.args) == len(b.args)
                and all(_alpha_eq(x, y) for x, y in zip(a.args, b.args)))
    if isinstance(a, Binop):
        return (a.op == b.op and _alpha_eq(a.left, b.left)
                and _alpha_eq(a.right, b.right))
    if isinstance(a, Unary):
        return a.op == b.op and _alpha_eq(a.operand, b.operand)
    # Ident / Num
    return getattr(a, "name", None) == getattr(b, "name", None) and \
        getattr(a, "value", None) == getattr(b, "value", None)


def _top_disjuncts(node) -> list:
    node = _strip(node)
    if isinstance(node, Binop) and node.op == "or":
        return _top_disjuncts(node.left) + _top_disjuncts(node.right)
    return [node]


def extract_nl_points(nl: str) -> set[str]:
    pts: set[str] = set()
    for run in _CAP_RUN.findall(nl or ""):
        if run in _ENGLISH:
            continue
        # An all-caps (optionally digit-suffixed) run is point notation; a mixed
        # run (e.g. "Suppose") is an English word unless it's a 1-2 char label.
        if run.isupper() or len(run) <= 2:
            pts.update(_LABEL.findall(run))
    return pts - _NOT_POINTS


def structural_issues(prog_or_src) -> list[str]:
    prog = parse(prog_or_src) if isinstance(prog_or_src, str) else prog_or_src
    issues: list[str] = []
    if prog.goal is None:
        return issues
    disjuncts = _top_disjuncts(prog.goal)
    for d in disjuncts:
        for h in prog.hypotheses:
            if _alpha_eq(d, h):
                issues.append(
                    "The goal contains a disjunct that is identical to one of "
                    "the hypotheses, so the theorem is trivially true. State "
                    "the actual thing to prove as the goal; do not include a "
                    "disjunct that simply repeats a premise.")
                break
    if len(disjuncts) > 1:
        for d in disjuncts:
            dd = _strip(d)
            if isinstance(dd, App) and dd.head in _DEGENERATE_HEADS:
                issues.append(
                    f"The goal is weakened by a degeneracy escape hatch "
                    f"(`... or {dd.head} ...`). Remove the `or "
                    f"{dd.head}(...)` disjunct and instead assert "
                    f"non-degeneracy as a HYPOTHESIS (e.g. `assume ( "
                    f"noncollinear ... )`), so the goal states the real claim.")
                break
    return issues


def struct_score(nl: str, prog: Program) -> tuple[float, dict]:
    detail: dict = {}

    formal_pts = set(prog.points)
    nl_pts = extract_nl_points(nl)
    grounded = formal_pts & nl_pts
    coverage = len(grounded) / len(formal_pts) if formal_pts else 1.0
    detail["coverage"] = round(coverage, 3)
    detail["formal_points"] = sorted(formal_pts)
    detail["ungrounded_points"] = sorted(formal_pts - nl_pts)

    disjuncts = _top_disjuncts(prog.goal) if prog.goal is not None else []
    trivial = any(_alpha_eq(d, h)
                  for d in disjuncts for h in prog.hypotheses)
    degenerate = (len(disjuncts) > 1 and
                  any(isinstance(_strip(d), App)
                      and _strip(d).head in _DEGENERATE_HEADS
                      for d in disjuncts))
    detail["trivial_disjunct"] = trivial
    detail["degenerate_escape"] = degenerate

    return coverage, detail

_VETO_VERDICTS = {"vacuous", "trivial"}


def blend(s_struct: float | None, s_judge: float | None, s_cos: float | None,
          *, veto: int = 1, weights: dict | None = None,
          floor_delta: float = FLOOR_DELTA) -> tuple[float, dict]:
    w = dict(weights or DEFAULT_WEIGHTS)
    avail = {}
    if s_struct is not None:
        avail["struct"] = s_struct
    if s_judge is not None:
        avail["judge"] = s_judge
    if s_cos is not None:
        avail["cos"] = s_cos
    if not avail:
        return 0.0, {"used_weights": {}, "blended": 0.0,
                     "judge_floored": False, "veto": veto}
    wsum = sum(w.get(k, 0.0) for k in avail) or 1.0
    used = {k: w.get(k, 0.0) / wsum for k in avail}
    blended = sum(used[k] * avail[k] for k in avail)
    floored = s_judge is not None and s_judge < floor_delta
    if floored:
        blended = min(blended, floor_delta)
    f = veto * blended
    detail = {"used_weights": {k: round(v, 3) for k, v in used.items()},
              "blended": round(blended, 4), "judge_floored": floored,
              "veto": veto}
    return max(0.0, min(1.0, f)), detail


def score_one(problem_id: str, nl: str, geoir: str, *,
              audit_verdict: str | None = None,
              judge_fn=None, cos_fn=None,
              weights: dict | None = None,
              threshold: float = 0.5,
              floor_delta: float = FLOOR_DELTA) -> FaithfulnessResult:
    prog = parse(geoir)
    s_struct, struct_detail = struct_score(nl, prog)
    s_judge = judge_fn(nl, geoir) if judge_fn is not None else None
    s_cos = cos_fn(nl, geoir) if cos_fn is not None else None
    veto = 0 if (audit_verdict in _VETO_VERDICTS) else 1
    f, bdetail = blend(s_struct, s_judge, s_cos, veto=veto, weights=weights,
                       floor_delta=floor_delta)
    judge_detail = getattr(judge_fn, "last_detail", None) if judge_fn else None
    missing_judge = judge_fn is not None and s_judge is None
    if missing_judge:
        bdetail.update(used_weights={}, blended=None)
    return FaithfulnessResult(
        problem_id=problem_id, score=None if missing_judge else round(f, 4),
        faithful=None if missing_judge else (f >= threshold),
        veto=veto, s_judge=(round(s_judge, 4) if s_judge is not None else None),
        s_struct=round(s_struct, 4),
        s_cos=(round(s_cos, 4) if s_cos is not None else None),
        weights=bdetail["used_weights"],
        detail={**struct_detail, **bdetail, "audit_verdict": audit_verdict,
                **({"judge": judge_detail} if judge_detail else {})})


def _formal_for_judge(problem_id: str, geoir: str) -> str:
    from ..Transpile import render_plain, transpile
    try:
        return render_plain(problem_id, geoir).lean_code
    except Exception:               # noqa: BLE001 - try the next rendering
        pass
    try:
        return transpile(problem_id, geoir, prove=False).lean_code
    except Exception:               # noqa: BLE001 - fall back to the raw IR
        pass
    return geoir


class JudgeScorer:
    def __init__(self, spec: str = "deepseek", **judge_kwargs):
        from GeoJudge.judge import Judge
        self.judge = Judge.from_spec(spec, **judge_kwargs)
        self.spec = spec
        self.last_detail: dict | None = None

    def __call__(self, nl: str, geoir: str) -> float | None:
        pid = "faithfulness_probe"
        lean = _formal_for_judge(pid, geoir)
        v = self.judge.score({"id": pid, "nl": nl, "answer": None,
                              "lean": lean})
        self.last_detail = {
            "backend": self.judge.name, "faithful": v.faithful,
            "confidence": v.confidence, "issues": v.issues,
            "reason": v.reason, "error": v.error}
        return v.score      # None on error / unparseable verdict


def make_inloop_scorer(judge_spec: str | None = None,
                       weights: dict | None = None, threshold: float = 0.5):
    judge_fn = make_judge_fn(judge_spec) if judge_spec else None

    def scorer(nl: str, geoir: str) -> FaithfulnessResult:
        return score_one("candidate", nl, geoir, judge_fn=judge_fn,
                         weights=weights, threshold=threshold)
    return scorer, judge_fn


def repair_feedback(geoir: str, fr: "FaithfulnessResult") -> str:
    parts: list[str] = []
    parts += structural_issues(geoir)
    jd = (fr.detail or {}).get("judge") if fr else None
    if jd:
        for it in (jd.get("issues") or []):
            parts.append(str(it))
        if jd.get("reason"):
            parts.append(f"Reviewer note: {jd['reason']}")
    if not parts:
        return ""
    bullet = "\n".join(f"- {p}" for p in parts)
    return ("Your formalization is type-correct but may not faithfully capture "
            f"the problem. Issues found:\n{bullet}\n\nReturn a corrected GeoIR "
            "translation as a JSON object with the same fields, fixing these "
            "without introducing trivial/degenerate goals.")


def make_judge_fn(spec: str = "deepseek", **judge_kwargs) -> JudgeScorer | None:
    return JudgeScorer(spec, **judge_kwargs)


def _cosine(u: list[float], v: list[float]) -> float:
    dot = sum(a * b for a, b in zip(u, v))
    nu = sum(a * a for a in u) ** 0.5
    nv = sum(b * b for b in v) ** 0.5
    return dot / (nu * nv) if nu and nv else 0.0


class CosineScorer:

    def __init__(self, embed_fn, backtranslate_fn=None):
        self.embed_fn = embed_fn
        self.backtranslate_fn = backtranslate_fn

    def __call__(self, nl: str, geoir: str) -> float:
        formal_text = (self.backtranslate_fn(geoir)
                       if self.backtranslate_fn else geoir)
        c = _cosine(self.embed_fn(nl), self.embed_fn(formal_text))
        return max(0.0, min(1.0, 0.5 * (c + 1.0)))


@dataclass
class CalibrationPoint:
    threshold: float
    precision: float
    recall: float
    f1: float
    tp: int
    fp: int
    fn: int
    tn: int

    def to_dict(self) -> dict:
        return asdict(self)


def _confusion(scored: list[tuple[float, bool]], tau: float) -> CalibrationPoint:
    tp = fp = fn = tn = 0
    for f, label in scored:
        pred = f >= tau
        if pred and label:
            tp += 1
        elif pred and not label:
            fp += 1
        elif (not pred) and label:
            fn += 1
        else:
            tn += 1
    prec = tp / (tp + fp) if (tp + fp) else 1.0
    rec = tp / (tp + fn) if (tp + fn) else 1.0
    f1 = 2 * prec * rec / (prec + rec) if (prec + rec) else 0.0
    return CalibrationPoint(round(tau, 4), round(prec, 4), round(rec, 4),
                            round(f1, 4), tp, fp, fn, tn)


def _rescore(items: list[dict], weights: dict | None,
             floor_delta: float) -> list[tuple[float, bool]]:
    out = []
    for it in items:
        c = it["components"]
        f, _ = blend(c["struct"], c.get("judge"), c.get("cos"),
                     veto=c.get("veto", 1), weights=weights,
                     floor_delta=floor_delta)
        out.append((f, bool(it["label"])))
    return out


def sweep_threshold(items: list[dict], *, weights: dict | None = None,
                    floor_delta: float = FLOOR_DELTA,
                    steps: int = 101) -> list[CalibrationPoint]:
    scored = _rescore(items, weights, floor_delta)
    return [_confusion(scored, i / (steps - 1)) for i in range(steps)]


def calibrate(items: list[dict], *, weight_grid: list[dict] | None = None,
              floor_delta: float = FLOOR_DELTA, steps: int = 101,
              objective: str = "f1",
              min_precision: float = 0.0) -> dict:
    grid = weight_grid or [DEFAULT_WEIGHTS]
    best = None
    for w in grid:
        curve = sweep_threshold(items, weights=w, floor_delta=floor_delta,
                                steps=steps)
        for p in curve:
            if p.precision < min_precision:
                continue
            key = (getattr(p, objective), p.f1, -p.threshold)
            if best is None or key > best["key"]:
                best = {"key": key, "weights": w, "point": p, "curve": curve}
    if best is None:                       # min_precision unreachable
        w = grid[0]
        curve = sweep_threshold(items, weights=w, floor_delta=floor_delta,
                                steps=steps)
        best = {"key": None, "weights": w,
                "point": max(curve, key=lambda p: p.f1), "curve": curve}
    return {
        "weights": best["weights"],
        "threshold": best["point"].threshold,
        "precision": best["point"].precision,
        "recall": best["point"].recall,
        "f1": best["point"].f1,
        "confusion": {"tp": best["point"].tp, "fp": best["point"].fp,
                      "fn": best["point"].fn, "tn": best["point"].tn},
        "curve": [p.to_dict() for p in best["curve"]],
    }


def run_faithfulness(entries: list[dict], results_dir: Path | str, *,
                     judge_spec: str | None = None, cos_fn=None,
                     weights: dict | None = None, threshold: float = 0.5,
                     floor_delta: float = FLOOR_DELTA,
                     audit_verdicts: dict | None = None,
                     labels: dict | None = None, log=print) -> dict:
    results_dir = Path(results_dir)
    results_dir.mkdir(parents=True, exist_ok=True)
    judge_fn = make_judge_fn(judge_spec) if judge_spec else None
    audit_verdicts = audit_verdicts or {}

    results: list[FaithfulnessResult] = []
    labelled_items: list[dict] = []
    for e in entries:
        pid = e["id"]
        r = score_one(pid, e.get("nl", ""), e["geoir"],
                      audit_verdict=audit_verdicts.get(pid),
                      judge_fn=judge_fn, cos_fn=cos_fn, weights=weights,
                      threshold=threshold, floor_delta=floor_delta)
        results.append(r)
        if r.score is None:
            log(f"  unscored {pid}: judge returned no verdict")
            continue
        log(f"  F={r.score:<6} {'OK ' if r.faithful else 'BAD'} {pid}  "
            f"(struct={r.s_struct} judge={r.s_judge} veto={r.veto})")
        if labels is not None and pid in labels:
            labelled_items.append({
                "components": {"struct": r.s_struct, "judge": r.s_judge,
                               "cos": r.s_cos, "veto": r.veto},
                "label": bool(labels[pid])})

    faithful = [r.problem_id for r in results if r.faithful]
    payload = {
        "total": len(results),
        "faithful": len(faithful),
        "unscored": sum(r.score is None for r in results),
        "threshold": threshold,
        "weights": weights or DEFAULT_WEIGHTS,
        "floor_delta": floor_delta,
        "judge_spec": judge_spec,
        "results": [r.to_dict() for r in
                    sorted(results, key=lambda r: r.problem_id)],
    }
    if labelled_items:
        payload["calibration"] = calibrate(labelled_items,
                                           floor_delta=floor_delta)
    (results_dir / "faithfulness.json").write_text(
        json.dumps(payload, indent=2), encoding="utf-8")
    log(f"[faithfulness] wrote {results_dir / 'faithfulness.json'}  "
        f"(faithful={len(faithful)}/{len(results)} @ τ={threshold})")
    return payload
