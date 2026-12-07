#!/usr/bin/env python3
"""Agentic prover with a verified statement-REPAIR fallback.

Same driver contract as autoprove_claude.py (one agent per problem, driver
verifies everything independently), plus one extra capability: when the
statement as written is FALSE or unprovable due to a formalization defect
(missing non-degeneracy, unsigned-angle ambiguity, excenter loopholes,
broken answer encodings, stray negations, wrong constants...), the agent may
REPAIR the statement and prove the repaired version — but only through a
mechanically checked protocol:

  R1 Establish falsity first — two evidence tiers, informal never counts:
     - kernel (preferred): the driver writes Refute.lean containing
       `theorem <name>_refuted : ¬ (<original statement>) := by sorry`; the
       agent may only fill the sorry.  The driver re-verifies: compiles,
       sorry-free, statement byte-identical to the driver's scaffold (modulo
       whitespace), kernel axioms within the allowed set.
     - cas (fallback, for genuinely kernel-infeasible counterexamples such
       as irrational-only configurations or opaque predicates): the agent
       writes RefuteCAS.py, an exact-arithmetic sympy check of every
       hypothesis and the goal at one explicit witness; the DRIVER
       re-executes it in the offline verifier and parses
       its contract JSON.  Scores as `repair_needs_review`, kept separate
       from the kernel tier and audited more heavily.  --require-kernel-
       refute disables this tier.
     No verified falsity evidence => no repair is accepted.
  R2 Diagnose with the CAS: polynomialize the hypotheses, use Singular
     saturation / primary decomposition to name the degenerate locus the
     counterexample lives on, and derive a standard, coordinate-free
     Mathlib/GeoTheorem side condition excluding it.  A weaker polynomial
     condition may be used only inside the proof, after deriving it from the
     natural non-degeneracy condition suggested by the problem.
  R3 Non-vacuity witness.  The agent writes Witness.lean proving
     `theorem <name>_witness`: one explicit rational configuration satisfies
     ALL hypotheses of the repaired statement.  Driver checks it compiles
     sorry-free with allowed axioms.  This blocks "repairs" that smuggle in
     contradictory hypotheses and hold vacuously. Lean checks the witness
     against the leading telescope of the repaired declaration.
  R4 The repaired theorem (same name, same imports) is proved in the main
     file under the usual compile / sorry / axiom checks.

Scoring: `proved` keeps the strict as-written meaning; a repaired success is
reported separately as status `proved_repaired` with `repaired_proved: true`.
A changed statement whose protocol is incomplete scores `repaired_unjustified`
(a failure).  A verified refutation with no successful repair scores
`refuted_unrepaired` — useful output for bench maintenance in itself.

AUDIT CAVEAT: statement repair is not fully mechanizable.  The driver stores
the original->repaired unified diff, the refutation verdict, and the witness
statement in results/<id>.json; whether the repair is *faithful* (same
mathematical problem, minimal added hypotheses) needs a human or audit-agent
pass over those diffs before any repaired number is reported.

Usage from the repository root:
  BENCH=data/imo14_repair.json bash scripts/run_prover_repair.sh
"""

from __future__ import annotations

import argparse
import difflib
import json
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from autoprove_claude import (  # noqa: E402
    DEFAULT_BENCH,
    PLANNER_SECTION,
    ROOT,
    describe_verify,
    extract_statement,
    norm_ws,
    normalize_problem,
    run_agent,
    axioms_of,
    check_source,
    open_run,
    write_json,
    private_state,
    read_agent_file,
    safe_name,
    strip_comments,
    verify,
)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

REPAIR_PROMPT_TEMPLATE = """\
You are proving a Euclidean plane-geometry theorem in Lean 4 (Mathlib plus \
this repo's GeoTheorem library over `EuclideanSpace ℝ (Fin 2)`).

Target file: {lean_file}
The theorem `{name}` currently ends in `sorry`.

PRIMARY GOAL: replace the `sorry` with a complete kernel-checked proof of \
the statement AS WRITTEN.

FALLBACK GOAL (statement repair): benchmark statements are auto-formalized \
and are sometimes FALSE or unprovable as written. If — and only if — you \
establish that with a kernel-checked refutation, you may repair the \
statement and prove the repaired version, following the REPAIR PROTOCOL \
below to the letter. Every protocol artifact is re-verified mechanically by \
the driver afterwards; a repair that skips or fails any step is scored as a \
plain failure, the same as no proof at all.
{strategy_section}
Compile with:
  cd {root} && lake env lean <file>
Success = exit code 0 AND no "declaration uses 'sorry'" warning.

HARD RULES (each is verified mechanically afterwards; violating any = failure):
- Do NOT change the theorem name or the imports. The theorem statement may \
change ONLY via the full repair protocol.
- No `sorry` / `admit`, no new `axiom` declarations, no `native_decide` — \
in ANY file. Final theorems are checked with `#print axioms`; only propext, \
Classical.choice, Quot.sound are allowed.
- You may add helper lemmas ABOVE a theorem in the same file (same axiom \
rules apply to anything the theorem depends on).
- Do not create or edit any file outside {workdir}.

REPAIR PROTOCOL — all steps are mandatory when you change the statement:

R1. ESTABLISH FALSITY FIRST — an informal argument alone NEVER justifies \
touching the statement (informal "this must be false / infeasible" verdicts \
have a documented track record of being wrong on this benchmark). Two \
accepted evidence tiers, strictly in order of preference:
- R1a KERNEL (preferred; scores `proved_repaired`). {refute_note} \
Typical route: pick an explicit rational counterexample configuration, \
`intro` the universals, push the hypotheses through `to_poly` + `norm_num`.
- R1b CAS (fallback; scores `repair_needs_review`, which is audited more \
heavily). Use ONLY when a kernel refutation is genuinely out of reach — \
e.g. every counterexample configuration is irrational/transcendental \
(cot-of-degrees circumcenters) or an opaque hypothesis predicate cannot be \
instantiated in Lean at your witness. Write {cas_file}: a standalone sympy \
script that (1) constructs ONE explicit counterexample configuration in \
EXACT arithmetic (Rational, sqrt, algebraic numbers — floats or .evalf() \
as evidence are forbidden; the script text is audited), (2) symbolically \
checks EVERY hypothesis of the ORIGINAL statement and its goal at that \
configuration via exact simplification, and (3) prints as its LAST stdout \
line exactly one JSON object:
  {{"witness": {{"A": ["0", "0"], ...}}, "hypotheses": [{{"name": \
"h_sbtw_BDC", "holds": true}}, ...], "goal": {{"holds": false}}}}
with one entry per hypothesis of the original statement, in order. The \
driver RE-EXECUTES this script itself (no network) and requires every \
hypothesis holds=true and the goal holds=false; a script that fabricates \
the JSON without performing real exact checks is caught in audit and voids \
the repair.
If neither tier closes, you have NOT established falsity — go back to \
proving the statement as written; a hunch is not a refutation. When R1b \
succeeds, still upgrade to R1a later if the proof budget allows.

R2. DIAGNOSE the defect and COMPUTE the repair with the CAS — derive the \
side conditions, do not guess them:
- Polynomialize the hypotheses (the same rewriting `to_poly` performs) into \
an ideal I over the coordinates and the goal into g. In Singular: if \
`lift`/`reduce` shows g is not in I, compute the saturation of I at g or \
run a primary decomposition (LIB "primdec.lib"; minAssGTZ) to enumerate the \
irreducible components of the hypothesis variety. Locate the component your \
counterexample lies on; its defining polynomials NAME the degeneracy — a \
collinearity determinant, a coincidence x_i - x_j, a wrong-branch sign, a \
squared bisector admitting the external solution, an excenter branch of a \
tangency encoding.
- Translate that locus into the standard NATURAL, COORDINATE-FREE Lean-side \
hypothesis suggested by the geometry: `A ≠ B`, \
`AffineIndependent ℝ ![A, B, C]`, `¬ Collinear ℝ {{A, B, C}}`, \
`Wbtw`/`Sbtw`, a Mathlib same-side/opposite-side predicate, a sign condition \
on an inner product or `areaForm`, convexity, or \
`center ∈ convexHull ...` for genuine in-tangency. Here "minimal" means the \
least additional GEOMETRIC ASSUMPTION faithful to the intended problem; it \
does NOT mean the weakest coordinate polynomial sufficient for the final \
`nlinarith`.
- PRESENTATION BARRIER (mandatory): do not expose a newly invented raw \
coordinate formula in the repaired theorem statement. In particular, do \
not add hypotheses mentioning projections such as `A 0`, `A 1`, expanded \
coordinate products/sums, or a hand-expanded determinant merely because \
that is what the CAS returned. State the condition using Mathlib or \
GeoTheorem vocabulary (`≠`, `dist`, `‖A - B‖`, inner products, \
`AffineIndependent`, `Collinear`, `Sbtw`, `areaForm`, etc.). If no existing \
predicate fits, define a clearly named coordinate-free geometric predicate \
or lemma above the theorem and document its geometric meaning; do not put \
the coordinate expansion in the public theorem interface. Raw coordinate \
algebra belongs only in helper lemmas/proof bodies after `to_poly`.
- IMPLIED NON-DEGENERACY BARRIER (mandatory): if the CAS says that a weak \
algebraic fact `Q` is sufficient, but the ordinary reading of the problem \
already presupposes a standard stronger non-degeneracy condition `H` (for \
example, "triangle ABC" suggests affine independence/non-collinearity, not \
just one particular determinant factor being nonzero), add `H` to the \
statement, NOT `Q`. Then derive `Q` from `H` inside the proof with a short \
kernel-checked `have`/helper lemma (`H → Q`) before using it. If that \
implication is not routine to prove from library definitions plus \
`to_poly`, the proposed repair has not been justified: choose the correct \
Mathlib formulation or continue the diagnosis. Never replace an intended \
non-degeneracy assumption by a strictly weaker accidental algebraic \
condition solely because the weaker condition makes this proof close.
- Defect families beyond missing non-degeneracy — check for each: unsigned \
`EuclideanGeometry.angle` admitting a reflected ray or external bisector; \
incenter/insphere/tangency encodings admitting excenters; a find-all \
problem encoded as `(∀ config → answer = value) ↔ (value = a ∨ value = b)` \
whose answer is NOT unique (the ∀-side then collapses — re-encode with ∃ or \
split per value); a leading `¬` that a previously added hypothesis has made \
false; auto-bound implicit variables; dropped set/circle membership \
hypotheses; a wrong numeric constant in the goal (recover the true value \
EXACTLY with sympy/Singular via resultants or minimal polynomials, never \
numerically).
- Before proving anything, sanity-check the candidate repair: sample many \
random rational configurations satisfying the repaired hypotheses and \
verify the conclusion exactly in sympy. Any failing sample means the repair \
is still wrong — iterate on R2.

R3. NON-VACUITY WITNESS. Put your witness in {witness_file}, using
`theorem {name}_witness : witnessFor% {name} := by ...`. For every leading
binder of the repaired theorem, give an object or a proof of its hypothesis,
in order, then prove True. Lean checks the dependent existential type.
The driver loads the repaired source, then your witness in a private namespace.
For local testing, import GeoTheorem.Witness and append the witness declaration
to a separate copy of the repaired file. Keep {witness_file} free of duplicate
copies of the repaired theorem and its helpers.

R4. REPAIR MINIMALLY AND FAITHFULLY, then prove. Edit the statement of \
`{name}` in {lean_file}, keeping the name:
- The repaired statement must still formalize the SAME mathematical \
problem. Prefer ADDING the standard natural hypotheses conventionally \
implicit in the problem, rather than proof-specific weaker algebraic \
consequences. Do NOT weaken or \
replace the conclusion unless the conclusion itself is the mis-encoding \
(wrong constant, broken answer encoding, stray negation), and NEVER add a \
hypothesis that assumes the goal or trivializes it.
- Mark every edit with a `-- REPAIR:` comment stating what was wrong and \
why this is the minimal faithful fix (auditors read these, and the driver \
stores the original-vs-repaired diff).
- In that comment, name (1) the geometric Mathlib/GeoTheorem condition added, \
(2) the degenerate CAS component it excludes, and (3) any weaker algebraic \
fact used later plus the local lemma deriving that fact from the added \
geometric condition. A comment that describes only a coordinate polynomial \
is not an acceptable geometric justification.
Then prove the repaired theorem under the same rules as a normal proof.

Library-specific tactic guidance — the coordinate toolkit lives in \
{root}/GeoTheorem/ToPolyMacros.lean and the target file already imports it \
(`import Mathlib` + `import GeoTheorem.ToPolyMacros`); READ its header \
docstring first, it lists every rewrite rule:
- `to_poly` (like `simp`, accepts `at h` / `at *`) rewrites the geometric \
vocabulary (dist, midpoint, Collinear, Wbtw/Sbtw, Concyclic, Sphere \
membership/tangency, angle = π/2, cos/sin of angles, areaForm, lineMap, ...) \
into polynomial equations/inequations over the plain coordinates `p 0`, \
`p 1`. It is `to_basic` (derived → basic vocabulary) followed by \
`basic_to_poly`; use the two halves, or individual `ToPoly.*` lemmas, when \
only a subset should fire. Some rules need side conditions (e.g. \
`ToPoly.sin_angle` needs nonzero vectors, `ToPoly.dist_orthogonalProjection` \
needs distinct points). Do NOT `open ToPoly` (name clashes).
- Not applied automatically but often needed: `ToPoly.eq'`, \
`ToPoly.eq_zero'`, `sq_add_sq_eq_zero`, `concyclic_iff_cospherical`, \
`Affine.Triangle.ToPoly.insphere`.
- After `to_poly`: split conjunctions (`obtain` / `casesm* _ ∧ _`), \
eliminate √ and |·| by squaring (`Real.sqrt_sq`, `sq_abs`, `abs_of_nonneg`, \
...), then close with an explicit `linear_combination` certificate, \
`nlinarith [...]`, or `polyrith`. Prefer `linarith only [...]` / \
`nlinarith [...]` with explicit terms on large contexts; avoid `set` \
(zeta-reduction blowup).
- A useful pattern for equality goals: translate so one point is 0, or \
introduce shifted/WLOG coordinates in a helper lemma over plain real \
variables, prove the algebraic core there, then apply it.

CAS support — actually RUN these tools from the shell; do not try to do \
heavy polynomial algebra in your head or by blind `grind`/`nlinarith` \
grinding. You may also use CAS for the informal algebra: eliminate \
variables, factor goal-minus-hypothesis combinations, solve for \
undetermined ansatz coefficients, and sanity-check a candidate certificate \
on random rational points BEFORE typing it into Lean.
- Singular is installed (`Singular` on PATH). For a hard polynomial \
identity: state the scalar core as a standalone helper lemma over plain \
real variables, have Singular compute cofactors of the goal in the \
hypothesis ideal (`lift`), and transcribe them into a Lean \
`linear_combination` certificate — staging a huge certificate as several \
smaller helper lemmas. Lean re-checks the certificate, so the CAS is never \
trusted.
- sympy is installed (`python3 -c "import sympy"`). If Singular doesn't \
cover your need, you can use sympy for that, while sympy is slower.

Work iteratively: compile, read the errors, fix, recompile. Run compiles in \
the FOREGROUND and wait for them — NEVER end your turn while a compile or \
any background task is still running: this is a headless session, so ending \
your turn terminates it immediately and nothing will wake you up afterwards. \
If a compile fails with "invalid header" / "failed to read file ...olean" \
or dies with SIGBUS, that is TRANSIENT shared-cache contention, not your \
proof: wait 60s and retry the same compile (a few times if needed) before \
changing anything. Try several genuinely different strategies before giving \
up. If in the end you cannot close the proof (repaired or not), restore \
`sorry` in the main theorem so the file still compiles — a broken file is \
worse than an honest sorry; keep a closed Refute.lean / passing \
RefuteCAS.py in place, falsity evidence is a valuable verdict on its own.

When done, print exactly one line of JSON:
{{"proved": true|false, "repaired": true|false, "give_up": true|false, \
"notes": "<one-sentence summary>"}}
`repaired` = you changed the theorem statement. Set `give_up` to true ONLY \
when Refute.lean is closed and kernel-checked but you conclude that no \
faithful repair is currently in reach. This is an advisory progress signal: \
it does NOT end the task while driver wall-clock/resume budget remains, and \
the next turn will require a materially different strategy.
"""

REFUTE_NOTE_SCAFFOLD = """\
The file {refute_file} already contains
  theorem {name}_refuted : ¬ (<original statement>) := by sorry
Replace ONLY that `sorry` with a kernel-checked proof. Helper lemmas above \
the theorem are fine, but do NOT edit its statement — the driver compares \
it byte-for-byte against its own scaffold afterwards."""

REFUTE_NOTE_FREEFORM = """\
Create {refute_file} containing exactly one theorem `{name}_refuted` whose \
statement is the literal negation `¬ (<original statement>)` — restate the \
original VERBATIM under the negation (this file is audited) — and prove it \
kernel-checked (`:= by` form)."""

REPAIR_STRATEGY_SECTION = """
STRATEGY — derive your OWN informal solution first, then formalize it. \
No external natural-language statement or solution is provided, and you must \
not seek one: everything informal must come from your own reasoning.
1. Read the formal Lean statement and reconstruct, by yourself, what the \
problem says geometrically. Work out a complete human-style mathematical \
proof (key lemmas, auxiliary points, angle chases, similar triangles, \
symmetries, algebraic identities) and write the plan down in a comment or \
scratch note. A brute-force `to_poly` + Grobner blast with no informal \
insight has already been tried and failed on problems of this difficulty.
2. Map each informal step onto a formal counterpart: a helper lemma proved \
geometrically from Mathlib lemmas, or a small algebraic identity closed \
with `to_poly` + an explicit certificate (computed with Singular/sympy, \
not guessed), or a mix. Prefer several small helper lemmas mirroring the \
informal proof over one giant polynomial reduction.
3. Watch for gaps between your informal reading and the formal statement: \
"strictly inside" encoded as `convexHull` membership, unsigned \
`EuclideanGeometry.angle`, dropped or weakened side conditions. A gap has \
two very different resolutions — (a) the statement is still TRUE, just \
harder or uglier: prove it as written; (b) the statement is FALSE because \
of the gap: that is exactly what the REPAIR PROTOCOL is for. Decide (a) vs \
(b) by looking for an actual counterexample, not by convenience.
"""

RESUME_PROMPT = """\
You are resuming the same proving/repair task: your previous turn ended, \
but the task is NOT yet independently verified as complete.

Latest independent verification:
{verdict}

IMPORTANT: a previous `give_up=true` report is advisory only and does NOT \
end this task. The driver has deliberately resumed you because verified \
wall-clock and resume budget remain. Do not merely repeat the same \
assessment. Preserve every verified artifact, then change strategy: split \
the remaining proof into smaller lemmas, derive a checkable CAS certificate, \
try a different faithful minimal repair, or prove the statement as written. \
Use the remaining budget actively.

Continue until ONE of these verified end states holds for `{name}`:
(a) proved AS WRITTEN in {lean_file}: exit code 0, no sorry, `#print \
axioms` within propext / Classical.choice / Quot.sound; or
(b) the FULL repair protocol is satisfied: falsity evidence in place \
(kernel tier: {refute_file} closes `{name}_refuted` with its statement \
untouched; or CAS tier: {cas_file} passes the driver's own re-execution — \
every hypothesis holds=true, goal holds=false, exact arithmetic), \
{witness_file} closes `{name}_witness` for the repaired hypotheses, and \
the repaired `{name}` is proved in {lean_file} — all sorry-free with \
allowed axioms.
Compile with:
  cd {root} && lake env lean <file>

CRITICAL: run compiles in the FOREGROUND and wait for them inside this \
turn. NEVER end your turn while a compile or any background task is still \
running — this is a headless session; ending your turn terminates it \
immediately and nothing wakes you up afterwards. All HARD RULES and the \
REPAIR PROTOCOL from the original task still apply.

REPAIR INTERFACE REMINDER: never add a raw coordinate polynomial (`A 0`, \
`A 1`, expanded determinants, etc.) as a new theorem hypothesis. Express \
the repair with a coordinate-free Mathlib/GeoTheorem condition. If the proof \
only needs a weaker algebraic fact Q while the problem suggests a stronger \
standard non-degeneracy condition H, put H in the theorem and prove H → Q \
locally before using Q. A repaired statement violating either rule is not a \
faithful repair even if it compiles.

When done, print exactly one line of JSON:
{{"proved": true|false, "repaired": true|false, "give_up": true|false, \
"notes": "<one-sentence summary>"}}
"""


def build_refute_scaffold(problem: dict) -> tuple[str, str] | None:
    """Driver-authored Refute.lean: ``<name>_refuted : ¬ (<original>)``.

    Returns (file_source, expected_statement) so the verifier can later
    demand the agent left the statement untouched.  Only the generated
    Binder-bearing theorems are converted to ``¬ (∀ binders, conclusion)``.
    The original source preamble is retained so local notation and namespace
    declarations used by the statement remain available.
    """
    name = problem["theorem_name"]
    m = re.match(rf"theorem\s+{re.escape(name)}\b", problem["formal"])
    if m is None:
        return None
    rest = problem["formal"][m.end():]

    # Find the theorem's top-level result colon.  Type annotations inside
    # binders are nested in (), [] or {}, and comments may contain arbitrary
    # punctuation, so a plain regex (the old implementation) only worked for
    # binder-free theorems.
    depth = 0
    block_comment_depth = 0
    line_comment = False
    result_colon = None
    i = 0
    while i < len(rest):
        pair = rest[i:i + 2]
        if line_comment:
            if rest[i] == "\n":
                line_comment = False
            i += 1
            continue
        if block_comment_depth:
            if pair == "/-":
                block_comment_depth += 1
                i += 2
                continue
            if pair == "-/":
                block_comment_depth -= 1
                i += 2
                continue
            i += 1
            continue
        if pair == "--":
            line_comment = True
            i += 2
            continue
        if pair == "/-":
            block_comment_depth = 1
            i += 2
            continue
        ch = rest[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0:
            result_colon = i
            break
        i += 1
    if result_colon is None:
        return None

    binders = rest[:result_colon].strip()
    conclusion = rest[result_colon + 1:].strip()
    prop = f"∀ {binders}, {conclusion}" if binders else conclusion
    stmt = f"theorem {name}_refuted :\n    ¬ ({prop})"
    theorem_in_source = re.search(
        rf"\btheorem\s+{re.escape(name)}\b", problem["lean"])
    if theorem_in_source is None:
        return None
    preamble = problem["lean"][:theorem_in_source.start()].rstrip()
    src = (
        f"{preamble}\n\n"
        "set_option maxHeartbeats 1000000\n"
        "set_option maxRecDepth 100000\n\n"
        "-- Driver-generated refutation scaffold for the ORIGINAL statement.\n"
        "-- HARD RULE: do not edit the theorem statement below; only replace\n"
        "-- the final `sorry` (helper lemmas may be added above it).\n"
        f"{stmt} := by\n  sorry\n")
    return src, stmt


RACE_MARKS = ("invalid header", "unexpected end of input",
              "failed to read file")


def verify_aux_file(path: Path, thm_name: str, lean_timeout: int,
                    expected_statement: str | None = None,
                    repaired_source: str | None = None, repaired_name: str | None = None) -> dict:
    """Independent check of an agent-side protocol file (Refute/Witness).

    Cheap textual sorry pre-check first, so the resume loop never pays a
    Mathlib compile for a scaffold the agent has not closed yet.
    """
    out: dict = {"present": False, "compile_ok": False, "sorry_free": False,
                 "statement_ok": None, "axioms": None, "axioms_ok": False,
                 "ok": False, "statement": None, "error": None}
    if not path.exists():
        out["error"] = "file missing"
        return out
    out["present"] = True
    try:
        src = read_agent_file(path)
    except OSError as e:
        out["error"] = f"cannot read file: {e}"
        return out
    if re.search(r"\b(sorry|admit)\b", strip_comments(src)):
        out["error"] = "contains sorry/admit (not compiled)"
        return out
    out["statement"] = extract_statement(strip_comments(src), thm_name)
    if expected_statement is not None:
        out["statement_ok"] = (
            out["statement"] is not None
            and norm_ws(out["statement"]) == norm_ws(expected_statement))

    probe_name = thm_name
    if repaired_source is not None:
        # Check the submitted witness against the telescope of the actual repaired
        # declaration, in the same Lean environment. Conflicting helpers fail closed.
        imports = [line for line in src.splitlines() if line.startswith("import ")]
        body = "\n".join(line for line in src.splitlines() if not line.startswith("import "))
        probe_name = "MechGeoVerifiedWitness"
        expected = f"witnessFor% {repaired_name}"
        src = ("import GeoTheorem.Witness\n" + "\n".join(imports) + "\n" + repaired_source
               + "\nnamespace MechGeoSubmittedWitness\n" + body
               + f"\nend MechGeoSubmittedWitness\ntheorem {probe_name} : {expected} := "
               + f"MechGeoSubmittedWitness.{thm_name}\n")
    probe = src.rstrip() + f"\n\n#print axioms {probe_name}\n"
    for attempt in range(4):
        try:
            proc = check_source(ROOT, probe, lean_timeout)
        except Exception as e:  # TimeoutExpired or spawn failure
            out["error"] = f"verify compile failed: {e}"
            return out
        log = (proc.stdout or "") + (proc.stderr or "")
        raced = (proc.returncode not in (0, 1)
                 or any(mark in log for mark in RACE_MARKS))
        if not raced or attempt == 3:
            break
        time.sleep(60)
    out["compile_ok"] = proc.returncode == 0
    if repaired_source is not None:
        out["statement_ok"] = out["compile_ok"]
    out["sorry_free"] = "declaration uses 'sorry'" not in log
    out["axioms"] = axioms_of(log, probe_name)
    out["axioms_ok"] = out["axioms"] is not None and set(out["axioms"]) <= ALLOWED_AXIOMS
    if not out["compile_ok"]:
        out["error"] = log[-2000:]
    out["ok"] = (out["compile_ok"] and out["sorry_free"]
                 and out["axioms_ok"] and out["statement_ok"] is not False)
    return out


def verify_cas_refutation(work: Path, args) -> dict:
    """Re-execute the agent's CAS refutation script and parse its verdict.

    Trust model — weaker than the kernel tier, by design: the script is
    agent-authored, so re-execution catches self-deception and arithmetic
    slips, not deliberate fabrication; the script and its output land in
    results/<id>.json for the mandatory audit of every `repair_needs_review`.
    """
    out: dict = {"present": False, "ran": False, "hyps_ok": None,
                 "goal_false": None, "n_hypotheses": None,
                 "float_suspect": False, "ok": False,
                 "output_tail": None, "error": None}
    path = work / "RefuteCAS.py"
    if not path.exists():
        out["error"] = "file missing"
        return out
    out["present"] = True
    try:
        src = read_agent_file(path)
    except OSError as e:
        out["error"] = f"cannot read file: {e}"
        return out
    # Soft audit flag only: floats in the script don't auto-fail (comments,
    # sanity prints), but auditors should look at flagged scripts first.
    out["float_suspect"] = bool(
        re.search(r"\.evalf\s*\(|\bfloat\s*\(|\bnumpy\b|\bnp\.", src))
    try:
        proc = check_source(ROOT, src, args.cas_timeout, cas=True)
    except (subprocess.TimeoutExpired, OSError, RuntimeError) as e:
        out["error"] = f"re-execution failed: {e}"
        return out
    out["ran"] = True
    out["output_tail"] = ((proc.stdout or "") + (proc.stderr or ""))[-1500:]
    if proc.returncode != 0:
        out["error"] = f"script exit {proc.returncode}"
        return out
    data = None
    for line in reversed((proc.stdout or "").strip().splitlines()):
        line = line.strip()
        if line.startswith("{"):
            try:
                data = json.loads(line)
            except json.JSONDecodeError:
                pass
            break
    if (not isinstance(data, dict) or "goal" not in data
            or not isinstance(data.get("hypotheses"), list)):
        out["error"] = "no contract JSON on last stdout line"
        return out
    hyps = data["hypotheses"]
    out["n_hypotheses"] = len(hyps)
    out["hyps_ok"] = bool(hyps) and all(isinstance(h, dict) and h.get("holds") is True
                         for h in hyps)
    out["goal_false"] = (isinstance(data["goal"], dict)
                         and data["goal"].get("holds") is False)
    out["ok"] = bool(out["hyps_ok"] and out["goal_false"])
    return out


def verify_full(problem: dict, work: Path, lean_path: Path,
                refute_stmt: str | None, args) -> dict:
    """Main-file verification plus repair-protocol verification."""
    mv = verify(problem, lean_path, args.lean_timeout)
    out: dict = {"main": mv, "statement_changed": False,
                 "final_statement": None, "diff": None,
                 "refute": None, "refute_cas": None, "refute_tier": None,
                 "witness": None, "scaffold": refute_stmt is not None,
                 "refuted": False, "repaired_proved": False, "ok": False}
    try:
        src = read_agent_file(lean_path)
        out["final_statement"] = extract_statement(
            strip_comments(src), problem["theorem_name"])
    except OSError:
        pass
    changed = (out["final_statement"] is not None
               and norm_ws(out["final_statement"])
               != norm_ws(problem["formal"]))
    out["statement_changed"] = changed
    if changed:
        out["diff"] = "\n".join(difflib.unified_diff(
            problem["formal"].splitlines(),
            out["final_statement"].splitlines(),
            fromfile="original", tofile="repaired", lineterm=""))

    if mv["proved"]:
        out["ok"] = True
        return out

    name = problem["theorem_name"]
    out["refute"] = verify_aux_file(
        work / "Refute.lean", f"{name}_refuted", args.lean_timeout,
        expected_statement=refute_stmt)
    if refute_stmt is not None and out["refute"]["ok"]:
        out["refute_tier"] = "kernel"
    elif not args.require_kernel_refute:
        out["refute_cas"] = verify_cas_refutation(work, args)
        if out["refute_cas"]["ok"]:
            out["refute_tier"] = "cas"
    out["refuted"] = out["refute_tier"] == "kernel"
    if changed:
        out["witness"] = verify_aux_file(
            work / "Witness.lean", f"{name}_witness", args.lean_timeout,
            repaired_source=src, repaired_name=name)
        witness_ok = out["witness"]["ok"]
        main_ok = (mv["compile_ok"] and mv["sorry_free"] and mv["axioms_ok"] and mv["imports_ok"])
        out["repaired_proved"] = bool(
            main_ok and out["refuted"] and witness_ok)
        out["review_required"] = bool(
            main_ok and out["refute_tier"] and (witness_ok or args.witness_optional)
            and not out["repaired_proved"])
    out["ok"] = out["repaired_proved"] or out.get("review_required", False)
    return out


def describe_full(v: dict) -> str:
    parts = ["main file: " + describe_verify(v["main"]),
             f"statement_changed={v['statement_changed']} "
             f"(a changed statement requires the FULL repair protocol)"]
    for key, label in (("refute", "Refute.lean"), ("witness", "Witness.lean")):
        a = v.get(key)
        if a is None:
            continue
        if not a["present"]:
            parts.append(f"{label}: missing")
            continue
        line = (f"{label}: ok={a['ok']} compile_ok={a['compile_ok']} "
                f"sorry_free={a['sorry_free']} "
                f"statement_ok={a['statement_ok']} axioms={a['axioms']}")
        if a.get("error"):
            line += f"\n  error: {str(a['error'])[-600:]}"
        parts.append(line)
    cas = v.get("refute_cas")
    if cas is not None:
        line = (f"RefuteCAS.py (driver re-execution): ok={cas['ok']} "
                f"present={cas['present']} ran={cas['ran']} "
                f"hyps_ok={cas['hyps_ok']} goal_false={cas['goal_false']} "
                f"n_hypotheses={cas['n_hypotheses']} "
                f"float_suspect={cas['float_suspect']}")
        if cas.get("error"):
            line += f"\n  error: {str(cas['error'])[-600:]}"
        parts.append(line)
    if v.get("refute_tier"):
        parts.append(f"falsity evidence tier: {v['refute_tier']}")
    if v["repaired_proved"]:
        parts.append("repair protocol: SATISFIED")
    return "\n".join(parts)


def parse_final_json(envelope: dict | None) -> dict | None:
    """Best-effort parse of the agent's one-line JSON self-report."""
    text = str((envelope or {}).get("result") or "")
    for line in reversed(text.strip().splitlines()):
        line = line.strip()
        start, end = line.find("{"), line.rfind("}")
        if start < 0 or end <= start or '"proved"' not in line:
            continue
        try:
            return json.loads(line[start:end + 1])
        except json.JSONDecodeError:
            continue
    return None


def status_of(v: dict, timed_out: bool, agent_err: str | None) -> str:
    mv = v["main"]
    if mv["proved"]:
        return "proved"
    if v["repaired_proved"]:
        return "proved_repaired"
    if v.get("review_required"):
        return "repair_needs_review"
    if (v["statement_changed"] and mv["compile_ok"] and mv["sorry_free"]
            and mv["axioms_ok"]):
        return "repaired_unjustified"
    if v["refuted"]:
        return "refuted_unrepaired"
    if timed_out and not mv["compile_ok"]:
        return "timeout"
    if agent_err and not mv["compile_ok"]:
        return "agent_error"
    if v["final_statement"] is None:
        return "statement_missing"
    if not mv["compile_ok"]:
        return "compile_fail"
    if not mv["sorry_free"]:
        return "still_sorry"
    if v["statement_changed"]:
        return "repaired_unjustified"
    return "axiom_violation"


def prove_one(problem: dict, args, dirs: dict) -> dict:
    pid = problem["id"]
    sid = safe_name(pid)
    work = dirs["work"] / sid
    work.mkdir(parents=True, exist_ok=True)
    lean_path = work / f"{sid}.lean"
    refute_path = work / "Refute.lean"
    resume_sid = problem.get("_resume_session")
    fresh = not (resume_sid and lean_path.exists())
    if fresh:
        lean_path.write_text(problem["lean"], encoding="utf-8")

    scaffold = build_refute_scaffold(problem)
    refute_stmt = scaffold[1] if scaffold else None
    if scaffold and (fresh or not refute_path.exists()):
        refute_path.write_text(scaffold[0], encoding="utf-8")

    agent_lean_path = (Path("/tmp/work") / lean_path.name
                       if args.claude_bwrap else lean_path)
    agent_workdir = Path("/tmp/work") if args.claude_bwrap else work
    agent_refute = agent_workdir / "Refute.lean"
    agent_witness = agent_workdir / "Witness.lean"
    agent_cas = agent_workdir / "RefuteCAS.py"
    fields = {
        "lean_file": agent_lean_path,
        "name": problem["theorem_name"],
        "root": ROOT,
        "workdir": agent_workdir,
        "refute_file": agent_refute,
        "witness_file": agent_witness,
        "cas_file": agent_cas,
    }
    if args.agent_prompt_file:
        prompt = args.agent_prompt_file.read_text(encoding="utf-8")
        for key, value in fields.items():
            prompt = prompt.replace("{" + key + "}", str(value))
    else:
        refute_note = (REFUTE_NOTE_SCAFFOLD if scaffold
                       else REFUTE_NOTE_FREEFORM).format(
            refute_file=agent_refute, name=problem["theorem_name"])
        prompt = REPAIR_PROMPT_TEMPLATE.format(
            strategy_section=(REPAIR_STRATEGY_SECTION +
                              (PLANNER_SECTION if args.planner else "")),
            refute_note=refute_note, **fields)
    if args.no_web:
        prompt += (
            "\nCLEAN-ROOM RULE (this run measures independent proving "
            "ability): you have NO internet access. Do not use web tools or "
            "any network command (curl, wget, git fetch/clone, pip install, "
            "...), and do not port or adapt any published solution you may "
            "know of. Additionally, prior work on benchmark problems is "
            "OFF-LIMITS: do not read or search for prior-run outputs, "
            "benchmark datasets, experiment notes, paper drafts, git "
            "history, or any agent memory/transcript directory (in "
            "sandboxed runs these are unmounted anyway — do not try to "
            "work around that). You may read the repository's library "
            "source (GeoTheorem/, GeoIR/, GeoCert/, Mathlib under .lake) "
            "as needed to compile. Produce the proof entirely from your "
            "own reasoning. Violations are detected by transcript audit "
            "and void the run.")

    t0 = time.time()
    deadline = t0 + args.timeout
    session_id = resume_sid
    prev_error = problem.get("_prev_error")
    envelope, timed_out, agent_err, v = None, False, None, None
    rounds, total_turns, total_cost = 0, 0, 0.0
    # Agent self-reports are useful diagnostics, but are not authoritative
    # termination conditions.  In particular, a model may call its current
    # context/turn "the remaining proof budget" even though the driver still
    # has many hours and resume turns available.
    gave_up = False
    give_up_requests = 0

    while True:
        remaining = deadline - time.time()
        if remaining < 60:
            break
        rounds += 1
        if session_id is None:
            text = prompt
        else:
            verdict = describe_full(v) if v is not None else (
                prev_error or "no verification result yet")
            text = RESUME_PROMPT.format(
                verdict=str(verdict)[-3000:], lean_file=agent_lean_path,
                name=problem["theorem_name"], root=ROOT,
                refute_file=agent_refute, witness_file=agent_witness,
                cas_file=agent_cas)
        envelope, timed_out, agent_err = run_agent(
            text, args.model, args.agent_exe, work, remaining,
            dirs["logs"] / f"{sid}.r{rounds}.log",
            backend=args.agent_backend, no_web=args.no_web,
            planner=args.planner,
            codex_reasoning_effort=args.codex_reasoning_effort,
            claude_settings=args.claude_settings_file,
            claude_bwrap=args.claude_bwrap,
            sandbox_state=dirs["sandbox_state"] / sid,
            resume=session_id)
        if envelope:
            session_id = envelope.get("session_id") or session_id
            total_turns += envelope.get("num_turns") or 0
            total_cost += envelope.get("total_cost_usd") or 0.0

        v = verify_full(problem, work, lean_path, refute_stmt, args)
        if v["ok"] or timed_out:
            break
        # Record give-up requests for audit, but never let the agent end a
        # problem early.  Only independent success, the wall-clock timeout,
        # backend/session failure, or the configured resume limit may stop
        # the loop.  The next RESUME_PROMPT explicitly requires a new
        # strategy instead of repeating the give-up assessment.
        report = parse_final_json(envelope)
        if report and report.get("give_up"):
            gave_up = True
            give_up_requests += 1
        if envelope is None or session_id is None:
            break
        if rounds > args.max_resumes:
            break
    if v is None:
        v = verify_full(problem, work, lean_path, refute_stmt, args)

    status = status_of(v, timed_out, agent_err)
    result = {
        "id": pid,
        "tag": problem.get("tag"),
        "theorem_name": problem["theorem_name"],
        "status": status,
        "proved": v["main"]["proved"],
        "repaired_proved": v["repaired_proved"],
        "refuted": v["refuted"],
        "gave_up": gave_up,
        "timed_out": timed_out,
        "agent_error": agent_err,
        "duration_s": round(time.time() - t0, 1),
        "model": args.model,
        "lean_file": str(lean_path),
        "verify": v["main"],
        "repair": {
            "statement_changed": v["statement_changed"],
            "scaffold": v["scaffold"],
            "final_statement": v["final_statement"],
            "diff": v["diff"],
            "refute_tier": v["refute_tier"],
            "refute": v["refute"],
            "refute_cas": v["refute_cas"],
            "witness": v["witness"],
        },
        "agent": {
            "session_id": session_id,
            "rounds": rounds,
            "give_up_requests": give_up_requests,
            "num_turns": total_turns,
            "total_cost_usd": round(total_cost, 6),
            "result_tail": str((envelope or {}).get("result", ""))[-500:],
        },
    }
    write_json(dirs["results"] / f"{sid}.json", result)
    return result


def summarize(bench_meta: dict, results: list[dict], out_dir: Path,
              args) -> dict:
    by_status: dict[str, int] = {}
    by_tag: dict[str, dict[str, int]] = {}
    for r in results:
        by_status[r["status"]] = by_status.get(r["status"], 0) + 1
        t = by_tag.setdefault(r.get("tag") or "?",
                              {"n": 0, "proved": 0, "proved_repaired": 0})
        t["n"] += 1
        t["proved"] += int(r.get("proved") or 0)
        t["proved_repaired"] += int(r.get("repaired_proved") or 0)
    proved = sum(int(r.get("proved") or 0) for r in results)
    repaired = sum(int(r.get("repaired_proved") or 0) for r in results)
    summary = {
        "metadata": {
            "bench": str(args.bench),
            "bench_source_run": bench_meta.get("source_run"),
            "prover": f"{args.agent_backend}-cli-agentic-repair",
            "model": args.model,
            "codex_reasoning_effort": args.codex_reasoning_effort,
            "timeout_s": args.timeout,
            "workers": args.workers,
            "witness_optional": args.witness_optional,
            "require_kernel_refute": args.require_kernel_refute,
            "cas_timeout_s": args.cas_timeout,
        },
        "problems": len(results),
        "proved": proved,
        "proved_repaired": repaired,
        "proved_total": proved + repaired,
        "by_status": by_status,
        "by_tag": by_tag,
        "proved_ids": sorted(r["id"] for r in results if r.get("proved")),
        "repaired_ids": sorted(
            r["id"] for r in results if r.get("repaired_proved")),
        "repaired_kernel_ids": sorted(
            r["id"] for r in results if r.get("status") == "proved_repaired"),
        "review_required_ids": sorted(
            r["id"] for r in results if r.get("status") == "repair_needs_review"),
        "refuted_unrepaired_ids": sorted(
            r["id"] for r in results
            if r.get("status") == "refuted_unrepaired"),
    }
    write_json(out_dir / "summary.json", summary)
    return summary


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--bench", type=Path, default=DEFAULT_BENCH)
    ap.add_argument("--out-dir", type=Path, help="explicit directory to resume a matching run")
    ap.add_argument("--dry-run", action="store_true", help="normalize and validate the selected inputs")
    ap.add_argument("--model", default="claude-opus-4-8")
    ap.add_argument("--agent-backend", choices=("claude", "codex"),
                    default="claude")
    ap.add_argument("--agent-exe", default=None,
                    help="agent CLI executable (default: backend name)")
    ap.add_argument(
        "--agent-prompt-file", type=Path, default=None,
        help="alternative prompt template; supports {lean_file}, {name}, "
             "{root}, {workdir}, {refute_file}, {witness_file} placeholders")
    ap.add_argument("--claude-exe", default="claude")
    ap.add_argument("--claude-settings-file", type=Path, default=None,
                    help="Claude Code settings JSON; supplying one disables "
                         "dangerously-skip-permissions")
    ap.add_argument("--claude-bwrap", action="store_true",
                    help="run the agent CLI (claude or codex) in an OS-level "
                         "Bubblewrap sandbox that whitelists only the lake "
                         "workspace, library sources, toolchain, and the "
                         "problem workdir")
    ap.add_argument("--timeout", type=int, default=3600,
                    help="wall seconds per problem for the agent")
    ap.add_argument("--lean-timeout", type=int, default=600,
                    help="seconds for each verification compile")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--ids", nargs="*", default=None,
                    help="only these problem ids")
    ap.add_argument("--tags", nargs="*", default=None,
                    help="only these tags (e.g. IMOBench PriminaryBench)")
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--retry-failed", action="store_true",
                    help="re-run problems whose stored result is neither "
                         "proved nor proved_repaired (resumes the stored "
                         "agent session when possible)")
    ap.add_argument("--max-resumes", type=int, default=5,
                    help="max session resumes per problem after the agent "
                         "exits without a verified proof/repair")
    ap.add_argument("--no-web", action="store_true",
                    help="clean-room mode for post-cutoff problems: disallow "
                         "WebSearch/WebFetch (claude) / pin sandbox network "
                         "off and disable web search (codex), and append the "
                         "CLEAN-ROOM RULE to the prompt")
    ap.add_argument(
        "--planner", action="store_true",
        help="enable Codex multi-agent support and require an independent "
             "planner agent before proof implementation")
    ap.add_argument(
        "--codex-reasoning-effort", choices=("low", "medium", "high", "xhigh"),
        default=None,
        help="Codex model reasoning effort (Codex backend only)")
    ap.add_argument(
        "--witness-optional", action="store_true",
        help="submit a repair with a missing witness for manual review")
    ap.add_argument(
        "--require-kernel-refute", action="store_true",
        help="strict mode: only a closed Refute.lean justifies a repair; "
             "disables the CAS-tier fallback (RefuteCAS.py re-execution)")
    ap.add_argument(
        "--cas-timeout", type=int, default=300,
        help="seconds for the driver's re-execution of RefuteCAS.py")
    args = ap.parse_args()
    if args.planner and args.agent_backend != "codex":
        ap.error("--planner currently requires --agent-backend codex")
    if args.codex_reasoning_effort and args.agent_backend != "codex":
        ap.error("--codex-reasoning-effort requires --agent-backend codex")
    if args.agent_exe is None:
        args.agent_exe = (args.claude_exe if args.agent_backend == "claude"
                          else "codex")

    bench = json.loads(args.bench.read_text(encoding="utf-8"))
    if isinstance(bench, list):
        bench = {"problems": bench}
    problems = [normalize_problem(p) for p in bench["problems"]]
    # Uniquify duplicate ids BEFORE any filtering (deterministic across
    # resumes: based on the fixed bench order) so work/results paths never
    # collide — see autoprove_claude.py for the incident this guards against.
    seen: dict[str, int] = {}
    dup_n = 0
    for idx, p in enumerate(problems):
        n = seen.get(p["id"], 0)
        seen[p["id"]] = n + 1
        if n:
            p["source_id"] = p["id"]
            p["id"] = f"{p['id']}#r{idx}"
            dup_n += 1
    if dup_n:
        print(f"[autoprove-repair] uniquified {dup_n} duplicate bench ids "
              "with #r<index> suffixes", flush=True)
    if args.ids:
        want = set(args.ids)
        problems = [p for p in problems if p["id"] in want]
    if args.tags:
        want = set(args.tags)
        problems = [p for p in problems if p.get("tag") in want]
    if args.limit:
        problems = problems[: args.limit]

    if args.dry_run:
        print(f"[prover-repair] {len(problems)} validated problem(s)")
        return 0
    with open_run(ROOT, "prover-repair", args.out_dir, args, problems) as out_dir:
        args.out_dir = out_dir
        return run_selected(args, bench, problems)


def run_selected(args, bench, problems):
    dirs = {k: args.out_dir / k for k in ("work", "results", "logs")}
    for directory in dirs.values():
        directory.mkdir(exist_ok=True)
    dirs["sandbox_state"] = private_state(args.out_dir)

    todo, done = [], []
    for p in problems:
        res_path = dirs["results"] / f"{safe_name(p['id'])}.json"
        if res_path.exists():
            prev = json.loads(res_path.read_text(encoding="utf-8"))
            retry_driver_error = prev.get("status") == "driver_error"
            settled = prev.get("proved") or prev.get("repaired_proved")
            if settled or (not args.retry_failed and not retry_driver_error):
                done.append(prev)
                continue
            prev_sid = (prev.get("agent") or {}).get("session_id")
            if prev_sid:
                p = dict(p)
                p["_resume_session"] = prev_sid
                p["_prev_error"] = (prev.get("verify") or {}).get("error")
        todo.append(p)
    print(f"[autoprove-repair] {len(problems)} selected, {len(done)} cached, "
          f"{len(todo)} to run | model={args.model} "
          f"timeout={args.timeout}s workers={args.workers}", flush=True)

    results = list(done)
    if todo:
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futs = {pool.submit(prove_one, p, args, dirs): p["id"]
                    for p in todo}
            for i, fut in enumerate(as_completed(futs), 1):
                pid = futs[fut]
                try:
                    r = fut.result()
                except Exception as e:  # noqa: BLE001 — record, keep going
                    r = {"id": pid, "tag": None, "status": "driver_error",
                         "proved": False, "repaired_proved": False,
                         "agent_error": str(e)}
                    write_json(dirs["results"] / f"{safe_name(pid)}.json", r)
                results.append(r)
                print(f"[{i}/{len(todo)}] {pid}: {r['status']} "
                      f"({r.get('duration_s', '?')}s)", flush=True)

    summary = summarize(bench.get("_meta", {}), results, args.out_dir, args)
    print(f"[autoprove-repair] proved {summary['proved']} as-stated + "
          f"{summary['proved_repaired']} repaired = "
          f"{summary['proved_total']}/{summary['problems']} | "
          f"{summary['by_status']}", flush=True)
    if summary["repaired_ids"]:
        print("[autoprove-repair] AUDIT REQUIRED — repaired statements "
              "(diffs in results/<id>.json):", flush=True)
        for rid in summary["repaired_ids"]:
            print(f"  - {rid}", flush=True)
    print(f"[autoprove-repair] summary -> {args.out_dir / 'summary.json'}",
          flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
