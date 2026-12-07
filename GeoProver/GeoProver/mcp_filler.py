"""B1 — the Claude-CLI + lean-lsp MCP agentic filler for the agentic prover.

Borrows numina-lean-agent's driving loop: hand a Lean file whose hard holes are
left as ``sorry`` to a ``claude`` agentic session that autonomously calls the
lean-lsp MCP tools (``lean_goal``, ``lean_diagnostic_messages``, …) to finish it,
looping ``claude -c … continue`` until it self-reports ``END_REASON:COMPLETE`` or
the round budget is spent, then Lean-checking the result.

This path is Claude-only and needs the ``claude`` CLI on PATH with a globally
configured ``lean-lsp`` MCP server (``claude mcp list`` should show it). The
backend-agnostic B2 path (:meth:`GeoProver.agent.GeoProver.prove_file_agentic`
with ``mcp=False``) never imports this module.
"""
from __future__ import annotations

import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

from GeoIR.Eval import project_root

from .agent import (ProofError, Plan, assemble_decomposed, splice_proof,
                    _failing_lemma_from_output, _grind_closer)

# numina's prompt_complete_file.txt, inlined so the filler is self-contained.
_COMPLETE_PROMPT = """\
Complete the target Lean theorem file, making it sorry-free and ensuring it \
compiles without errors. Do NOT change the theorem statement (its signature or \
the proposition being proved) — only fill in the proof where it currently says \
`sorry`.

Use the tool `lean_diagnostic_messages` to verify the file. Errors mean \
"severity 1" in the response.

IMPORTANT:
- Verify the file again after each update using `lean_diagnostic_messages`.
- You may add helper lemmas, but do not create new axioms and do not use `sorry`.
- Use `lean_goal` to inspect the goal at a `sorry` before filling it.

PROOF STRATEGY — try the CAS certificate tactic `geo_cert` FIRST, fall back to \
hand-written tactics only if it cannot close the goal:

STEP 1 (MANDATORY first attempt for every coordinate polynomial EQUALITY goal): \
`geo_cert`. It is exact and deterministic — it computes the exact \
`linear_combination` of the ℝ-equality hypotheses in context with a CAS, so you \
must NOT hand-guess `linear_combination`/`nlinarith` coefficients before trying it.
- For an equality that follows directly from the hypotheses, just write `by geo_cert`.
- Most geometry facts only hold AWAY FROM DEGENERACIES, so the bare goal is often \
NOT a direct combination. Do the creative setup yourself, then let `geo_cert` close \
the algebra:
  1. Set coordinates / parametrise points on lines with `GeoCert.get_param` \
(from a collinearity `(A.x-C.x)*(P.y-C.y) = (A.y-C.y)*(P.x-C.x)` and `A ≠ C` you \
get `∃ σ, P = A + σ(C-A)`); substitute to cut variables.
  2. Pick the non-degeneracy factor `NDG` the theorem needs (a side length \
`dist_sq A B`, or `σ - 1` from a `between`, …), prove `NDG ≠ 0` from the \
hypotheses — for `between X Y Z` use `GeoCert.is_between_ne_left`/`is_between_ne_right`.
  3. `have hkey : NDG * (lhs - rhs) = 0 := by geo_cert` — the scaled goal IS a \
direct combination, so `geo_cert` closes it.
  4. `have hg : lhs - rhs = 0 := (mul_eq_zero.mp hkey).resolve_left hNDG` then \
`linarith [hg]` (or `linear_combination hg`).
- If `geo_cert` reports "no certificate", the goal is not yet a combination — first \
try to add the right `NDG` factor (step 2/3) or parametrise more, THEN re-run \
`geo_cert`.

STEP 2 (FALLBACK — only after `geo_cert` genuinely cannot close the goal, e.g. \
inequalities, or an equality that stays "no certificate" even after NDG scaling): \
use the traditional tactics. The geometry goals are polynomial in point \
coordinates, so `nlinarith`, `linear_combination`, `ring`, and `field_simp` are \
the right fallback tools.
- Use `simp` then `simp?` to get a minimal simp set; `apply?` to find lemmas.
- Do NOT simply increase `maxHeartbeats`; write a real proof.

At the end of your response, include:
END_REASON:{reason}
where {reason} is COMPLETE only if the file is sorry-free AND compiles without \
errors, otherwise LIMIT.

IMPORTANT: Use `lean_diagnostic_messages` to verify, do not use `lake build`.
"""

_PAT_REASON = re.compile(r"END_REASON:\s*([A-Za-z_]+)")
_LIMIT_RESET = 2          # reset the session after this many consecutive LIMITs

# Imports that make the `geo_cert` tactic and its support lemmas (`get_param`,
# `is_between_ne_*`) available to the agentic session.
_CERT_IMPORTS = ("import GeoCert.GeoCertTactic\n"
                 "import GeoCert.Cert\n")


def _with_cert_imports(text: str) -> str:
    """Ensure the candidate file imports the CAS-certificate tactic, so the model
    can call `geo_cert`. Insert right after the last top-of-file `import` line."""
    if "GeoCert.GeoCertTactic" in text:
        return text
    lines = text.splitlines(keepends=True)
    last_import = -1
    for i, ln in enumerate(lines):
        if ln.lstrip().startswith("import "):
            last_import = i
    if last_import < 0:                      # no imports: prepend
        return _CERT_IMPORTS + text
    lines.insert(last_import + 1, _CERT_IMPORTS)
    return "".join(lines)


def _grind_residual(prover, head: str, plan: Plan, problem_id: str,
                    log) -> tuple[object | None, str, set[str]]:
    """Run the grind ladder over every subgoal and find the residual.

    Returns ``(result, candidate, sorried)``. If grind alone closes the whole
    theorem, *result* is the solved CheckResult and *sorried* is empty.
    Otherwise *result* is ``None`` and *candidate* has the grind-closable
    subgoals proved and the rest (in *sorried*) left as ``sorry`` for Claude.
    """
    closer = _grind_closer()
    proofs = {l.name: closer for l in plan.lemmas}
    if not plan.main.strip():
        plan.main = closer

    res = None
    for _ in range(len(plan.lemmas) + 1):
        candidate, ranges = assemble_decomposed(head, plan, proofs)
        res = prover._check_candidate(candidate, problem_id)
        if res.status == "solved":
            log(f"  [agentic/mcp] grind ladder closed the whole theorem")
            return res, candidate, set()
        failing = _failing_lemma_from_output(res.output, ranges)
        if failing is None or proofs.get(failing) == "sorry":
            break
        proofs[failing] = "sorry"
        log(f"  [agentic/mcp] grind cannot close `{failing}` — leaving a sorry")

    sorried = {n for n, p in proofs.items() if p == "sorry"}
    candidate, _ = assemble_decomposed(head, plan, proofs)
    return None, candidate, sorried


def _run_claude_once(args: list[str], cwd: Path, timeout: int):
    """One ``claude`` invocation; parse the final ``type:result`` NDJSON line.

    Returns ``(end_reason, returncode)``. *end_reason* is the upper-cased token
    after ``END_REASON:`` in the result text, or ``None``. A round that exceeds
    *timeout* returns ``("TIMEOUT", -1)`` — a value outside the loop's continue
    set, so the session stops gracefully and checks whatever Claude left in the
    file (it edits the .lean directly via MCP, so partial progress persists)
    rather than crashing the whole worker.
    """
    with tempfile.NamedTemporaryFile(
            "w+", suffix=".jsonl", delete=False, encoding="utf-8") as fh:
        raw = Path(fh.name)
    try:
        try:
            with open(raw, "w", encoding="utf-8") as out:
                proc = subprocess.run(args, stdout=out, stderr=subprocess.STDOUT,
                                      cwd=str(cwd), timeout=timeout)
            returncode = proc.returncode
        except subprocess.TimeoutExpired:
            return "TIMEOUT", -1
        last = ""
        for line in raw.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip():
                last = line
        reason = None
        if last:
            try:
                parsed = json.loads(last)
                if parsed.get("type") == "result":
                    m = _PAT_REASON.search(parsed.get("result", "") or "")
                    reason = m.group(1).upper() if m else None
            except json.JSONDecodeError:
                pass
        return reason, returncode
    finally:
        raw.unlink(missing_ok=True)


def fill_residual_mcp(prover, head: str, plan: Plan,
                      lemma_proofs: dict[str, str], problem_id: str, *,
                      log=lambda *_: None, history: list[dict],
                      max_rounds: int = 20, claude_timeout: int = 540):
    """Fill the residual holes with a Claude + lean-lsp MCP agentic session.

    Returns ``(CheckResult | None, candidate | None)``: the final Lean check and
    the file contents Claude produced (so the caller can save it on success).
    """
    import shutil
    if shutil.which("claude") is None:
        raise ProofError(
            "the agentic MCP filler needs the `claude` CLI on PATH "
            "(with a configured lean-lsp MCP server); use mcp=False instead")

    # 1. Grind everything it can; leave the hard holes as `sorry`.
    res, candidate, sorried = _grind_residual(prover, head, plan, problem_id, log)
    history.append({"kind": "mcp_grind_residual", "sorried": sorted(sorried)})
    if res is not None and res.status == "solved":
        return res, candidate            # grind alone closed it
    if not sorried:
        # No tractable decomposition (the planner returned an empty plan, or
        # grind left the single goal but nothing to peel off). Hand the WHOLE
        # theorem to the claude+MCP session as one `sorry`, exactly like
        # numina-lean-agent — it drives the whole file, no decomposition. This
        # is the case that matters for monolithic geometry proofs.
        candidate = splice_proof(head, "sorry")
        log("  [agentic/mcp] no tractable decomposition — handing the WHOLE "
            "goal to the claude+MCP session (numina-style, no split)")
    else:
        log(f"  [agentic/mcp] handing {len(sorried)} residual hole(s) to "
            f"claude: {sorted(sorried)}")

    # 2. Write the residual to a real file under the project root so its imports
    #    resolve and Claude can edit it in place.
    root = project_root()
    with tempfile.NamedTemporaryFile(
            "w", suffix=".lean", prefix=f"agentic_{problem_id}_",
            dir=root, delete=False, encoding="utf-8") as fh:
        fh.write(_with_cert_imports(candidate))
        target = Path(fh.name)

    try:
        prompt = f"The target file is: {target}\n\n" + _COMPLETE_PROMPT
        base = ["claude", "-p", "--verbose", "--output-format", "stream-json",
                "--permission-mode", "bypassPermissions"]
        cont = ["claude", "-c", "-p", "--verbose", "--output-format",
                "stream-json", "--permission-mode", "bypassPermissions",
                "continue"]

        reason, _ = _run_claude_once(base + [prompt], root, claude_timeout)
        rounds = 1
        consecutive_limits = 1 if reason == "LIMIT" else 0
        last_check = None

        while reason in ("LIMIT", None, "COMPLETE", "SELECTED_TARGET_COMPLETE"):
            if rounds >= max_rounds:
                log(f"  [agentic/mcp] hit max_rounds={max_rounds}")
                break
            if reason == "COMPLETE":
                last_check = prover._check_candidate(
                    target.read_text(encoding="utf-8"), problem_id)
                log(f"  [agentic/mcp r{rounds}] COMPLETE → lean check: "
                    f"{last_check.status}")
                history.append({"kind": "mcp_round", "round": rounds,
                                "reason": reason, "status": last_check.status})
                if last_check.status == "solved":
                    break
                # claude thinks it's done but Lean disagrees → resend prompt.
                rounds += 1
                reason, _ = _run_claude_once(base + [prompt], root, claude_timeout)
                consecutive_limits = 0
                continue

            rounds += 1
            time.sleep(1.0)
            if reason is None or consecutive_limits >= _LIMIT_RESET:
                reason, _ = _run_claude_once(base + [prompt], root, claude_timeout)
                consecutive_limits = 0
            else:
                reason, _ = _run_claude_once(cont, root, claude_timeout)
            history.append({"kind": "mcp_round", "round": rounds,
                            "reason": reason})
            consecutive_limits = consecutive_limits + 1 if reason == "LIMIT" else 0

        # Final authoritative check on whatever Claude left in the file.
        final = target.read_text(encoding="utf-8")
        check = last_check if (last_check and last_check.status == "solved") \
            else prover._check_candidate(final, problem_id)
        return check, final
    finally:
        target.unlink(missing_ok=True)
