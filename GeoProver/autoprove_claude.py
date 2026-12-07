#!/usr/bin/env python3
"""Prove Lean benchmark statements with a CLI agent and an independent verifier.

The driver checks the submitted statement, imports, compilation, absence of
proof placeholders, and the named theorem's axiom dependencies. Per-problem
results can be resumed from a compatible output directory.

Usage from the repository root:
  BENCH=data/mg200_prover.json bash scripts/run_prover.sh
"""

from __future__ import annotations

import argparse
import json
from urllib.parse import quote
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "GeoFormalizer"))
from lean_sandbox import axioms_of, check_source, private_state, project_mounts, read_agent_file, strip_comments
from run_config import open_run, write_json

DEFAULT_BENCH = ROOT / "data/lean_proof_bench_v2_selected.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PROMPT_TEMPLATE = """\
You are proving a Euclidean plane-geometry theorem in Lean 4 (Mathlib plus \
this repo's GeoTheorem library over `EuclideanSpace ℝ (Fin 2)`).

Target file: {lean_file}
The theorem `{name}` currently ends in `sorry`. Replace the `sorry` with a \
complete kernel-checked proof.
{strategy_section}

Compile with:
  cd {root} && lake env lean {lean_file}
Success = exit code 0 AND no "declaration uses 'sorry'" warning.

HARD RULES (each is verified mechanically afterwards; violating any = failure):
- Do NOT change the theorem statement, its name, the imports. \
Only `set_option maxHeartbeats` lines or what follows `:= by` may change. \
It is allowed but not encouraged to change or set \
`set_option maxHeartbeats VALUE [in]` when you think it is necessary.
- No `sorry` / `admit`, no new `axiom` declarations, no `native_decide`. \
The final proof is checked with `#print axioms {name}`; only propext, \
Classical.choice, Quot.sound are allowed.
- You may add helper lemmas ABOVE the theorem in the same file (same axiom \
rules apply to anything the theorem depends on).
- Do not create or edit any file outside {workdir}.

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
grinding. You may also use CAS for the informal algebra: eliminate variables, \
factor goal-minus-hypothesis combinations, \
solve for undetermined ansatz coefficients, and sanity-check a candidate \
certificate on random rational points BEFORE typing it into Lean.
- Singular is installed (`Singular` on PATH). For a hard polynomial \
identity: state the scalar core as a standalone helper lemma over plain \
real variables, have Singular compute cofactors of the goal in the \
hypothesis ideal (`lift`), and transcribe them into a Lean \
`linear_combination` certificate — staging a huge certificate as several \
smaller helper lemmas. Lean re-checks the certificate, so the CAS is never \
trusted.
- sympy is installed (`python3 -c "import sympy"`). If Singular doesn't cover \
your need, you can use sympy for that, while sympy is slower.

Work iteratively: compile, read the errors, fix, recompile. Run compiles in \
the FOREGROUND and wait for them — NEVER end your turn while a compile or any \
background task is still running: this is a headless session, so ending your \
turn terminates it immediately and nothing will wake you up afterwards. If a \
compile fails with "invalid header" / "failed to read file ...olean" or dies \
with SIGBUS, that is TRANSIENT shared-cache contention, not your proof: wait \
60s and retry the same compile (a few times if needed) before changing \
anything. Try several genuinely different strategies before giving up. If in the end you \
cannot close the proof, restore `sorry` so the file still compiles — a broken \
file is worse than an honest sorry.

When done, print exactly one line of JSON:
{{"proved": true|false, "notes": "<one-sentence summary of the approach>"}}
"""

RESUME_PROMPT = """\
You are resuming the same proving task: your previous turn ended, but the \
theorem is NOT yet independently verified.

Latest independent verification of {lean_file}:
{verdict}

Continue until `{name}` compiles with exit code 0, no sorry, and passes the \
`#print axioms` check (only propext / Classical.choice / Quot.sound allowed).
Compile with:
  cd {root} && lake env lean {lean_file}

CRITICAL: run compiles in the FOREGROUND and wait for them inside this turn. \
NEVER end your turn while a compile or any background task is still running — \
this is a headless session; ending your turn terminates it immediately and \
nothing wakes you up afterwards. All HARD RULES from the original task still \
apply.

When done, print exactly one line of JSON:
{{"proved": true|false, "notes": "<one-sentence summary of the approach>"}}
"""

STRATEGY_SECTION = """
STRATEGY — derive your OWN informal solution first, then formalize it. \
No external natural-language statement or solution is provided, and you must \
not seek one: everything informal must come from your own reasoning.
1. Read the formal Lean statement and reconstruct, by yourself, what the \
problem says geometrically. Then work out a complete human-style \
mathematical proof (key lemmas, auxiliary points, angle chases, similar \
triangles, symmetries, algebraic identities). Write this plan down in a \
comment or scratch note. A brute-force `to_poly` + Grobner blast with no \
informal insight has already been tried and failed on problems of this \
difficulty — your own informal proof is what tells you WHICH intermediate \
facts to prove and in WHAT order.
2. Map each informal step onto a formal counterpart: a helper lemma proved \
Mathlib lemmas geometrically, or a small algebraic identity closed \
with `to_poly` + an explicit certificate (computed with Singular/sympy, \
not guessed), or a mix of both. Prefer several small helper lemmas mirroring \
the informal proof over one giant polynomial reduction.
3. Watch for gaps between your informal reading and the formal one: the \
formal statement may encode "strictly inside" as `convexHull` membership, \
use unsigned `EuclideanGeometry.angle`, or drop/weaken side conditions. \
Prove the formal statement as written, but let your informal proof guide \
the route.
"""

PLANNER_SECTION = """
PLANNER — before editing the theorem, delegate to a separate planner agent.
Give the planner the formal statement and ask it to reconstruct the geometry,
derive a proof decomposition, and propose an ordered list of Lean-friendly
intermediate lemmas. Critically check the returned plan, revise it when needed,
then use it as an advisory roadmap while you own all implementation, compilation,
and verification. Record the final adopted plan in a comment or scratch note.
"""


def safe_name(pid: str) -> str:
    if not pid or pid in {".", ".."}:
        raise ValueError(f"Invalid problem id: {pid!r}")
    return quote(pid, safe="")


def norm_ws(s: str) -> str:
    return " ".join(s.split())


def extract_statement(src: str, name: str) -> str | None:
    m = re.search(rf"(theorem\s+{re.escape(name)}\b.*?):=\s*by\b", src, re.S)
    return m.group(1).rstrip() if m else None


REQUIRED_IMPORTS = ("import Mathlib", "import GeoTheorem.ToPolyMacros")


def rewrite_header(src: str) -> str:
    """Replace the file's import block with the canonical one.

    Mathlib + GeoTheorem.ToPolyMacros provide the to_poly/to_basic/
    basic_to_poly toolkit the prompt directs the agent at, and transitively
    cover everything the bench statements reference (EuclideanSpace,
    Sphere, GeoIR defs such as IsConvexQuad).  The agent is forbidden from
    touching imports, so the driver must put them in place up front.
    """
    out, replaced = [], False
    for line in src.splitlines():
        if line.startswith("import "):
            if not replaced:
                out.extend(REQUIRED_IMPORTS)
                replaced = True
            continue
        out.append(line)
    if not replaced:
        out = [*REQUIRED_IMPORTS, "", *out]
    return "\n".join(out) + ("\n" if src.endswith("\n") else "")


def normalize_problem(problem: dict) -> dict:
    """Accept both generated-benchmark and full-source benchmark schemas."""
    if (problem.get("lean") and problem.get("theorem_name")
            and problem.get("formal")):
        normalized = dict(problem)
        normalized["lean"] = rewrite_header(strip_comments(problem["lean"]))
        normalized["formal"] = strip_comments(problem["formal"]).strip()
        return normalized

    # Generated run exports use `lean`, generated GeoFormalizer datasets use
    # `formal_lean`/`formal_lean4`, and older autoproof benchmarks use
    # `formal`. Accept all schemas directly, inferring theorem_name when it is
    # not supplied.
    source = problem.get("lean")
    if not isinstance(source, str) and isinstance(problem.get("lean_file"), str):
        source_path = Path(problem["lean_file"])
        if not source_path.is_absolute():
            source_path = ROOT / source_path
        source = source_path.read_text(encoding="utf-8")
    if not isinstance(source, str):
        source = problem.get("formal")
    if not isinstance(source, str):
        source = problem.get("formal_lean")
    if not isinstance(source, str):
        source = problem.get("formal_lean4")
    if not isinstance(source, str):
        raise ValueError(
            f"problem {problem.get('id', '<unknown>')} has none of 'lean', "
            "'lean_file', 'formal', 'formal_lean', or 'formal_lean4' as a "
            "usable source")
    source = strip_comments(source)
    name = problem.get("theorem_name")
    if not isinstance(name, str) or not name:
        match = re.search(r"\btheorem\s+([A-Za-z_][A-Za-z0-9_'.]*)\b", source)
        if match is None:
            raise ValueError(
                f"cannot find theorem name in problem "
                f"{problem.get('id', '<unknown>')}")
        name = match.group(1)
    statement = extract_statement(source, name)
    if statement is None:
        # Human-authored corpora commonly use `:= sorry` rather than
        # generated files' `:= by sorry`.  Canonicalize it so the prompt and
        # statement-integrity verifier can share the existing code path.
        bare = re.search(
            rf"(theorem\s+{re.escape(name)}\b.*?):=\s*sorry\b", source, re.S)
        if bare is not None:
            statement = bare.group(1).rstrip()
            source = source[:bare.start()] + statement + ":= by\n  sorry" + source[bare.end():]
        else:
            raise ValueError(
                f"cannot extract theorem statement in problem "
                f"{problem.get('id', '<unknown>')}")

    normalized = dict(problem)
    normalized["lean"] = rewrite_header(source)
    normalized["theorem_name"] = name
    normalized["formal"] = statement
    return normalized


def verify(problem: dict, lean_path: Path, lean_timeout: int) -> dict:
    """Independent check of the agent's final file. Never trusts the agent."""
    out: dict = {"compile_ok": False, "sorry_free": False,
                 "statement_ok": False, "axioms": None, "axioms_ok": False,
                 "proved": False, "error": None}
    try:
        src = read_agent_file(lean_path)
    except OSError as e:
        out["error"] = f"cannot read final file: {e}"
        return out

    code = strip_comments(src)
    import_lines = re.compile(r"^\s*import\s+(.+)$", re.MULTILINE)
    out["imports_ok"] = import_lines.findall(code) == import_lines.findall(problem["lean"])
    out["sorry_free"] = not re.search(r"\b(sorry|admit)\b", code)

    stmt = extract_statement(code, problem["theorem_name"])
    out["statement_ok"] = (stmt is not None
                           and norm_ws(stmt) == norm_ws(problem["formal"]))

    # single compile pass with the kernel axiom probe appended
    probe = src.rstrip() + f"\n\n#print axioms {problem['theorem_name']}\n"
    # A concurrent `lake exe cache get` / rebuild rewriting the shared .lake
    # makes reads race: "invalid header" (truncated olean) or SIGBUS/SIGSEGV
    # (mmap'd file truncated mid-read).  Those are environment noise, not a
    # verdict on the proof — retry a few times before accepting the failure.
    RACE_MARKS = ("invalid header", "unexpected end of input",
                  "failed to read file")
    for attempt in range(4):
        try:
            proc = check_source(ROOT, probe, lean_timeout)
        except subprocess.TimeoutExpired:
            out["error"] = f"verify compile timed out after {lean_timeout}s"
            return out
        log = (proc.stdout or "") + (proc.stderr or "")
        raced = (proc.returncode not in (0, 1)
                 or any(mark in log for mark in RACE_MARKS))
        if not raced or attempt == 3:
            break
        time.sleep(60)
    out["compile_ok"] = proc.returncode == 0
    if "declaration uses 'sorry'" in log:
        out["sorry_free"] = False
    out["axioms"] = axioms_of(log, problem["theorem_name"])
    out["axioms_ok"] = out["axioms"] is not None and set(out["axioms"]) <= ALLOWED_AXIOMS
    if not out["compile_ok"]:
        out["error"] = log[-2000:]
    out["proved"] = (out["compile_ok"] and out["sorry_free"]
                     and out["imports_ok"] and out["statement_ok"] and out["axioms_ok"])
    return out


def run_agent(prompt: str, model: str, exe: str, cwd: Path, timeout: float,
              log_path: Path, backend: str = "claude", no_web: bool = False,
              planner: bool = False,
              codex_reasoning_effort: str | None = None,
              claude_settings: Path | None = None,
              claude_bwrap: bool = False,
              sandbox_state: Path | None = None,
              resume: str | None = None) -> tuple[dict | None, bool, str | None]:
    """Returns (envelope, timed_out, error)."""
    # Bubblewrap resolves bind sources before applying subprocess `cwd`.
    # Keep these host-side paths absolute so runs launched with a relative
    # --out-dir do not fail before the agent starts.
    cwd = cwd.resolve()
    if sandbox_state is not None:
        sandbox_state = sandbox_state.resolve()
    if backend == "codex":
        if resume:
            # `codex exec resume` has no --sandbox flag and does not inherit
            # the original session's sandbox mode (defaults to read-only), so
            # the mode must be re-asserted via a -c config override.
            cmd = [exe, "exec", "resume", "--json", "--skip-git-repo-check",
                   "-c", 'sandbox_mode="workspace-write"',
                   "--model", model, resume, "-"]
            if planner:
                cmd[3:3] = ["--enable", "multi_agent"]
        else:
            cmd = [exe, "exec", "--json", "--sandbox", "workspace-write",
                   "--skip-git-repo-check", "--model", model, "-"]
            if planner:
                cmd[2:2] = ["--enable", "multi_agent"]
        if codex_reasoning_effort:
            i = cmd.index("--json") + 1
            cmd[i:i] = ["-c", f'model_reasoning_effort="{codex_reasoning_effort}"']
    else:
        # --strict-mcp-config: never inherit user-level MCP servers. An
        # inherited lean-lsp-mcp spawns `lake serve` + `lake exe cache get`
        # against the SHARED repo .lake, corrupting oleans for every
        # concurrent run (observed live 2026-07-21).
        cmd = [exe, "-p", "--output-format", "json", "--model", model,
               "--strict-mcp-config"]
        if claude_settings is not None:
            cmd += ["--settings", str(claude_settings),
                    "--permission-mode", "acceptEdits"]
        else:
            # Preserve the behavior of historical launchers. New clean-room
            # experiments should always provide an explicit sandbox settings
            # file instead of taking this compatibility path.
            cmd += ["--dangerously-skip-permissions"]
        if resume:
            cmd += ["--resume", resume]
        if no_web and backend == "claude":
            # Clean-room mode: no external lookups (post-cutoff problems stay
            # uncontaminated only if the agent cannot fetch published solutions).
            cmd += ["--disallowedTools", "WebSearch", "WebFetch"]
    if backend == "codex" and no_web:
        # Codex's own sandbox denies network by default in workspace-write,
        # but a user config.toml could re-enable it; pin it off explicitly,
        # and keep the web-search tool disabled.
        i = cmd.index("--json") + 1
        cmd[i:i] = ["-c", "sandbox_workspace_write.network_access=false",
                    "-c", "tools.web_search=false"]
    if claude_bwrap:
        if sandbox_state is None:
            raise ValueError("sandbox_state is required with claude_bwrap")
        bwrap = shutil.which("bwrap")
        if bwrap is None:
            raise RuntimeError("Bubblewrap (`bwrap`) is required for this run")
        sandbox_state.mkdir(mode=0o700, parents=True, exist_ok=True)

        # Hide the user's entire home, then WHITELIST what the agent needs:
        # the lake workspace + library sources (read-only), the toolchain and
        # caches, the current problem at /tmp/work, and this run's private
        # agent state. Everything else in the repo — data/, aaai_runs/,
        # experiments/, .git (history!), prior-run jsons, paper drafts —
        # simply does not exist inside the namespace.
        prefix = [
            bwrap, "--die-with-parent", "--new-session",
            "--ro-bind", "/", "/",
            "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
            "--tmpfs", str(Path.home()),
            "--dir", str(ROOT),
        ]
        prefix += ["--tmpfs", str(ROOT)] + project_mounts(ROOT)
        for path in (Path.home() / ".local/bin", Path.home() / ".local/share/claude",
                     Path.home() / ".elan", Path.home() / ".cache/mathlib"):
            if path.is_dir():
                prefix += ["--ro-bind", str(path), str(path)]
        prefix += ["--bind", str(cwd), "/tmp/work", "--chdir", "/tmp/work",
                   "--setenv", "ELAN_HOME", str(Path.home() / ".elan"),
                   "--setenv", "PY", sys.executable,
                   "--setenv", "PATH", str(Path(sys.executable).parent) + ":" + os.environ["PATH"]]
        if backend == "claude":
            prefix += ["--dir", "/tmp/sandbox-home",
                       "--setenv", "HOME", "/tmp/sandbox-home"]
            credential_mount = sandbox_state / ".credentials.json"
            credential_mount.touch(exist_ok=True)
            host_credentials = Path.home() / ".claude" / ".credentials.json"
            if not host_credentials.is_file():
                raise RuntimeError(
                    f"Claude credentials not found: {host_credentials}")
            prefix += [
                "--dir", "/tmp/sandbox-home/.claude",
                "--bind", str(sandbox_state), "/tmp/sandbox-home/.claude",
                "--ro-bind", str(host_credentials),
                "/tmp/sandbox-home/.claude/.credentials.json",
                "--setenv", "CLAUDE_CONFIG_DIR", "/tmp/sandbox-home/.claude",
            ]
            if claude_settings is not None:
                # The settings file lives under experiments/, which the
                # whitelist hides; stage a copy inside the private config
                # dir and point the CLI at the in-sandbox path.
                shutil.copyfile(claude_settings,
                                sandbox_state / "cleanroom-settings.json")
                cmd[cmd.index("--settings") + 1] = \
                    "/tmp/sandbox-home/.claude/cleanroom-settings.json"
        else:
            # Fresh per-problem CODEX_HOME: seed ONLY auth + provider config
            # from the host (~/.codex also holds memories/history/sessions,
            # which must stay invisible). auth.json is copied, not ro-bound,
            # so OAuth token refresh keeps working across a 1-day run.
            host_codex = Path(os.environ.get("CODEX_HOME") or Path.home() / ".codex")
            for fname in ("auth.json", "config.toml"):
                host_f, state_f = host_codex / fname, sandbox_state / fname
                if host_f.is_file() and not state_f.exists():
                    shutil.copyfile(host_f, state_f)
                    state_f.chmod(0o600)
            if not (sandbox_state / "auth.json").exists() \
                    and not os.environ.get("OPENAI_API_KEY"):
                raise RuntimeError(
                    f"Codex auth not found: {host_codex / 'auth.json'}")
            # Codex refuses to stage its sandbox helper binaries under /tmp,
            # so its home must live at a non-tmp path; the real $HOME is a
            # fresh tmpfs inside the namespace, safe to reuse.
            codex_home = str(Path.home() / ".codex")
            prefix += [
                "--setenv", "HOME", str(Path.home()),
                "--dir", codex_home,
                "--bind", str(sandbox_state), codex_home,
                "--setenv", "CODEX_HOME", codex_home,
            ]
        # The prompt directs the agent at Singular and python3+sympy, which
        # live under ~/miniconda3 — hidden by the home tmpfs unless re-bound.
        miniconda = Path.home() / "miniconda3"
        if miniconda.is_dir():
            prefix += ["--dir", str(miniconda),
                       "--ro-bind", str(miniconda), str(miniconda)]
        if binary := shutil.which(exe):
            # A standalone Codex installation may itself be inside the host
            # CODEX_HOME. Mount only its executable bundle at a private path.
            target = Path(binary).resolve()
            if not any(target.is_relative_to(d) for d in ("/usr", "/bin", "/opt")):
                prefix += ["--dir", "/tmp/agent-bin", "--ro-bind", str(target),
                           "/tmp/agent-bin/" + target.name]
                for helper in ("codex-exec-server", "codex-code-mode-host"):
                    sibling = target.with_name(helper)
                    if target.name == "codex" and sibling.is_file():
                        prefix += ["--ro-bind", str(sibling), "/tmp/agent-bin/" + helper]
                cmd[0] = "/tmp/agent-bin/" + target.name
        prefix.append("--")
        cmd = prefix + cmd
    timed_out, err, envelope = False, None, None
    try:
        proc = subprocess.Popen(
            cmd, cwd=str(cwd), stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, start_new_session=True)
        stdout, stderr = proc.communicate(input=prompt, timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        try:
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        stdout, stderr = proc.communicate()
    log_path.write_text(
        f"### cmd: {' '.join(cmd)}\n### timed_out: {timed_out}\n"
        f"### stdout:\n{stdout}\n### stderr:\n{stderr}\n", encoding="utf-8")
    if not timed_out and proc.returncode != 0:
        err = f"{backend} CLI exit {proc.returncode}: {(stderr or stdout)[:500]}"
    if stdout:
        if backend == "codex":
            events = []
            for line in stdout.splitlines():
                try:
                    events.append(json.loads(line))
                except json.JSONDecodeError:
                    continue
            session_id = next(
                (event.get("thread_id") for event in events
                 if event.get("type") == "thread.started"), None)
            messages = [
                event.get("item", {}).get("text", "")
                for event in events
                if event.get("type") == "item.completed"
                and event.get("item", {}).get("type") == "agent_message"
            ]
            if events:
                envelope = {
                    "session_id": session_id or resume,
                    "num_turns": 1,
                    "total_cost_usd": 0.0,
                    "result": messages[-1] if messages else "",
                }
        else:
            try:
                envelope = json.loads(stdout)
            except json.JSONDecodeError:
                pass
    return envelope, timed_out, err


def describe_verify(v: dict | None) -> str:
    if v is None:
        return "no verification result yet"
    s = (f"compile_ok={v['compile_ok']}, sorry_free={v['sorry_free']}, "
         f"statement_ok={v['statement_ok']}, axioms={v['axioms']}")
    if v.get("error"):
        s += "\ncompiler output (tail):\n" + str(v["error"])[-1800:]
    return s


def prove_one(problem: dict, args, dirs: dict) -> dict:
    pid = problem["id"]
    sid = safe_name(pid)
    work = dirs["work"] / sid
    work.mkdir(parents=True, exist_ok=True)
    lean_path = work / f"{sid}.lean"
    resume_sid = problem.get("_resume_session")
    if not (resume_sid and lean_path.exists()):
        # fresh start — but never clobber in-progress work when resuming a
        # previous run's session
        lean_path.write_text(problem["lean"], encoding="utf-8")

    # Clean-room: never inject the dataset's informal statement/solution.
    # The agent must reconstruct the problem and its informal proof from the
    # formal Lean statement alone.
    agent_lean_path = (Path("/tmp/work") / lean_path.name
                       if args.claude_bwrap else lean_path)
    agent_workdir = Path("/tmp/work") if args.claude_bwrap else work
    if args.agent_prompt_file:
        # Keep alternative-agent prompts in versioned text files so an
        # experiment can use the same driver/evaluator without inheriting the
        # GeoFormalizer-specific proving guidance above.
        prompt = args.agent_prompt_file.read_text(encoding="utf-8")
        for key, value in {
            "lean_file": agent_lean_path,
            "name": problem["theorem_name"],
            "root": ROOT,
            "workdir": agent_workdir,
        }.items():
            prompt = prompt.replace("{" + key + "}", str(value))
    else:
        prompt = PROMPT_TEMPLATE.format(
            lean_file=agent_lean_path, name=problem["theorem_name"], root=ROOT,
            workdir=agent_workdir,
            strategy_section=(STRATEGY_SECTION +
                              (PLANNER_SECTION if args.planner else "")))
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

    # Resume loop: the agent budget (--timeout) covers ALL rounds for this
    # problem.  If the CLI exits without a verified proof (typical failure:
    # the agent parks a compile in the background and ends its turn, which
    # kills a headless `claude -p` session), resume the same session with the
    # verification verdict until proved, budget exhausted, or --max-resumes.
    t0 = time.time()
    deadline = t0 + args.timeout
    session_id = resume_sid
    prev_error = problem.get("_prev_error")
    envelope, timed_out, agent_err, v = None, False, None, None
    rounds, total_turns, total_cost = 0, 0, 0.0

    while True:
        remaining = deadline - time.time()
        if remaining < 60:
            break
        rounds += 1
        if session_id is None:
            text = prompt
        else:
            verdict = describe_verify(v) if v is not None else (
                prev_error or "no verification result yet")
            text = RESUME_PROMPT.format(
                verdict=str(verdict)[-2000:], lean_file=agent_lean_path,
                name=problem["theorem_name"], root=ROOT)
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

        # verify regardless of how the agent exited — a timeout may still
        # have left a finished proof on disk
        v = verify(problem, lean_path, args.lean_timeout)
        if v["proved"] or timed_out:
            break
        if envelope is None or session_id is None:
            break  # CLI broke or no session to resume — don't loop blindly
        if rounds > args.max_resumes:
            break
    if v is None:
        v = verify(problem, lean_path, args.lean_timeout)

    if v["proved"]:
        status = "proved"
    elif timed_out and not v["compile_ok"]:
        status = "timeout"
    elif agent_err and not v["compile_ok"]:
        status = "agent_error"
    elif not v.get("imports_ok", True):
        status = "imports_changed"
    elif not v["statement_ok"]:
        status = "statement_changed"
    elif not v["compile_ok"]:
        status = "compile_fail"
    elif not v["sorry_free"]:
        status = "still_sorry"
    else:
        status = "axiom_violation"

    result = {
        "id": pid,
        "tag": problem.get("tag"),
        "theorem_name": problem["theorem_name"],
        "status": status,
        "proved": v["proved"],
        "timed_out": timed_out,
        "agent_error": agent_err,
        "duration_s": round(time.time() - t0, 1),
        "model": args.model,
        "lean_file": str(lean_path),
        "verify": v,
        "agent": {
            "session_id": session_id,
            "rounds": rounds,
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
        t = by_tag.setdefault(r.get("tag") or "?", {"n": 0, "proved": 0})
        t["n"] += 1
        t["proved"] += int(r["proved"])
    summary = {
        "metadata": {
            "bench": str(args.bench),
            "bench_source_run": bench_meta.get("source_run"),
            "prover": f"{args.agent_backend}-cli-agentic",
            "model": args.model,
            "codex_reasoning_effort": args.codex_reasoning_effort,
            "timeout_s": args.timeout,
            "workers": args.workers,
        },
        "problems": len(results),
        "proved": sum(r["proved"] for r in results),
        "by_status": by_status,
        "by_tag": by_tag,
        "proved_ids": sorted(r["id"] for r in results if r["proved"]),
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
             "{root}, and {workdir} placeholders")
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
                    help="seconds for the final verification compile")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--ids", nargs="*", default=None,
                    help="only these problem ids")
    ap.add_argument("--tags", nargs="*", default=None,
                    help="only these tags (e.g. IMOBench PriminaryBench)")
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--retry-failed", action="store_true",
                    help="re-run problems whose stored result is not proved "
                         "(resumes the stored claude session when possible)")
    ap.add_argument("--max-resumes", type=int, default=5,
                    help="max session resumes per problem after the agent "
                         "exits without a verified proof")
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
        # Bare-list corpora (e.g. data/huawei-euclidean-2d-filtered.json)
        # carry no _meta envelope.
        bench = {"problems": bench}
    problems = [normalize_problem(p) for p in bench["problems"]]
    # Uniquify duplicate ids BEFORE any filtering (deterministic across
    # resumes: based on the fixed bench order) so work/results paths never
    # collide — the our-bench file has 200 rows but only 169 unique ids, and
    # colliding rows previously overwrote each other's results silently.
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
        print(f"[autoprove] uniquified {dup_n} duplicate bench ids "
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
        print(f"[prover] {len(problems)} validated problem(s)")
        return 0
    with open_run(ROOT, "prover", args.out_dir, args, problems) as out_dir:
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
            # A driver_error means the task never reached the proving agent
            # (for example, an incompatible benchmark schema).  Do not cache
            # infrastructure failures after the driver itself has been fixed.
            retry_driver_error = prev.get("status") == "driver_error"
            if prev.get("proved") or (not args.retry_failed and not retry_driver_error):
                done.append(prev)
                continue
            prev_sid = (prev.get("agent") or {}).get("session_id")
            if prev_sid:
                p = dict(p)
                p["_resume_session"] = prev_sid
                p["_prev_error"] = (prev.get("verify") or {}).get("error")
        todo.append(p)
    print(f"[autoprove] {len(problems)} selected, {len(done)} cached, "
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
                         "proved": False, "agent_error": str(e)}
                    write_json(dirs["results"] / f"{safe_name(pid)}.json", r)
                results.append(r)
                print(f"[{i}/{len(todo)}] {pid}: {r['status']} "
                      f"({r.get('duration_s', '?')}s)", flush=True)

    summary = summarize(bench.get("_meta", {}), results, args.out_dir, args)
    print(f"[autoprove] proved {summary['proved']}/{summary['problems']} | "
          f"{summary['by_status']}", flush=True)
    print(f"[autoprove] summary -> {args.out_dir / 'summary.json'}",
          flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
