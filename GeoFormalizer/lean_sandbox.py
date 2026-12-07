"""Offline verification of generated Lean files and CAS diagnostics on Linux."""

import hashlib
import re
import stat
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def project_mounts(root):
    # Mount only the library source, third-party packages, and runtime.
    paths = ("lakefile.toml", "lake-manifest.json", "lean-toolchain", ".lake",
             "GeoTheorem.lean", "GeoTheorem", "GeoFormalizer/GeoIR", "GeoCert", ".venv")
    mounts = []
    runtime = {Path(sys.prefix), Path(sys.base_prefix)}
    project = [root / name for name in paths]
    # A caller may select a separate venv or Conda environment via PY.
    for env in sorted(runtime):
        if env not in project and not env.is_relative_to("/usr"):
            project.extend(env / name for name in ("bin", "lib", "lib64", "pyvenv.cfg"))
    for path in project:
        if path.exists():
            mounts.extend(["--ro-bind", str(path), str(path)])
    return mounts


def check_command(root, inputs, command, timeout):
    bwrap = shutil.which("bwrap")
    if not bwrap:
        raise RuntimeError("Install bubblewrap to verify generated files")
    prefix = [bwrap, "--die-with-parent", "--new-session", "--unshare-all", "--clearenv"]
    for path in ("/usr", "/bin", "/sbin", "/lib", "/lib64", "/etc/ld.so.cache"):
        if Path(path).exists():
            prefix.extend(["--ro-bind", path, path])
    elan = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan").resolve()
    if elan.is_dir():
        prefix.extend(["--ro-bind", str(elan), str(elan), "--setenv", "ELAN_HOME", str(elan)])
    prefix.extend(["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
                   "--dir", "/tmp/home", "--setenv", "HOME", "/tmp/home",
                   "--setenv", "PY", sys.executable,
                   "--setenv", "PATH", f"{elan}/bin:{Path(sys.executable).parent}:/usr/local/bin:/usr/bin:/bin",
                   "--setenv", "LANG", "C.UTF-8", "--dir", str(root)])
    prefix.extend(project_mounts(root))
    prefix.extend(["--ro-bind", str(inputs), "/tmp/input", "--chdir", str(root), "--"])
    return subprocess.run(prefix + command, capture_output=True, text=True, timeout=timeout)


def check_source(root, src, timeout, *, cas=False):
    # The agent cannot replace the probe, or redirect its writes using a symlink.
    with tempfile.TemporaryDirectory(prefix="mechgeo-check-") as directory:
        name = "Check.py" if cas else "Check.lean"
        (Path(directory) / name).write_text(src, encoding="utf-8")
        cmd = [sys.executable] if cas else ["lake", "env", "lean"]
        return check_command(root, directory, [*cmd, f"/tmp/input/{name}"], timeout)


def strip_comments(src: str) -> str:
    """Remove nested Lean comments, preserving newlines and quoted literals."""
    token = re.compile(r"""--|/-|"(?:\\.|[^"\\])*"|«[^»]*»|'(?:\\.|[^'\\])'""")
    pieces = []
    i = 0
    while match := token.search(src, i):
        pieces.append(src[i:match.start()])
        i = match.end()
        if match[0] == "--":
            end = src.find("\n", i)
            i = len(src) if end < 0 else end
            pieces.append(" ")
        elif match[0] == "/-":
            depth = 1
            for delimiter in re.finditer(r"/-|-/", src[i:]):
                depth += 1 if delimiter[0] == "/-" else -1
                if depth == 0:
                    i += delimiter.end()
                    break
            else:
                raise ValueError("Unterminated Lean block comment")
            pieces.append(" " + "\n" * src.count("\n", match.start(), i))
        else:
            pieces.append(match[0])
    return "".join(pieces) + src[i:]


def read_agent_file(path: Path) -> str:
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, encoding="utf-8") as handle:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise OSError(f"Expected a regular file: {path.name}")
        return handle.read()


def private_state(out_dir: Path) -> Path:
    # Keep sessions across explicit resumes, outside all public artifacts.
    base = Path.home() / ".mechgeo" / "sessions"
    key = hashlib.sha256(os.fsencode(out_dir.resolve())).hexdigest()
    base.mkdir(mode=0o700, parents=True, exist_ok=True)
    target = base / key
    target.mkdir(mode=0o700, exist_ok=True)
    return target


def axioms_of(log, name):
    """Read the appended Lean probe for this exact declaration."""
    pattern = (rf"^'{re.escape(name)}' (?:does not depend on any axioms|"
               r"depends on axioms:\s*\[([^\]]*)\])")
    matches = list(re.finditer(pattern, log, re.MULTILINE))
    if not matches:
        return None
    return [a.strip() for a in (matches[-1][1] or "").split(",") if a.strip()]
