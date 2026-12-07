"""Normalize Lean imports before a file is handed to GeoProver."""

from __future__ import annotations

import argparse
import re
from pathlib import Path


STANDARD_IMPORTS = "import Mathlib\nimport GeoTheorem.ToPolyMacros\n"
_IMPORT_LINE = re.compile(r"^[ \t]*import(?:[ \t]+.*)?(?:\r?\n|$)", re.MULTILINE)


def normalize_imports(source: str) -> str:
    """Replace every top-level Lean ``import`` line with the standard pair.

    The pair is inserted where the first import occurred.  Files without an
    import receive it at the beginning.  Running the function twice is
    idempotent.
    """
    matches = list(_IMPORT_LINE.finditer(source))
    if not matches:
        return STANDARD_IMPORTS + ("\n" if source and not source.startswith("\n") else "") + source

    first_start = matches[0].start()
    pieces: list[str] = []
    cursor = 0
    for match in matches:
        pieces.append(source[cursor:match.start()])
        cursor = match.end()
    pieces.append(source[cursor:])
    without_imports = "".join(pieces)
    return without_imports[:first_start] + STANDARD_IMPORTS + without_imports[first_start:]


def normalize_file(path: str | Path) -> bool:
    """Normalize *path* in place and return whether it changed."""
    lean_file = Path(path)
    source = lean_file.read_text(encoding="utf-8")
    normalized = normalize_imports(source)
    if normalized == source:
        return False
    lean_file.write_text(normalized, encoding="utf-8")
    return True


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Replace Lean imports with Mathlib and ToPolyMacros.")
    parser.add_argument("files", nargs="+", type=Path, help="Lean files to update in place")
    args = parser.parse_args(argv)

    for path in args.files:
        changed = normalize_file(path)
        print(f"[imports] {'normalized' if changed else 'unchanged'} {path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
