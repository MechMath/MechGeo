"""
GeoCert — compute usable non-degeneracy conditions for GeoIR programs.

Given a GeoIR program, `GeoCert` builds a `sympy` coordinate model
(`model.py`), reads off every denominator / radicand / construction divisor the
statement silently depends on, then runs a CAS pass (`extractor.py`) that drops
the trivially-satisfied ones, flags the inherently-degenerate ones, and
deduplicates the rest by their irreducible-factor set.  The survivors are the
*usable* non-degeneracy conditions; they can be spliced back into the program
as `assume` clauses and discharged in Lean with the `assume_ndg` tactic
(`GeoCert/Tactic.lean`).
"""

from __future__ import annotations

from .extractor import (
    ExtractResult,
    Ndg,
    extract,
    extract_from_source,
    rebuild_program,
)
from .model import Degeneracy, collect_degeneracies

__all__ = [
    "Ndg",
    "ExtractResult",
    "extract",
    "extract_from_source",
    "rebuild_program",
    "Degeneracy",
    "collect_degeneracies",
]
