"""GeoFormalizer — NL -> GeoIR -> Lean 4 autoformalization pipeline.

Stages (see ../DESIGN.md):
  IR/        the GeoIR surface language: keyword tables, parser, linter
  LLM/        natural language -> GeoIR via the Claude API (repair loop)
  Transpile/  GeoIR -> a Lean 4 theorem file (`fromExternal GeoIR` form)
  Eval/       run the generated Lean and classify pass/fail
"""

from .IR import lint, parse
from .Transpile import transpile

__all__ = ["lint", "parse", "transpile", "__version__"]
__version__ = "0.1.0"
