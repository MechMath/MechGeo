"""GeoIR -> Lean transpilation"""

from .transpile import (
    TranspileError,
    TranspileResult,
    choose_strategy,
    render_plain,
    transpile,
    transpile_triviality,
    transpile_vacuity,
)

__all__ = ["TranspileError", "TranspileResult", "choose_strategy",
           "render_plain", "transpile", "transpile_triviality",
           "transpile_vacuity"]
