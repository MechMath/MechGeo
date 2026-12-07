"""NL -> GeoIR translation layer"""

from .client import (
    DEFAULT_MODEL,
    GeoIRTranslator,
    TranslationError,
    TranslationResult,
)
from .lean_baseline import LeanTranslationResult, LeanTranslator, lint_lean
from .prompt import build_system_prompt
from .prompt_lean import build_lean_system_prompt
from .prompt_simple import build_simple_lean_system_prompt

__all__ = [
    "DEFAULT_MODEL", "GeoIRTranslator", "TranslationError",
    "TranslationResult", "build_system_prompt",
    "LeanTranslator", "LeanTranslationResult", "lint_lean",
    "build_lean_system_prompt", "build_simple_lean_system_prompt",
]
