"""
No-IR baseline: translate NL geometry problems straight to Lean 4.
"""

from __future__ import annotations

import os
import re
from dataclasses import dataclass, field

from .client import (
    TranslationError,
    _ANTHROPIC_MAX_TOKENS,
    _APIBackend,
    _CLIBackend,
    _CodexCLIBackend,
    _OpenAICompatBackend,
)
from .prompt_lean import build_lean_system_prompt
from .prompt_simple import build_simple_lean_system_prompt
from .providers import get_provider, provider_names

DEFAULT_MODEL = "claude-opus-4-7"

_LEAN_SCHEMA = {
    "type": "object",
    "properties": {
        "lean": {"type": "string"},
        "answer": {"type": ["string", "null"]},
        "comment": {"type": "string"},
    },
    "required": ["lean", "answer", "comment"],
    "additionalProperties": False,
}

_LEAN_FORMAT_HINT = (
    "\n\nRespond with ONLY a single JSON object with exactly the fields "
    '"lean", "answer", and "comment". No markdown code fences, no prose '
    "before or after it.")

_THEOREM_RE = re.compile(r"\btheorem\s+([A-Za-z_][A-Za-z0-9_']*)")


def lint_lean(lean: str) -> list[str]:
    """Cheap, Lean-free sanity checks on a candidate theorem.

    Deliberately shallow — it cannot judge type-correctness (that is the eval
    stage's job) and has no semantic knowledge. It only catches obviously
    malformed replies so the repair turn has something to react to.
    """
    errs: list[str] = []
    s = lean.strip()
    if "theorem" not in s:
        errs.append("output must contain a `theorem` declaration")
    if ":=" not in s:
        errs.append("theorem must have a `:=` with a proof term/tactic block")
    for open_c, close_c, name in (("(", ")", "parentheses"),
                                  ("{", "}", "braces"),
                                  ("[", "]", "brackets")):
        if s.count(open_c) != s.count(close_c):
            errs.append(f"unbalanced {name}")
    return errs


def normalize_lean(lean: str, theorem_name: str) -> str:
    """Rename the first `theorem <ident>` to ``theorem_name`` for a stable,
    collision-free file. Leaves the statement and proof untouched."""
    s = lean.strip()
    if _THEOREM_RE.search(s):
        return _THEOREM_RE.sub(f"theorem {theorem_name}", s, count=1)
    return s


@dataclass
class LeanTranslationResult:
    problem_id: str
    problem_nl: str
    lean: str
    answer: str | None
    comment: str
    ok: bool
    lint_errors: list[str] = field(default_factory=list)
    attempts: int = 1

    def to_envelope(self) -> dict:
        return {
            "id": self.problem_id,
            "problem_nl": self.problem_nl,
            "lean": self.lean,
            "answer": self.answer,
            "comment": self.comment,
            "lint_ok": self.ok,
            "lint_errors": self.lint_errors,
            "attempts": self.attempts,
        }


class LeanTranslator:
    """Translate natural-language geometry problems straight to Lean 4."""

    def __init__(self, *, model: str | None = DEFAULT_MODEL,
                 api_key: str | None = None, max_repairs: int = 3,
                 max_tokens: int | None = None, backend: str = "auto",
                 timeout: int = 180, prove: bool = False,
                 prompt_style: str = "full"):
        self.model = model or DEFAULT_MODEL
        self.max_repairs = max_repairs
        # None means "use the provider's full cap"; see GeoIRTranslator.
        self.max_tokens = max_tokens
        self.timeout = timeout
        self._api_key = api_key
        if prompt_style == "full":
            self._system_text = build_lean_system_prompt(prove=prove)
        elif prompt_style == "simple":
            self._system_text = build_simple_lean_system_prompt(prove=prove)
        else:
            raise TranslationError(
                f"unknown prompt_style {prompt_style!r}; expected full/simple")

        if backend == "auto":
            backend = "api" if (api_key or os.environ.get("ANTHROPIC_API_KEY")
                                ) else "cli"
        self._provider = get_provider(backend)
        if backend not in ("api", "cli", "codex") and self._provider is None:
            raise TranslationError(
                f"unknown backend {backend!r}; expected auto/api/cli/codex or "
                f"one of {provider_names()}")
        self.backend = backend
        if self._provider is not None and self.model.startswith("claude"):
            self.model = self._provider.default_model
        self._make_backend()                     # surface config errors eagerly

    def _make_backend(self):
        if self.backend == "api":
            return _APIBackend(self.model, self._api_key,
                               self.max_tokens or _ANTHROPIC_MAX_TOKENS,
                               self._system_text, schema=_LEAN_SCHEMA)
        if self.backend == "codex":
            model = None if self.model.startswith("claude") else self.model
            return _CodexCLIBackend(model, self._system_text,
                                    timeout=self.timeout,
                                    format_hint=_LEAN_FORMAT_HINT)
        if self._provider is not None:
            return _OpenAICompatBackend(self._provider, self.model,
                                        self._api_key,
                                        self.max_tokens
                                        or self._provider.max_tokens,
                                        self._system_text,
                                        format_hint=_LEAN_FORMAT_HINT)
        return _CLIBackend(self.model, self._system_text, timeout=self.timeout,
                           format_hint=_LEAN_FORMAT_HINT)

    def translate(self, problem_nl: str, problem_id: str = "") \
            -> LeanTranslationResult:
        backend = self._make_backend()           # fresh conversation per problem
        user = f"Problem:\n{problem_nl}\n\nTranslate it to a Lean 4 theorem."
        data: dict = {}
        for attempt in range(1, self.max_repairs + 2):
            data = backend.ask(user)
            lean = (data.get("lean") or "").strip()
            errors = lint_lean(lean)
            if not errors:
                return LeanTranslationResult(
                    problem_id, problem_nl, lean, data.get("answer"),
                    data.get("comment", ""), True, [], attempt)
            if attempt > self.max_repairs:
                return LeanTranslationResult(
                    problem_id, problem_nl, lean, data.get("answer"),
                    data.get("comment", ""), False, errors, attempt)
            user = ("Your Lean output had these problems:\n- "
                    + "\n- ".join(errors)
                    + "\n\nReturn corrected Lean as a JSON object with the same "
                    "fields.")
        return LeanTranslationResult(
            problem_id, problem_nl, (data.get("lean") or "").strip(),
            data.get("answer"), data.get("comment", ""), False,
            ["translation loop exhausted"], self.max_repairs + 1)

    def translate_problem(self, problem: dict) -> LeanTranslationResult:
        return self.translate(problem["problem_nl"], problem.get("id", ""))
