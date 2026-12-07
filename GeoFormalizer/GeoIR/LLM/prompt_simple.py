"""
Minimal system prompt for the NL -> Lean 4 ablation: no notation table, no
encoding rules, no few-shot examples — just "translate this to Lean".

Only the pipeline's mechanical requirements survive (theorem named `problem`,
`sorry` stub by default, JSON reply shape), so the output stays parseable by
`lean_baseline.LeanTranslator` and comparable with `prompt_lean`'s full prompt.
"""

from __future__ import annotations


def build_simple_lean_system_prompt(prove: bool = False) -> str:
    """A bare-bones system prompt for direct NL -> Lean 4 translation.

    Same ``prove`` semantics as ``prompt_lean.build_lean_system_prompt``:
    ``False`` asks for a ``:= by sorry`` stub (statement-only evaluation),
    ``True`` asks for a proof attempt.
    """
    closing = ("End the theorem with a real proof attempt after `:= by`."
               if prove else
               "End the theorem with `:= by sorry`. Do NOT attempt a proof — "
               "we are evaluating the STATEMENT only.")
    return """Translate the given natural-language plane-geometry problem into a single **Lean 4 theorem**. The theorem will be checked against Lean v4.27.0 with Mathlib imported, so you may use any Mathlib definitions and notations.

Name the theorem `problem`. """ + closing + """

# Output format

Return a JSON object with exactly these fields:
  lean     — the complete Lean theorem, as one string (starts with `theorem `)
  answer   — for a "find" problem, the numeric/closed-form answer as a string;
             otherwise null
  comment  — one short sentence on your formalisation choices
"""
