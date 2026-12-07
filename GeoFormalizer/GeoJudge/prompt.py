"""Prompts and labels for semantic faithfulness scoring."""

LABEL_SCORE = {"yes": 1.0, "partial": 0.5, "no": 0.0}

FAITHFULNESS_SYSTEM = """You are a strict expert reviewer of geometry
autoformalization. You are given a natural-language competition geometry
problem and a Lean 4 theorem statement. Its proof is irrelevant.

Judge only whether the Lean statement faithfully and non-trivially captures
the natural-language problem. Standard Mathlib geometry encodings and
equivalent algebraic encodings are acceptable. Extra non-degeneracy and
auxiliary-definition hypotheses are acceptable when they make the intended
configuration precise, but not when they change the theorem, make it vacuous,
or assume the conclusion.

A statement is not faithful if it omits or weakens the actual goal, drops an
essential constraint, states a materially different claim, is tautological or
vacuous, or bakes the desired conclusion into its hypotheses.

Respond with only a JSON object:
{"faithful":"yes|partial|no","captures_goal":true,
 "trivial_or_vacuous":false,"issues":[],"confidence":0.0,
 "reason":"one or two sentences"}"""

FAITHFULNESS_USER = """Natural-language problem:
{nl}

Reference answer (if any): {answer}

Lean 4 formalization:
```lean
{lean}
```

Return the JSON verdict."""
