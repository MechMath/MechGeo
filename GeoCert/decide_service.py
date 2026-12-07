"""Service backing the `geo_decide` Lean tactic.

The tactic passes the GeoIR source of its statement as one argv argument; we
run the numerical model-finder (`GeoCert.model_finder.analyze`) and print a
single verdict token on the first line followed by a human-readable detail
block:

    FALSE | VACUOUS | SOUND | INCONCLUSIVE
    <summary lines...>

`FALSE`   -- a configuration satisfies all hypotheses but violates the goal
            (the formalization is unsound); the detail block carries the witness.
`VACUOUS` -- no non-degenerate model of the hypotheses (vacuously true).
`SOUND`   -- models exist and the goal held on all sampled ones (NOT a proof).
`INCONCLUSIVE` -- the source could not be analysed.

Always exits 0; the verdict is on stdout (mirrors `cert_service`'s contract of
shelling out from the Lean tactic).
"""
from __future__ import annotations

import sys

from .model_finder import analyze

_TOKEN = {"false": "FALSE", "vacuous": "VACUOUS",
          "sound": "SOUND", "inconclusive": "INCONCLUSIVE"}


def main() -> None:
    src = sys.argv[1] if len(sys.argv) > 1 else sys.stdin.read()
    try:
        res = analyze(src, n_restarts=80)
    except Exception as e:                       # noqa: BLE001
        print("INCONCLUSIVE")
        print(f"model_finder error: {type(e).__name__}: {e}")
        return
    print(_TOKEN.get(res.verdict, "INCONCLUSIVE"))
    print(res.summary())


if __name__ == "__main__":
    main()
