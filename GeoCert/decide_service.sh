#!/usr/bin/env bash
# Launcher for the geo_decide model-finder service: resolve the project root
# from this script's own location, activate the venv (so numpy/scipy/sympy + the
# GeoCert package import), and run the service, forwarding the GeoIR source.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PYTHONPATH="$ROOT/GeoFormalizer${PYTHONPATH:+:$PYTHONPATH}"
PY="${PY:-$ROOT/.venv/bin/python}"
exec timeout 120 "$PY" -m GeoCert.decide_service "$@"
