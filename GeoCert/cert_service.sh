#!/usr/bin/env bash
# Launcher for the geo_cert CAS service: resolve the project root from this
# script's own location, activate the venv (so sympy + the GeoCert package
# import), and run the service, forwarding the JSON argument.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PYTHONPATH="$ROOT/GeoFormalizer${PYTHONPATH:+:$PYTHONPATH}"
PY="${PY:-$ROOT/.venv/bin/python}"
exec timeout 300 "$PY" -m GeoCert.cert_service "$@"
