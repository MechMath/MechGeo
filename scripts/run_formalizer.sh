#!/usr/bin/env bash
# Final AAAI Formalizer configuration. Override DATASET, OUT, MODEL, JUDGE,
# WORKERS, CHECK_WORKERS, or TIMEOUT through the environment.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PY="${PY:-$ROOT/.venv/bin/python}"
export PYTHONPATH="$ROOT:$ROOT/GeoFormalizer${PYTHONPATH:+:$PYTHONPATH}"

DATASET="${DATASET:-sample}"
out_args=()
if [[ -n "${OUT:-}" ]]; then out_args=(--out-dir "$OUT"); fi
MODEL="${MODEL:-claude-opus-4-8}"
JUDGE="${JUDGE:-codex:gpt-5.6-sol}"
WORKERS="${WORKERS:-16}"
CHECK_WORKERS="${CHECK_WORKERS:-16}"
TIMEOUT="${TIMEOUT:-300}"

exec "$PY" -m GeoAuto \
  --dataset "$DATASET" \
  --arm geoir \
  --backend cli \
  --model "$MODEL" \
  --samples 1 \
  --repairs 2 \
  --faithful-judge "$JUDGE" \
  --faithful-threshold 0.6 \
  --faithful-repairs 2 \
  --faithful-best 1 \
  --metric typecheck \
  --workers "$WORKERS" \
  --check-workers "$CHECK_WORKERS" \
  --timeout "$TIMEOUT" \
  "${out_args[@]}" \
  "$@"
