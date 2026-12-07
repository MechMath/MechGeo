#!/usr/bin/env bash
# Final strict Prover configuration. Override BENCH, OUT, MODEL, WORKERS,
# TIMEOUT, LEAN_TIMEOUT, MAX_RESUMES, or CODEX_REASONING_EFFORT.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PY="${PY:-$ROOT/.venv/bin/python}"
export PYTHONPATH="$ROOT:$ROOT/GeoFormalizer:$ROOT/GeoProver${PYTHONPATH:+:$PYTHONPATH}"

BENCH="${BENCH:-$ROOT/data/lean_proof_bench_v2_selected.json}"
out_args=()
if [[ -n "${OUT:-}" ]]; then out_args=(--out-dir "$OUT"); fi
MODEL="${MODEL:-gpt-5.6-sol}"
WORKERS="${WORKERS:-16}"
TIMEOUT="${TIMEOUT:-7200}"
LEAN_TIMEOUT="${LEAN_TIMEOUT:-600}"
MAX_RESUMES="${MAX_RESUMES:-5}"
CODEX_REASONING_EFFORT="${CODEX_REASONING_EFFORT:-xhigh}"

exec "$PY" "$ROOT/GeoProver/autoprove_claude.py" \
  --agent-backend codex \
  --agent-exe codex \
  --model "$MODEL" \
  --codex-reasoning-effort "$CODEX_REASONING_EFFORT" \
  --claude-bwrap \
  --no-web \
  --bench "$BENCH" \
  "${out_args[@]}" \
  --timeout "$TIMEOUT" \
  --lean-timeout "$LEAN_TIMEOUT" \
  --workers "$WORKERS" \
  --max-resumes "$MAX_RESUMES" \
  "$@"
