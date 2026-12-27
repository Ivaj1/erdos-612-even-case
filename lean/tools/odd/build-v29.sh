#!/usr/bin/env bash
# Run inside lean/. Work serially on memory-limited machines.
set -euo pipefail
export LEAN_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
k=tools/odd/keel
case "${1:-}" in
  --new-only|--audit-new|--prepare|--resume|--fresh|'') ;;
  *) echo 'Use --new-only, --audit-new, --prepare, --resume, --fresh, or no switch.' >&2;exit 2 ;;
esac
if [[ "${1:-}" == --fresh ]]; then
  if [[ -e .lake/build/lib/lean/Odd || -e .lake/keel-slim ]]; then
    echo 'Use a clean checkout for --fresh. Existing libraries will be preserved.' >&2
    exit 2
  fi
  bash tools/odd/build-v28.sh --prepare
elif [[ "${1:-}" == --resume ]]; then
  bash tools/odd/build-v28.sh --resume
fi
if [[ -n "${1:-}" && "$1" != --audit-new ]]; then
  python3 "$k/low.py" --prepare $(seq 42 80)
  python3 "$k/blocks.py"
fi
python3 "$k/inputs.py" --new-only
python3 "$k/query.py" --check
python3 "$k/validate.py"
if [[ "${1:-}" == --prepare ]]; then exit 0;fi
if [[ "${1:-}" == --new-only ]]; then
  if [[ -e .lake/keel-slim ]]; then
    echo 'Use a separate clean checkout for the isolated check. Prior results will be preserved.' >&2
    exit 2
  fi
  python3 "$k/slim.py" Odd.KeelLow Odd.KeelTerminal
  python3 "$k/grouped.py"
  python3 "$k/lowgraph.py"
  python3 "$k/check.py" --blocks
fi
if [[ "${1:-}" == --new-only || "${1:-}" == --audit-new ]]; then
  python3 "$k/check.py"
  python3 "$k/validate.py" --audit .lake/keel-slim/Odd.KeelProof.log
  exit 0
fi
python3 "$k/inputs.py"
lake build Odd.KeelFinish
mkdir -p .lake/keel-audit
lake env lean OddKeelTests.lean | tee .lake/keel-audit/audit.txt
python3 "$k/validate.py" --global-audit .lake/keel-audit/audit.txt
