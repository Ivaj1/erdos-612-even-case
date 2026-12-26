#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/jump/inputs.py
python3 tools/odd/jump/obstruction.py
python3 tools/odd/jump/walk.py
python3 tools/odd/jump/balance.py
python3 tools/odd/jump/half.py
python3 tools/odd/gully/query.py --check
lake env lean OddJumpTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v24.py "$tmp/inspection"
echo 'Exit status 0'
