#!/usr/bin/env bash
# Run from lean/ after the default build.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/seventeen.py --check
python3 tools/odd/hex_plan.py
lake env lean OddHexTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v8.py "$tmp/inspection"
