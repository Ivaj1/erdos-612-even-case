#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/tile/inputs.py
python3 tools/odd/tile/groups.py 199 202
python3 tools/odd/tile/query.py --check
lake env lean OddTileTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v25.py "$tmp/inspection"
echo 'Exit status 0'
