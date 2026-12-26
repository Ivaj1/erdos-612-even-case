#!/usr/bin/env bash
# After build-v16.sh, from lean/.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/rim/query.py --check
python3 tools/odd/port/witness.py
python3 tools/odd/port/ranks.py
lake env lean OddPortTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v16.py "$tmp/inspection"
echo 'Exit status 0'
