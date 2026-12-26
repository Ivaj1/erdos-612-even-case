#!/usr/bin/env bash
# After build-v17.sh, from lean/.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/cross/query.py --check
python3 tools/odd/cross/verify.py
python3 tools/odd/cross/recheck.py
lake env lean OddCrossTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v17.py "$tmp/inspection"
echo 'Exit status 0'
