#!/usr/bin/env bash
# After build-v18.sh, from lean/.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/strip/query.py --check
python3 tools/odd/strip/encode.py
python3 tools/odd/strip/blocks.py --ranges
python3 tools/odd/strip/verify.py
python3 tools/odd/strip/recheck.py
lake env lean OddStripTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v18.py "$tmp/inspection"
echo 'Exit status 0'
