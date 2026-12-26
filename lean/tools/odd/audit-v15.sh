#!/usr/bin/env bash
# After build-v15.sh, from lean/.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/rim/query.py --check
lake env lean OddRimTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v15.py "$tmp/inspection"
echo 'Exit status 0'
