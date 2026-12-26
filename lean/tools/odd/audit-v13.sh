#!/usr/bin/env bash
# After the default build, from lean/.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/prism/query.py --check
lake env lean OddPrismTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v13.py "$tmp/inspection"
echo 'Exit status 0'
