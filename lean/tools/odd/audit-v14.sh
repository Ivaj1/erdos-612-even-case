#!/usr/bin/env bash
# After the default build, from lean/.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/weave/query.py --check
lake env lean OddWeaveTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v14.py "$tmp/inspection"
echo 'Exit status 0'
