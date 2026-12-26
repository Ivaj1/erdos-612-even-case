#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/wide/inputs.py
python3 tools/odd/wide/groups.py
python3 tools/odd/wide/query.py --check
lake env lean OddWideTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v26.py "$tmp/inspection"
echo 'Exit status 0'
