#!/usr/bin/env bash
# Run from lean/ after the named build.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/anchor/inputs.py
python3 tools/odd/anchor/query.py --check
python3 tools/odd/anchor/compare.py
python3 tools/odd/anchor/encode.py
lake env lean OddAnchorTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v21.py "$tmp/inspection"
echo 'Exit status 0'
