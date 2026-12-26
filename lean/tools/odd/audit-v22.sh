#!/usr/bin/env bash
# Run from lean/ after the named build.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/slab/inputs.py
python3 tools/odd/slab/query.py --check
python3 tools/odd/slab/compare.py
python3 tools/odd/slab/encode.py
python3 tools/odd/slab/groups.py
lake env lean OddSlabTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v22.py "$tmp/inspection"
echo 'Exit status 0'
