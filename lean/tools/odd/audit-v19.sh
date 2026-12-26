#!/usr/bin/env bash
# From lean/ after the build.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/atlas/query.py --check
python3 tools/odd/strip/encode.py
python3 tools/odd/atlas/generate.py
python3 tools/odd/atlas/edges.py
python3 tools/odd/atlas/short.py
python3 tools/odd/atlas/credit.py --check
python3 tools/odd/strip/blocks.py --ranges
lake env lean OddAtlasTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v19.py "$tmp/inspection"
echo 'Exit status 0'
