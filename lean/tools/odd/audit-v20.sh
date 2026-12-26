#!/usr/bin/env bash
# Run from lean/ after the build.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/beam/query.py --check
python3 tools/odd/beam/compare.py
python3 tools/odd/beam/encode.py
python3 tools/odd/beam/compact.py --check
python3 tools/odd/beam/pack.py --inventory
lake env lean OddBeamTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v20.py "$tmp/inspection"
echo 'Exit status 0'
