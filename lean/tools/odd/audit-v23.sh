#!/usr/bin/env bash
# Run from lean/ after the named build.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/gully/inputs.py
python3 tools/odd/gully/query.py --check
python3 tools/odd/gully/compare.py
python3 tools/odd/gully/inventory.py
if command -v node > /dev/null; then node tools/odd/gully/check_ui.mjs; fi
python3 tools/odd/gully/groups.py
lake env lean OddGullyTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v23.py "$tmp/inspection"
echo 'Exit status 0'
