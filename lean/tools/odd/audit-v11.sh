#!/usr/bin/env bash
# From lean/ after the default build. --all also recomputes the entire run.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/band.py --check
python3 tools/odd/catalog/reproduce.py "${1:---check}"
python3 tools/odd/catalog/query.py --check
lake env lean OddCatalogTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v11.py "$tmp/inspection"
echo 'Exit status 0'
