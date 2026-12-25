#!/usr/bin/env bash
# Run from lean/ after the build. The optional search is separate.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/scalar.py
lake env lean OddScalarTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v6.py "$tmp/inspection"
