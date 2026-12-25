#!/usr/bin/env bash
# Optional experiment. No result is needed by the formal proof.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -f "$tmp/motif"; rmdir "$tmp"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra tools/odd/motif.cpp -o "$tmp/motif"
"$tmp/motif" 0 <tools/odd/ribbons.txt
"$tmp/motif" 4 <tools/odd/ribbons.txt | tail -n +2
