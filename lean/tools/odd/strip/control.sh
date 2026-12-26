#!/usr/bin/env bash
# Run in lean/. Exercise the text format and reject a corrupted price.
set -euo pipefail
ulimit -c 0
src=tools/odd/strip
temp=$(mktemp -d)
trap 'rm -f "$temp/grid" "$temp/scalar" "$temp/out" "$temp/err"; rmdir "$temp"' EXIT
for t in grid scalar;do
    "${CXX:-g++}" -std=c++17 -O3 "$src/$t.cpp" -o "$temp/$t"
done
"$temp/grid" 193 195 --emit | "$temp/grid" 193 195 --read
"$temp/grid" 193 195 --emit | "$temp/scalar" 193 195
if "$temp/grid" 193 195 --emit | sed '1s/^[^ ]*/123456789/' | "$temp/grid" 193 195 --read >"$temp/out" 2>"$temp/err"; then
    echo "Damaged certificate accepted" >&2
    exit 1
fi
grep -q 'Price bound' "$temp/err"
echo 'Corrupted price rejected.'
