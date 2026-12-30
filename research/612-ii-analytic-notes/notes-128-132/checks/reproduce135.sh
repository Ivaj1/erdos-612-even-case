#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in GladeAngle GladeGate GladeDoor GladeOrbit GladeArc GladeFaces
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit135.lean > "$tmp/axioms.txt"
python3 controls135.py > "$tmp/examples.txt"
diff -u audit135.txt "$tmp/axioms.txt"
diff -u examples135.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
