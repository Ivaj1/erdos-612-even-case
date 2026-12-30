#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in GladeAngle GladeGate GladeDoor GladeOrbit GladeArc GladeFaces GrebeSetup GrebeSmall GrebeWall GrebeRegion GrebeCost GrebeSums
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit136.lean > "$tmp/axioms.txt"
python3 controls136.py > "$tmp/examples.txt"
diff -u audit136.txt "$tmp/axioms.txt"
diff -u examples136.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
