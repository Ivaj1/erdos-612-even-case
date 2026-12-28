#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in Seams ContactRuns Endpoint Directional Mixed Bands Envelope Charges Ledger Cycle HalfCore StrictBlocks Halves Allocation Credit Tariff External ArcPrice Residues Gaps Memory Ridge Secant SmallJump Inner Margins Telescope Bridges Winding Lanes Mirror Physical LocalFlow Oriented ExactFlow Twos Tent Thirds TripleLift FourGeo FourShape FourSteps Fours Combination
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit9.lean > "$tmp/axioms.txt"
python3 controls9.py > "$tmp/examples.txt"
diff -u audit9.txt "$tmp/axioms.txt"
diff -u examples9.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
