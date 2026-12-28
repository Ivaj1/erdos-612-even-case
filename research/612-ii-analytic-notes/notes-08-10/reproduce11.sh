#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in Seams ContactRuns Endpoint Directional Mixed Bands Envelope Charges Ledger Cycle HalfCore StrictBlocks Halves Allocation Credit Tariff External ArcPrice Residues Gaps Memory Ridge Secant SmallJump Inner Margins Telescope Bridges Winding Lanes Mirror Physical LocalFlow Oriented ExactFlow Twos Tent Thirds TripleLift FourGeo FourShape FourSteps Fours Combination Elastic Arms Travel Cradle Packet Actual Strides Hinge Island Lobes Anchors Duration Reach Crossing Witness Panel Divider Channel Current Cores Links RoundGap Runs Aggregate Segmented Extremes Twins SmallPair OddMargin OddTile
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit11.lean > "$tmp/axioms.txt"
python3 controls11.py > "$tmp/examples.txt"
diff -u audit11.txt "$tmp/axioms.txt"
diff -u examples11.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
