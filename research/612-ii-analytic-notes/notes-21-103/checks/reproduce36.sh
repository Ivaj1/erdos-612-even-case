#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ArcBlock ArcPrice2 ArcLevels ArcProfile ArcDual Seams ArcPair ArcRise ArcFloor Ridge Secant SmallJump Inner Margins ContactRuns Mixed Bands Envelope Endpoint Directional Charges Ledger Cycle HalfCore ArcPrice Residues Gaps Telescope FourGeo Elastic Arms Travel Cradle Packet Actual Strides Hinge Island Lobes Anchors Duration Reach Bridges Winding StrictBlocks Halves Allocation Credit Tariff External Memory Physical LocalFlow Oriented ExactFlow Lanes Mirror FourShape FourSteps Fours Tent Thirds Twos TripleLift Combination Crossing Panel Divider Channel Current Cores Links RoundGap Runs Aggregate Segmented Barrier Lips Port Stage Shield Spans Stops Tariffs Lap AuditTrail ArcShoulder SweepGate SweepWing SweepPath SweepFace SweepRamp SweepRim SweepBody MidStep MidSlack MidTransfer MidSharp MidPrices MidHeavy MidVertices MidPolar MidPath MidChain MidRun MidBlocks MidNo CoastData CoastAccess CoastReturn CoastFinish CoastBreak CoastSpan CoastHull CoastSharp CoastWords CoastTouch CoastTest CoastLoop
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit36.lean > "$tmp/axioms.txt"
python3 controls36.py > "$tmp/examples.txt"
diff -u audit36.txt "$tmp/axioms.txt"
diff -u examples36.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
