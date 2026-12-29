#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools DockBounds DockCurve DockCover DockGain DockMixed DockRed DockUp DockStep DockPrice DockSlope DockShape DockNormal DockEdge DockLedger DockCycle HalfCore DockFinal HexBounds HexCurve HexTent HexPrice HexShape HexEdge HexSlope HexFaces HexUp HexGain HexFines HexStep HexLedger HexCycle HexFinal PentaBounds PentaRed PentaBox PentaTent PentaUp PentaPrice PentaMargin PentaShape PentaEdge PentaLedger PentaCycle PentaFinal MiniBounds MiniRed MiniTent MiniUp MiniPrice MiniSlope MiniShape MiniNormal MiniEdge MiniLedger MiniCycle MiniFinal TriBounds TriShape TriPrice TriNormal TriEdge TriLedger TriCycle TriFinal StrictBlocks Halves Allocation Credit Tariff External LowFive QuadBounds QuadTent QuadDown QuadUp QuadPrice QuadShape QuadEdge QuadLedger QuadCycle QuadShort ThreeCosts ThreeRise ThreeCalm ThreeSquare ThreeValue ThreeShape ThreeEdge ThreeLedger ThreeCycle ThreeShort Twos ThreeComplete QuadComplete FirstFive RankTwo PiersCut PiersShrink PiersRed PiersGain PiersStep PiersShape PiersFree PiersSlope PiersMinor PiersPoints PiersNormal PiersEdge PiersLedger PiersCycle PiersFinal PiersAll
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit62.lean > "$tmp/axioms.txt"
python3 controls62.py > "$tmp/examples.txt"
diff -u audit62.txt "$tmp/axioms.txt"
diff -u examples62.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
