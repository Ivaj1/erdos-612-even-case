#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle InletQuad InletBase InletCharge InletSum HalfCore WaterQuad WaterIn WaterSum SprayBase SprayOne SprayTwo SprayWord SprayPath PilotPick PilotRaw PilotEntry PilotPay PilotSum PilotWord PilotPath BreakWord BreakPath RimWord RimPath BridgeAssign BridgeWindow BridgeCycle BridgeHalf BridgeOuter BridgeSector BridgeGate BridgePay BridgeSplit BridgeFloat BridgeBill BridgeLoan LoanWord LoanPath BridgeBound BridgeKernel BridgePort BridgeJoin MatchWord LinkRun LinkEnd LinkPrice LinkBank LinkSlope LinkArc LinkOpen ShortWord LongWord OtherWord BeamMajor BeamBound BeamCorner BeamStep BeamCalc BeamSolo BeamFour BeamSlack BeamShare BeamFrame BeamRing BeamWord BeamPath HillStep HillPay HillWalk HillPaid HillTwo HillAfter HillMargin HillCheap HillDivide HillBlock HillFinal HillNet HillCycle ReefUnit ReefSum ReefHole ReefBank ReefRoute ReefDebt ReefCycle ReefSharp BankLoss BankRise BankPrice BankContact BankRoad BankPaid BankSplit BankJoin BankSmall BankSharp BankJudge ShoreCeil ShoreRule ShoreBox ShoreTrail ShoreShort ShoreMeet ShoreTight ShoreOrder ShoreDown ShoreStart ShoreLow ShoreCap ShoreSuffix ShoreNormal ShoreSharp ShoalCount ShoalList ShoalBand ShoalUnique ShoalRows ShoalSort ShoalCover ShoalGlue ShoalFinal
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit75.lean > "$tmp/axioms.txt"
python3 controls75.py > "$tmp/examples.txt"
diff -u audit75.txt "$tmp/axioms.txt"
diff -u examples75.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
