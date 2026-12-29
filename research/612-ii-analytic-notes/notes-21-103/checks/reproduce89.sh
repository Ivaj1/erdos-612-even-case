#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle InletQuad InletBase InletCharge InletSum WaterQuad WaterIn WaterSum SprayBase SprayOne SprayTwo PilotPick PilotRaw PilotEntry PilotPay PilotSum HalfCore PilotWord SprayWord SprayPath PilotPath BreakWord BreakPath RimWord RimPath BridgeAssign BridgeWindow BridgeCycle BridgeHalf BridgeOuter BridgeSector BridgeGate BridgePay BridgeSplit BridgeFloat BridgeBill BridgeLoan LoanWord LoanPath BridgeBound BridgeKernel BridgePort BridgeJoin MatchWord LinkRun LinkEnd LinkPrice LinkBank LinkSlope LinkArc LinkOpen ShortWord LongWord OtherWord BeamMajor BeamBound BeamCorner BeamStep BeamCalc BeamSolo BeamFour PortShare BeamSlack BeamShare BeamFrame BeamRing BeamWord BeamPath HillStep HillPay HillWalk HillPaid HillTwo HillAfter HillMargin HillCheap HillDivide HillBlock HillFinal HillNet HillCycle ReefUnit ReefSum ReefHole ReefBank ReefRoute ReefDebt ReefCycle ReefSharp BankLoss BankRise BankPrice BankContact CoralGate CoralSpan CoralTurn CoralSplit CoralPlan CoralJoin BankRoad CoralRoad CoralFold CoralRun CoralWest CoralEast CoralRay CoralPrice CoralSlope LakePair CoralLines CoralFace CoralQuiet CoralRare CoralCharge CoralDebit CoralShort CoralValue CoralSharp CoralCross CoralWeave CoralCloth
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit89.lean > "$tmp/axioms.txt"
python3 controls89.py > "$tmp/examples.txt"
diff -u audit89.txt "$tmp/axioms.txt"
diff -u examples89.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
