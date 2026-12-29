#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle InletQuad InletBase InletCharge InletSum HalfCore WaterQuad WaterIn WaterSum SprayBase SprayOne SprayTwo SprayWord SprayPath PilotPick PilotRaw PilotEntry PilotPay PilotSum PilotWord PilotPath BreakWord BreakPath RimWord RimPath BridgeAssign BridgeWindow BridgeCycle BridgeHalf BridgeOuter BridgeSector BridgeGate BridgePay BridgeSplit BridgeFloat BridgeBill BridgeLoan LoanWord LoanPath BridgeBound BridgeKernel BridgePort BridgeJoin MatchWord LinkRun LinkEnd LinkPrice LinkBank LinkSlope LinkArc LinkOpen ShortWord LongWord OtherWord
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit67.lean > "$tmp/axioms.txt"
python3 controls67.py > "$tmp/examples.txt"
diff -u audit67.txt "$tmp/axioms.txt"
diff -u examples67.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
