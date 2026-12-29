#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle InletQuad InletBase InletCharge InletSum WaterQuad WaterIn WaterSum SprayBase SprayOne SprayTwo PilotPick PilotRaw PilotEntry PilotPay PilotSum HalfCore PilotWord SprayWord SprayPath PilotPath BreakWord BreakPath RimWord RimPath BridgeAssign BridgeWindow BridgeCycle MesaBounds MesaEdge MesaWide MesaInside MesaRed MesaTrim MesaFar MesaTent MesaRise MesaUp MesaPay MesaFinal MesaExamples
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit93.lean > "$tmp/axioms.txt"
python3 controls93.py > "$tmp/examples.txt"
diff -u audit93.txt "$tmp/axioms.txt"
diff -u examples93.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
