#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle InletQuad InletBase InletCharge InletSum WaterQuad WaterIn WaterSum SprayBase SprayOne SprayTwo PilotPick PilotRaw PilotEntry PilotPay PilotSum HalfCore PilotWord SprayWord SprayPath PilotPath BreakWord BreakPath RimWord RimPath BridgeAssign BridgeWindow BridgeCycle BridgeHalf BridgeOuter BridgeSector BridgeGate BridgePay BridgeSplit BridgeFloat BridgeBill BridgeLoan LoanWord LoanPath BridgeBound BridgeKernel BridgePort BridgeJoin MatchWord LinkRun LinkEnd LinkPrice LinkBank LinkSlope LinkArc LinkOpen ShortWord LongWord OtherWord BeamMajor BeamBound BeamCorner BeamStep BeamCalc BeamSolo BeamFour PortShare BeamSlack BeamShare BeamFrame BeamRing BeamWord BeamPath HillStep HillPay HillWalk HillPaid HillTwo HillAfter HillMargin HillCheap HillDivide HillBlock HillFinal HillNet HillCycle ReefUnit ReefSum ReefHole ReefBank ReefRoute ReefDebt ReefCycle ReefSharp BankLoss BankRise BankPrice BankContact BankRoad LakePair LakeRise LakeLoss LakeBill LakeWalk LakeStage LakeChain BankPaid BankSplit BankJoin BankSmall BankSharp BankJudge ShoreCeil ShoreRule LakeDual ShoreBox ShoreTrail ShoreShort ShoreMeet ShoreTight ShoreOrder ShoreDown ShoreStart ShoreLow ShoreCap ShoreSuffix ShoreNormal ShoreSharp ShoalCount LakeRank LakePlot ShoalList ShoalBand ShoalUnique ShoalRows ShoalSort ShoalCover ShoalGlue ShoalFinal JettyFit JettySide JettyRound JettyCut JettyPath JettyLift JettyMix JettyMin LakeEntry LakeGate LakeFinal LakeStrict LakeExample LakeOuter LakeArch LakeSide LakeFuse LakeThree LakeMargin LakeReport TideRate TideAverage TideLocal TideBank TideBalance TideCross BasinContact BasinLift BasinBreak BasinSum BasinFirst BasinEnvelope BasinGate BasinMotion BasinCover BasinDelay BasinTile BasinBill BasinCredit BasinReserve BasinMargin BasinRule BasinSector BasinInterval BasinTransit BasinHead TidePay TideComplete TideExample TideLimit TideChain TidePack TideSecond TideSecondPay SeaShift SeaFlow SeaProportion SeaStage SeaCross SeaBill SeaComplete SeaSection SeaStrip SeaExtend SeaOuter SeaToll SeaWindow SeaPlan SeaConstruct SeaExplicit SeaClosed SeaFront SeaBoundary SeaReduction SeaWitness SeaBreak SeaGain SeaLoss SeaDescent SeaResidual SeaFace SeaTen SeaFast SeaRoute SeaSwitch SeaFull SeaWide SeaRule SeaMid SeaFirst SeaSweep SoundBasis SoundWords SoundPredict SoundCaps SoundPath SoundCone SoundSector SoundBound SoundEscape CoveDoor CoveSlow CoveRoot CoveStage CoveTen CoveLane CoveHigh CoveFactor CoveOuter CoveLate CovePeak CoveExample CoveEnd QuayBase QuayGain QuayCap QuayLoss QuayStage QuayFive QuayEight QuayHinge QuayUpper QuaySwitch QuayMiddle QuayJoin QuayFinal QuayGate QuayEnd PortPrice PortWall PortEnd PortField PortPhase PortStrip PortTilt PortBudget PortBarrier PortGlobal PortActual PortResult
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit85.lean > "$tmp/axioms.txt"
python3 controls85.py > "$tmp/examples.txt"
diff -u audit85.txt "$tmp/axioms.txt"
diff -u examples85.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
