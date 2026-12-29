#!/bin/sh
# Run from the note's directory. No project dependencies.
set -eu
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in ThreeTools HarborBasic HarborHigh HarborModel HarborCharge HarborAccounting HarborLedger HarborCycle InletQuad InletBase InletCharge InletSum WaterQuad WaterIn WaterSum SprayBase SprayOne SprayTwo PilotPick PilotRaw PilotEntry PilotPay PilotSum HalfCore PilotWord SprayWord SprayPath PilotPath BreakWord BreakPath RimWord RimPath BridgeAssign BridgeWindow BridgeCycle BridgeHalf BridgeOuter BridgeSector BridgeGate BridgePay BridgeSplit BridgeFloat BridgeBill BridgeLoan LoanWord LoanPath BridgeBound BridgeKernel BridgePort BridgeJoin MatchWord LinkRun LinkEnd LinkPrice LinkBank LinkSlope LinkArc LinkOpen ShortWord LongWord OtherWord BeamMajor BeamBound BeamCorner BeamStep BeamCalc BeamSolo BeamFour PortShare BeamSlack BeamShare BeamFrame BeamRing BeamWord BeamPath HillStep HillPay HillWalk HillPaid HillTwo HillAfter HillMargin HillCheap HillDivide HillBlock HillFinal HillNet HillCycle ReefUnit ReefSum ReefHole ReefBank ReefRoute ReefDebt ReefCycle ReefSharp BankLoss BankRise BankPrice BankContact CoralGate CoralSpan CoralTurn CoralSplit CoralPlan CoralJoin BankRoad CoralRoad CoralFold CoralRun CoralWest CoralEast CoralRay CoralPrice CoralSlope LakePair CoralLines CoralFace CoralQuiet CoralRare CoralCharge CoralDebit CoralShort CoralValue CoralSharp CoralCross CoralWeave CoralCloth LakeRise LakeLoss LakeBill LakeWalk LakeStage LagoonRate LagoonGain LagoonLoss LagoonCredit LagoonPath LagoonSharp LagoonMin LagoonPlane LagoonGlide LagoonEdges LagoonLift1 LagoonLift2 LagoonLift3 LagoonLift4 LagoonLift5 LagoonLift6 LagoonLift7 LagoonSheets LagoonJoin LagoonExact LakeChain BankPaid BankSplit BankJoin BankSmall BankSharp BankJudge ShoreCeil ShoreRule LakeDual ShoreBox ShoreTrail ShoreShort ShoreMeet ShoreTight ShoreOrder ShoreDown ShoreStart ShoreLow ShoreCap ShoreSuffix ShoreNormal ShoreSharp ShoalCount LakeRank LakePlot ShoalList ShoalBand ShoalUnique ShoalRows ShoalSort ShoalCover ShoalGlue ShoalFinal JettyFit JettySide JettyRound JettyCut JettyPath JettyLift JettyMix JettyMin LakeEntry LakeGate LakeFinal LakeStrict LakeExample LakeOuter LakeArch LakeSide LakeFuse LakeThree LakeMargin LakeReport TideRate TideAverage TideLocal TideBank TideBalance TideCross BasinContact BasinLift BasinBreak BasinSum BasinFirst BasinEnvelope BasinGate BasinMotion BasinCover BasinDelay BasinTile BasinBill BasinCredit BasinReserve BasinMargin BasinRule BasinSector BasinInterval BasinTransit BasinHead TidePay TideComplete TideExample TideLimit TideChain TidePack TideSecond TideSecondPay SeaShift SeaFlow SeaProportion SeaStage SeaCross SeaBill SeaComplete SeaSection SeaStrip SeaExtend SeaOuter SeaToll SeaWindow SeaPlan SeaConstruct SeaExplicit SeaClosed SeaFront SeaBoundary SeaReduction SeaWitness SeaBreak SeaGain SeaLoss SeaDescent SeaResidual SeaFace SeaTen SeaFast SeaRoute SeaSwitch SeaFull LagoonAllowance
do
    lean -o "$tmp/$name.olean" "$name.lean"
done
lean Audit90.lean > "$tmp/axioms.txt"
python3 controls90.py > "$tmp/examples.txt"
diff -u audit90.txt "$tmp/axioms.txt"
diff -u examples90.txt "$tmp/examples.txt"
printf '%s\n' "All modules, axiom queries and exact controls agree."
