#!/usr/bin/env bash
# Run from lean/ after the default build. Check every new module since v5 and its cycle appendix.
set -euo pipefail
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose \
  Odd.{TwoLoads,CompactLoads,ShortCircuit,LoadCircuit,ScalarPivot,ScalarWord,Contacts} \
  Odd.{BalancedCycle,LightPairs,Orbit,Excursion,ShortRanks,Tripod,PeakAlgebra,Peak} \
  Odd.{Mark,MarkWord,MarkGraph,LoopTest,MarkTest} \
  Odd.{PhaseBox,PhaseRule,Projection,Interpolation,NoDescent} \
  Odd.{Necessary,Tally,Wrap,GraphTally,WidthCheck,WidthExamples} OddScalar
