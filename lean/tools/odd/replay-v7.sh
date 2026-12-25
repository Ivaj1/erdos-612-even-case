#!/usr/bin/env bash
# Replay every new library module since v6 after the default build.
set -euo pipefail
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose \
  Odd.{StarBudget,StarCharge,Transfer,PhaseCharge,Heavy,Packing,Tiles} \
  Odd.{Wave,WaveWord,NegativeRun,Seam,Barrier,Barriers,Restricted} OddDischarge
echo 'Exit status 0'
