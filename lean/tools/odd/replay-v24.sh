#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose Odd.JumpFrame Odd.JumpHull Odd.JumpWalk Odd.JumpDual Odd.JumpWitness Odd.JumpSlope Odd.JumpBalance Odd.JumpRanks Odd.JumpFinish
