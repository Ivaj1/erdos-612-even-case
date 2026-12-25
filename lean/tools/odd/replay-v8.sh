#!/usr/bin/env bash
# Replay only the new library modules after the default build.
set -euo pipefail
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose Odd.SeventeenT{5,6,7,8,9}
lake env leanchecker --verbose \
  Odd.Hex{Shift,Grid,Domain,Local,Row,Combine,Average,Claim,Plans,Sector,Inventory,Limits,Mix,Scan} OddHex
echo 'Exit status 0'
