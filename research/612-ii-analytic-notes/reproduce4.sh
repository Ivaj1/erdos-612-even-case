#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
for name in Endpoint Seams ContactRuns Directional Mixed Bands Envelope Charges Ledger Cycle Adaptive Insert Plateau Corridor Transit Pressure Tall Drift Reach Finance
do
  printf '%s\n' "$name"
  lean -o "$name.olean" "$name.lean"
done
lean Audit4.lean
python3 transport.py
