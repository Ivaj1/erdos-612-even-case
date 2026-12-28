#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
for name in Endpoint Seams ContactRuns Obstruction Directional Mixed Bands Envelope Charges Ledger Cycle Adaptive Insert NoFixed
do
  printf '%s\n' "$name"
  lean -o "$name.olean" "$name.lean"
done
lean Audit3.lean
