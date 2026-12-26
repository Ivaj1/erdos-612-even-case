#!/usr/bin/env bash
# Run from lean/. Only v27 declarations are replayed here.
set -euo pipefail
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose Odd.Chamber Odd.ChamberStep Odd.ChamberPolynomial \
  Odd.ChamberNine Odd.ChamberEight Odd.ChamberChord Odd.ChamberFinish
