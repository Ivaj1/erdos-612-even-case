#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
case "${1:-all}" in
  205|all) lake env leanchecker --verbose Odd.WideWords Odd.WideCode Odd.WideGeometry Odd.WideSound Odd.WideRun2050 Odd.WideRun2051 Odd.WideRun2052 Odd.WideBlock205 ;;
  radial|finish) ;;
  *) echo 'Use 205, radial, finish or all' >&2;exit 2 ;;
esac
case "${1:-all}" in
  radial|all) lake env leanchecker --verbose Odd.RadialLedger Odd.RadialRegions Odd.Radial9 Odd.Radial8 ;;
esac
case "${1:-all}" in
  finish|all) lake env leanchecker --verbose Odd.RadialLocal Odd.WideFinish ;;
esac
