#!/usr/bin/env bash
# Replay all theorem modules added since v3. Run after the build.
set -euo pipefail
export LEAN_NUM_THREADS=1
check_modules() {
    lake env leanchecker --verbose "$@"
}
check_modules Odd.Pulse{Core,Test,Tile,Tree,Fees,Global,Cross,Shift,Step,Average,Bound,Bridge}
for name in PulseT8 PulseT9 Ramp PathCode; do
    for file in Odd/"${name}"Part*.lean; do
        mod=${file%.lean}
        check_modules "${mod//\//.}"
    done
done
check_modules Odd.PulseT{8,9}{Vertices,Table} Odd.PulseEight Odd.PulseNine
check_modules Odd.Ramp Odd.Route Odd.RouteTail Odd.RampSound Odd.RampMasks Odd.RampTable
check_modules Odd.PathCode Odd.PathCodeMasks Odd.PathCodeTable Odd.PathRun Odd.PathSound Odd.Short
check_modules Odd.Strip
check_modules Odd.Bottleneck Odd.Bands OddReduced
