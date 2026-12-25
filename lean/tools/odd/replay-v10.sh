#!/usr/bin/env bash
# Run after the default build. Set JOBS to distribute large data replays.
set -euo pipefail
export LEAN_NUM_THREADS=1
for file in Odd/{DilateS20T5,DilateS39T5,EighteenT{6,7,8,9},ReturnT{5,6}Reach,ReturnT{5,6,7}Part*}.lean; do
    m=${file%.lean}
    echo "${m/\//.}"
done | xargs -n1 -P "${JOBS:-1}" lake env leanchecker --verbose
lake env leanchecker --verbose Odd.Dilate{,Load,Sound,Proof,Block,Drift,Loops}
lake env leanchecker --verbose Odd.Window{Pulse,Span,Barrier,Bridge,Fixed}
lake env leanchecker --verbose Odd.Return{Reach,Border,Step} Odd.ReturnT{5,6,7}{Data,Table,Plan}
lake env leanchecker --verbose Odd.OffsetAverage Odd.OffsetTriangle Odd.OffsetSlope Odd.DilationInventory OddDilation
echo 'Exit status 0'
