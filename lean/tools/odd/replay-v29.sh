#!/usr/bin/env bash
# Run from lean/. Data module replay is separate because it repeats the reductions.
set -euo pipefail
export LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
basic=(Odd.KeelCode Odd.KeelLow Odd.KeelBoxCode)
boxes=(Odd.KeelBoxes Odd.KeelBoxSound Odd.KeelScale Odd.KeelTerminal)
case "${1:-}" in
  --isolated|--proof|--interfaces)
    LEAN_PATH=$(PYTHONPATH=tools/odd/keel python3 -c "import slim;print(slim.env()['LEAN_PATH'])")
    export LEAN_PATH
    if [[ "$1" == --isolated ]]; then leanchecker --verbose "${basic[@]}";fi
    if [[ "$1" != --proof ]]; then
      leanchecker --verbose "${boxes[@]}" Odd.KeelLowGraph Odd.KeelLowBridge Odd.KeelBridge
    fi
    if [[ "$1" != --interfaces ]]; then leanchecker --verbose Odd.KeelProof;fi ;;
  ''|--all)
    lake env leanchecker --verbose "${basic[@]}" "${boxes[@]}" Odd.KeelEnd Odd.KeelCycle Odd.KeelTransfer Odd.KeelBridge Odd.KeelLowBridge Odd.KeelRanks42 Odd.KeelRanks117 Odd.KeelRanks238 Odd.KeelProof Odd.KeelFinish
    if [[ "${1:-}" == --all ]]; then
      while IFS=, read -r i rest; do
        if [[ "$i" != first ]]; then lake env leanchecker --verbose "Odd.KeelBlock$i";fi
      done < tools/odd/keel/verified.csv
    fi ;;
  *) echo 'Use --all, --isolated, --proof, --interfaces or no switch.' >&2;exit 2 ;;
esac
