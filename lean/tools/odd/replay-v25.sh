#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
case "${1:-all}" in
  199|all) lake env leanchecker --verbose Odd.TileCode Odd.TileKey Odd.TileCover Odd.TileRates Odd.TileSound Odd.TileRun1990 Odd.TileRun1991 Odd.TileRun1992 Odd.TileBlock199 ;;
  202|finish|rays) ;;
  *) echo "Use 199, 202, finish, rays or all" >&2; exit 2 ;;
esac
case "${1:-all}" in
  202|all) lake env leanchecker --verbose Odd.TileRun2020 Odd.TileRun2021 Odd.TileRun2022 Odd.TileBlock202 ;;
esac
case "${1:-all}" in
  finish|all) lake env leanchecker --verbose Odd.TileSector Odd.TileProbes Odd.TileFinish ;;
esac
case "${1:-all}" in
  rays|all) lake env leanchecker --verbose Odd.TileTaper Odd.TileSamples Odd.TileRays ;;
esac
