"""Replay the small v10 pair_scan baseline on Linux. Timings depend on load."""
import csv
import os
from pathlib import Path
import resource
import sys
import subprocess as sp
import tempfile
import time

HERE=Path(__file__).resolve().parent
OUT=HERE.parents[3]/'out'/'odd-v11'
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'pair_scan'
    # Start the measurement in a new process so the compiler does not
    # contribute to the cumulative child RSS reported for the first rank.
    if len(sys.argv)==1:
        sp.run([os.environ.get("CXX","g++"),"-std=c++17","-O3",HERE.parent/"pair_scan.cpp","-o",exe],check=True)
        sp.run([sys.executable,__file__,exe],check=True)
        sys.exit(0)
    exe=Path(sys.argv[1])
    with (OUT/'baseline.csv').open() as f:
        rows=csv.reader(f)
        print(','.join(next(rows)))
        for row in rows:
            start=time.perf_counter()
            line=sp.check_output([exe,*row[:3]],text=True).strip()
            elapsed=time.perf_counter()-start
            if line.split(',')!=row[:7]:
                raise ValueError(line)
            print(line,round(elapsed,3),resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                  sep=',',flush=True)
