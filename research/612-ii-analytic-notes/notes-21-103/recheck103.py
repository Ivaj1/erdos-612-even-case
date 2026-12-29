#!/usr/bin/env python3
"""Replay each local CIII module on its imports. Build in a fresh directory first."""
from pathlib import Path
import os
import subprocess

import tempfile

from verify import ROOT, inventory, plan, build, require


def main():
    book = inventory()
    with tempfile.TemporaryDirectory(prefix="c3-kernel-") as temp:
        work = Path(temp).resolve()
        jobs, envs, logs = plan(work, [103], book)
        build(work, jobs, logs, 1)
        target = work / "compiled"
        target.mkdir()
        names = sorted(envs[103])
        for name, key in envs[103].items():
            f = name + ".olean"
            (target / f).write_bytes((work / key / f).read_bytes())
        env = dict(os.environ, LEAN_PATH=str(target), LEAN_NUM_THREADS="1")
        evidence = []
        for i in range(0, len(names), 6):
            batch = names[i:i+6]
            p = subprocess.run(["leanchecker", "--verbose", *batch], cwd=target,
                               env=env, capture_output=True, text=True, check=True)
            lines = (p.stdout + p.stderr).splitlines()
            require(sorted(lines) == ["replaying " + n for n in batch], lines)
            evidence.extend(lines)
        evidence.append(f"OK {len(names)}")
        reference = (ROOT / "evidence/leanchecker103.txt").read_text(encoding="utf8")
        require(sorted(evidence) == sorted(reference.splitlines()), "unexpected kernel replay list")
        print(evidence[-1])


if __name__ == "__main__":
    main()
