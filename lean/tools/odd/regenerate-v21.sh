#!/usr/bin/env bash
# Recompute the bytes of all 58 witnesses after build-v21.sh --prepare.
set -euo pipefail
for source in weave/prepare atlas/credit beam/compact anchor/prepare; do
    python3 "tools/odd/$source.py" --check
done
python3 tools/odd/prism/reproduce.py --links
python3 - <<'PY'
from pathlib import Path
import tempfile
from tools.odd.credit.reproduce import samples,read_rows
with tempfile.TemporaryDirectory() as folder:
    samples(Path(folder),read_rows())
PY
python3 tools/odd/anchor/inputs.py
