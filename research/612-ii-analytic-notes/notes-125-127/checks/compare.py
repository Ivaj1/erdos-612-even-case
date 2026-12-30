"""Cross-check every row, only after both algorithms compute their own sequences."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
raw = StringIO()
with redirect_stdout(raw):
    runpy.run_path(str(here/"polygons.py"), run_name="__main__")
rows = []
for line in raw.getvalue().splitlines():
    if line[0].isdecimal():
        index, b, area, count, new = map(int, line.split())
        if index == 1:
            rows.append([])
        assert index == 1 + len(rows[-1])
        rows[-1].append((b, new, area, count))
assert list(map(len, rows)) == [47, 67]
for script, generated in zip(["132", "134"], rows):
    with redirect_stdout(StringIO()):
        original = runpy.run_path(str(here/("controls"+script+".py")), run_name="__main__")
    assert generated == [tuple(rec) for rec in original["steps"]]
    print(script, "matched all", len(generated), "rows, including", sum(r[3] for r in generated), "active intervals")
