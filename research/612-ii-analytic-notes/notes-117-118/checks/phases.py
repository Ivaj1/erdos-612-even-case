"""Reconstruct CI packets from pinned Lean data via the excess recurrence."""
from ast import literal_eval
from pathlib import Path
import re
from runpy import run_path

base = Path(__file__).resolve()
tools = run_path(str(base.with_name("windows.py")))
source = base.parents[2] / "notes-21-103/src/S"


def parse(s):
    return literal_eval(s.replace("⟨", "(").replace("⟩", ")"))


def extend(r, a, rows):
    for row in rows:
        for u in row:
            a.append(30*r-10+u-a[-1]-a[-2])


def arc(r, entry):
    x, y, rows = entry
    v = [5, x+5]
    extend(r, v, rows)
    assert v[-2:] == [y+5, 5]
    return v


def packets(r):
    txt = (source / ("SlateTie.lean" if r == 12 else f"SlateAt{r}.lean")).read_text()
    rows = parse(re.search(r"def packet\d+ : List Arc := (\[.*?\])\s*\n\n", txt, re.S)[1])
    a = []
    for item, nxt in zip(rows, rows[1:]+rows[:1]):
        v = arc(r, item)
        m, rem = divmod(30*r-24-item[1]-nxt[0], 14)
        assert not rem and m >= 0
        extend(r, v, [(1,15,15)]*m)
        assert v[-1] == 5 and v[-2]+10+nxt[0] == 30*r-9
        a.extend(v[1:])
    return a


def phase(x, e):
    return (5*(x-173)+e)//14


for r in range(10, 17):
    a = packets(r)
    u = tools["cycle"](r, 10, a)
    n = len(a)
    E = sum(a)-10*r*n
    marks = [x <= 5 for x in a]
    assert min(a) == 5 and E == -(r != 12)
    A = a*2
    events = []
    steps = []
    for i, j in tools["gaps"](marks):
        if j-i < 4:
            assert j-i == 3
            if r == 12:
                assert (u*2)[i+1:j+1] == [15,15,1] and A[i+1]-A[j+1] == 14
            steps.append(i)
            continue
        assert A[j+2] > 5
        events.append((j-i, A[i+1], A[j+1], sum(A[i+1:j+1])-10*r*(j-i)))
    for e in (3, 10):
        bills = [b+phase(y,e)-phase(x,e) for _,x,y,b in events]
        assert sum(bills) == E
        if r == 12:
            assert bills == [0, 0]
    if r == 12:
        assert events == [(16,62,284,-79),(28,102,244,-51)] and n == 122
        assert len(steps) == 26 and sum(steps[0] <= i < steps[0]+39 for i in steps) == 13
        long = [(i,j) for i,j in tools["gaps"](marks) if j-i >= 4]
        assert long[1][0]-long[0][1] == long[0][0]+n-long[1][1] == 39
        # Every residue for the full price in this fixed design.
        for c in range(30912):
            assert sum(b+(11040*y+c)//30912-(11040*x+c)//30912
                       for _,x,y,b in events) <= E
    print("CI packet, r N E, long gaps (distance, x, y, cost)", r, n, E, events)

roads = []
for file in range(3):
    txt = (source / f"SlateTests{file}.lean").read_text()
    for start, end, cost, row in re.findall(
            r": way (\d+) (\d+) \((-?\d+)\) := by\s+apply fromTest \(s:=(⟨[^\n]+⟩)\)", txt):
        x, y, b = map(int, (start, end, cost))
        middle = arc(12, parse(row))[1:-1]
        pre = [z for v in range(x, middle[0], -14) for z in (v, 360-v, 5)]
        post = [z for v in range(middle[-1], 346-y, 14) for z in (5, 346-v, v+14)]
        v = pre+middle+post
        assert 160 <= x <= 173 and 160 <= y <= 173
        assert v[0] == x and v[-1] == 346-y and 1 <= min(v) <= max(v) <= 700
        assert sum(v)-120*len(v)-115 == b
        a = [5]+v+[5]
        u = [1]+[sum(z)-350 for z in zip(a, a[1:], a[2:])]+[1]
        assert min(u) > 0
        m = [tools["site"](12,a,u,i) for i in range(1,len(a)-1)]
        assert max(m[0],m[-1]) <= 19
        roads.append((x,y,b))
assert len(roads) == len(set(roads)) == 18
order = [(164,173), (173,168), (168,171), (171,160), (172,161), (161,164)]
links = {(x,y): b for x,y,b in roads[12:]}
assert [links[key] for key in order] == [-3,2,-1,4,4,-1]
print("Connection costs in the order of CI section 3", [links[key] for key in order])
for e in (3,10):
    slack = [b+phase(y,e)-phase(x,e) for x,y,b in roads]
    assert slack[:12] == [0]*12 and sorted(slack) == [0]*17+[1]
    print("Phase and unique slack-one road (x, y, raw cost)", e, roads[slack.index(1)])
print("All 30912 common residues on the 122-layer cycle passed.")
