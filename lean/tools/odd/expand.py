"""Expand a period into a finite capped graph and run a vertex-level BFS.

Use small examples first. Work scales with the number of edges, which can be
very large. With --edges PATH, write each undirected edge once, as a pair of
zero-based vertex numbers. PATH must be new.
"""
import argparse
from collections import deque
from contextlib import nullcontext
import json
from pathlib import Path

from witness import witness


def expand(block, copies, edges=None):
    """Construct the graph of E612.ccapped or E612.capped, up to labeling."""
    r, t, d = block["r"], block["t"], block["d"]
    if block["type"] == "colored":
        cap = [d, d]
        rows = [cap, *(block["weights"] * copies), cap]
        offsets = [0] * len(rows)
    else:
        first = block["layers"][0][0]
        caps = [(2*(d-first), 2), *(block["layers"] * copies), (2*d, 2)]
        # Alternate the low and high ends of the palette. No two adjacent
        # layers share a color. Each class consists of one residue mod g.
        offsets = [0 if i % 2 == 0 else 2*r-g for i, (_, g) in enumerate(caps)]
        rows = [[(size+g-1-c)//g for c in range(g)] for size, g in caps]

    vertices, layers = [], []
    for i, (row, start) in enumerate(zip(rows, offsets, strict=True)):
        groups = {}
        for j, size in enumerate(row):
            if size:
                c = start+j
                assert 0 <= c < 2*r and size > 0
                groups[c] = range(len(vertices), len(vertices)+size)
                vertices.extend([(i, c)] * size)
        assert groups
        layers.append(groups)

    n = len(vertices)
    dist = [-1]*n
    dist[0] = 0
    queue = deque([0])
    min_degree = n
    edge_count = 0
    while queue:
        u = queue.popleft()
        i, color = vertices[u]
        degree = 0
        for j in range(max(0, i-1), min(i+2, len(layers))):
            for c, group in layers[j].items():
                if c == color:
                    continue
                for v in group:
                    degree += 1
                    if u < v:
                        edge_count += 1
                        if edges is not None:
                            edges.write(f"{u} {v}\n")
                    if dist[v] == -1:
                        dist[v] = dist[u]+1
                        queue.append(v)
        min_degree = min(degree, min_degree)
    assert min(dist) == 0 and min_degree == d
    assert max(dist) >= copies*block["period"]+1
    assert n <= copies*block["vertices_per_period"]+4*d
    return {"r": r, "t": t, "copies": copies, "vertices": n, "edges": edge_count,
            "connected": True, "proper_coloring_bound": 2*r, "minimum_degree": min_degree,
            "diameter_lower_bound_from_BFS": max(dist),
            "gain_per_period": block["gap_per_period"]}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", type=int)
    parser.add_argument("t", type=int)
    parser.add_argument("copies", type=int)
    parser.add_argument("--edges", type=Path)
    args = parser.parse_args()
    if args.r < 2 or args.t < 1 or args.copies < 1:
        parser.error("Supply r >= 2, t >= 1 and copies >= 1.")
    block = witness(args.r, args.t)
    if block["result"] != "false":
        parser.error(f"No period available for this pair ({block['result']}).")
    with (args.edges.open("x") if args.edges else nullcontext()) as out:
        print(json.dumps(expand(block, args.copies, out)))
