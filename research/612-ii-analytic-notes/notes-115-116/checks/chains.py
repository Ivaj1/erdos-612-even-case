"""Finite models of CXVI. All unordered funds, demands in complete port pairs."""
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Enable assertions")
V = (0, 1)
EDGES = list(combinations_with_replacement(V, 2))
PORTS = [(0,), (1,), (0, 1)]
T = 3
MAX = 2*T-2


def divide(faces):
    """Enumerate all simultaneous splits in doubled units, including empty ports' zero."""
    choices = {(0, 0)}
    for left, right, b in faces:
        new = set()
        for x in range(2*b+1):
            # Model a self-reverse face for identical port sets.
            if left == right and x != b:
                continue
            h = [max(x if v in left else 0, 2*b-x if v in right else 0) for v in V]
            for a, c in choices:
                new.add((max(a, h[0]), max(c, h[1])))
        choices = new
    return [(2*a, a+c, 2*c) for a, c in sorted(choices)]


def edges(rows):
    return [(i, j, w) for (a, b), w in zip(EDGES, rows) if w is not None
            for i, j in ([(a, b)] if a == b else [(a, b), (b, a)])]


def shortest(pool, bills):
    """Allow all chain lengths. A reachable negative cycle can be repeated."""
    inf = 10**6  # distances after at most three funds have absolute value <= 20
    cost = [inf, inf]
    for _, j, z in pool:
        cost[j] = min(z, cost[j])
    if min(cost) < 0:
        return "one fund"
    for it in range(1, len(V)+1):
        nxt = cost.copy()
        for j, k, b in bills:
            for u, v, z in pool:
                if k == u and cost[j] != inf:
                    nxt[v] = min(nxt[v], cost[j]-b+z)
        if nxt == cost:
            return "balanced"
        if min(nxt) < 0:
            return "short chain"
        cost = nxt
    # Any improvement after |V| transitions requires a repeated vertex and
    # a strictly negative intervening cycle, since prefixes cost at least zero.
    return "repeat"


def close(pool, bills):
    loads = {(i, 0) for i in V}
    todo = list(loads)
    while todo:
        v, y = todo.pop()
        for k, j, z in pool:
            if k == v:
                for u, i, b in bills:
                    if j == u and 0 <= z-y < b:
                        assert 0 <= z <= 4*T-5
                        x = b-z+y
                        assert 1 <= x <= MAX
                        if (i, x) not in loads:
                            loads.add((i, x))
                            todo.append((i, x))
    top = [max(x for i, x in loads if i == v) for v in V]
    ok = all(top[i] <= z for i, _, z in pool if z <= 2*T-3)
    assert ok == all(top[i]+top[j] <= z for i, j, z in pool)
    return ok


def test():
    faces = [(x, y, b) for x, y in combinations_with_replacement(PORTS, 2)
             for b in range(1, MAX+1)]
    pools = [(edges(w), [2*z if z is not None else 100 for z in w])
             for w in product((None, -1, 0, 1, 2, 3, 4), repeat=len(EDGES))]
    counts = dict.fromkeys(["balanced", "one fund", "short chain", "repeat"], 0)
    for m in range(3):
        for chosen in combinations(faces, m):
            splits = divide(chosen)
            bills = {(i, j, b) for x, y, b in chosen for a, c in product(x, y)
                     for i, j in ((a, c), (c, a))}
            for pool, (x, y, z) in pools:
                kind = shortest(pool, bills)
                feasible = any(i <= x and j <= y and k <= z for i, j, k in splits)
                assert (kind == "balanced") == feasible == close(pool, bills)
                counts[kind] += 1
    assert sum(counts.values()) == 103243 and all(counts.values())
    print("Two vertices, t=3, at most two face pairs, 343 fund configurations.")
    print("Half-integer division, shortest chains, load closure and joint bounds agree.")
    print("Models", sum(counts.values()), counts)


if __name__ == "__main__":
    test()
