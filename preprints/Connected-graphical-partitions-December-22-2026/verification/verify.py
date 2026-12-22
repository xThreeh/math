"""Compare terms.txt with two degree-sequence tests and with a direct enumeration of small graphs.

Usage: python verify.py [N]   (terms 0 to N, default 20)
"""
import sys
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path

from count import parts


def erdos_gallai(d):
    left = 0
    for k, x in enumerate(d, 1):
        left += x
        if left > k * (k - 1) + sum(min(y, k) for y in d[k:]):
            return False
    return True


def havel_hakimi(d):
    d = list(d)
    while d and d[0]:
        k = d.pop(0)
        if k > len(d) or d[k - 1] == 0:
            return False
        d[:k] = [x - 1 for x in d[:k]]
        d.sort(reverse=True)
    return True


def count_with_largest(args):
    n, top = args
    eg = hh = 0
    for rest in parts(2 * n - top, top):
        if len(rest) <= n:
            eg += erdos_gallai([top] + rest)
            hh += havel_hakimi([top] + rest)
    return eg, hh


def connected_degree_sequences(v):
    pairs, found = list(combinations(range(v), 2)), set()
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(v)]
        for i, (x, y) in enumerate(pairs):
            if mask >> i & 1:
                adj[x].add(y)
                adj[y].add(x)
        seen, stack = {0}, [0]
        while stack:
            new = adj[stack.pop()] - seen
            seen |= new
            stack += new
        if len(seen) == v:
            found.add(tuple(sorted(map(len, adj), reverse=True)))
    return found


if __name__ == "__main__":
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    terms = [int(line.split()[1]) for line in (Path(__file__).parent / "terms.txt").read_text().splitlines()]
    ok = True
    # a connected graph with n <= 5 edges has at most 6 vertices
    graphs = set().union(*(connected_degree_sequences(v) for v in range(2, 7)))
    with Pool() as pool:
        for n in range(1, last + 1):
            rows = pool.map(count_with_largest, [(n, top) for top in range(1, 2 * n)], chunksize=1)
            found = {sum(r[0] for r in rows), sum(r[1] for r in rows)}
            if n <= 5:
                found.add(sum(sum(d) == 2 * n for d in graphs))
            ok &= found == {terms[n]}
            print(n, terms[n], "ok" if found == {terms[n]} else f"mismatch {found}", flush=True)
    sys.exit(not ok)
