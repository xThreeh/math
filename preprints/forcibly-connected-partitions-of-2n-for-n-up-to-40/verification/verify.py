"""Compare terms.txt with the splits, with the unions, and with the definition.

Usage: python verify.py [N] [M]   (splits for n = 0 to N, default 20; unions for n up to M, default 20)

The second method forms every union of a partition of 2i with a connected graph (a graphical partition with at
most i + 1 parts) and a graphical partition of 2(n - i). The graphical partitions that are not unions are counted.
It keeps all the partitions in memory: M = 40 takes hours and several gigabytes.
The third method (n <= 5) lists every simple graph with the given degrees.
"""
import sys
from multiprocessing import Pool
from pathlib import Path

from count import graphical, parts, splits


def by_definition(d):
    """Is every simple graph with degrees d connected, and is there one?"""
    k = len(d)
    pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    found = []

    def run(p, left, group):
        if p == len(pairs):
            if not any(left):
                found.append(len(set(group)) == 1)
            return
        i, j = pairs[p]
        if any(left[:i]):
            return
        if left[i] and left[j]:
            new = list(left)
            new[i] -= 1
            new[j] -= 1
            run(p + 1, new, [group[i] if g == group[j] else g for g in group])
        run(p + 1, left, group)
    run(0, list(d), list(range(k)))
    return bool(found) and all(found)


def count_with_largest(args):
    n, top = args
    g = one = three = 0
    for rest in parts(2 * n - top, top):
        d = (top,) + rest
        if graphical(d):
            g += 1
            one += not splits(d)
        three += n <= 5 and by_definition(d)
    return g, one, three


def by_unions(last):
    G = {m: {p for p in parts(2 * m, 2 * m) if graphical(p)} for m in range(1, last + 1)}
    C = {m: [p for p in G[m] if len(p) <= m + 1] for m in G}
    return [1] + [len(G[n]) - len({tuple(sorted(p + q, reverse=True))
                                   for i in range(1, n) for p in C[i] for q in G[n - i]}) for n in range(1, last + 1)]


if __name__ == "__main__":
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    union = by_unions(int(sys.argv[2]) if len(sys.argv) > 2 else min(last, 20))
    terms = [int(line.split()[1]) for line in (Path(__file__).parent / "terms.txt").read_text().splitlines()]
    ok = terms[0] == 1 and union == terms[:len(union)]
    print("unions, n = 0 to", len(union) - 1, "ok" if ok else f"mismatch {union}", flush=True)
    before = None
    with Pool() as pool:
        for n in range(1, last + 1):
            rows = pool.map(count_with_largest, [(n, top) for top in range(1, 2 * n + 1)], chunksize=1)
            g, one, three = (sum(r[i] for r in rows) for i in range(3))
            found = {one} | ({three} if n <= 5 else set())
            falls = n < 6 or one * before[1] < before[0] * g  # the ratio a(n)/g(n) decreases from n = 5
            ok &= found == {terms[n]} and falls
            before = one, g
            print(n, terms[n], g, "ok" if found == {terms[n]} and falls else f"mismatch {found} {falls}", flush=True)
    sys.exit(not ok)
