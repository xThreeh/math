"""Compare terms.txt with the theorem and the formula, with a method that places the loops, and with the definition.

Usage: python verify.py [N]   (terms 0 to N, default 20)

The second method subtracts 2 from the degrees of the vertices that carry a loop, tests the rest with the
procedure of Havel and Hakimi, and requires positive degrees and at least k - 1 edges that are not loops, so
that a connected simple graph with those degrees exists. It is enough to try the loops on the L largest
degrees, for each L: if d_u >= d_v and only v has a loop, u has two neighbours x, y, other than v, that are
not neighbours of v, so the loop can go to u and the edges ux, uy to v. The degrees do not change, the number
of edges is the same, and the degrees without loops stay positive.
The third method (n <= 6) tries every choice of distinct pairs of vertices, equal or not, until one is connected.
The formula is a(n) = b(n) - (p(0) + ... + p(n-2)) for n >= 3, where b(n) counts the partitions that are
realized by a graph with loops, connected or not.
"""
import sys
from multiprocessing import Pool
from pathlib import Path

from count import connected, parts, realizable


def havel_hakimi(d):
    d = sorted(d, reverse=True)
    while d and d[0]:
        k = d.pop(0)
        if k > len(d) or d[k - 1] == 0:
            return False
        d[:k] = [x - 1 for x in d[:k]]
        d.sort(reverse=True)
    return True


def place_loops(d):
    k, n = len(d), sum(d) // 2
    if k == 1:
        return d == [2]
    for loops in range(min(k, n - k + 1) + 1):  # n - loops >= k - 1
        if loops and d[loops - 1] < 3:
            return False
        if havel_hakimi([x - 2 for x in d[:loops]] + d[loops:]):
            return True
    return False


def by_definition(d):
    k = len(d)
    pairs = [(i, j) for i in range(k) for j in range(i, k)]

    def is_connected(edges):
        seen, todo = {0}, [0]
        while todo:
            v = todo.pop()
            for i, j in edges:
                for x, y in ((i, j), (j, i)):
                    if x == v and y not in seen:
                        seen.add(y)
                        todo.append(y)
        return len(seen) == k

    def run(p, left, edges):
        if p == len(pairs):
            return not any(left) and is_connected(edges)
        i, j = pairs[p]
        if any(left[:i]):
            return False
        new = list(left)
        new[i] -= 1
        new[j] -= 1
        return (min(new) >= 0 and run(p + 1, new, edges + [(i, j)])) or run(p + 1, left, edges)
    return run(0, list(d), [])


def count_with_largest(args):
    n, top = args
    one = two = three = b = 0
    for rest in parts(2 * n - top, top):
        d = [top] + rest
        r = realizable(d)
        b += r
        one += r and connected(d)
        two += place_loops(d)
        three += n <= 6 and by_definition(d)
    return one, two, three, b


if __name__ == "__main__":
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    terms = [int(line.split()[1]) for line in (Path(__file__).parent / "terms.txt").read_text().splitlines()]
    ok = terms[0] == 1
    p = [1] + [0] * last
    for x in range(1, last + 1):
        for m in range(x, last + 1):
            p[m] += p[m - x]
    with Pool() as pool:
        for n in range(1, last + 1):
            rows = pool.map(count_with_largest, [(n, top) for top in range(1, 2 * n + 1)], chunksize=1)
            one, two, three, b = (sum(r[i] for r in rows) for i in range(4))
            found = {one, two} | ({three} if n <= 6 else set()) | ({b - sum(p[:n - 1])} if n >= 3 else set())
            ok &= found == {terms[n]}
            print(n, terms[n], "ok" if found == {terms[n]} else f"mismatch {found}", flush=True)
    sys.exit(not ok)
