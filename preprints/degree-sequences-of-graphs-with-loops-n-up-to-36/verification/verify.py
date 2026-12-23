"""Compare terms.txt with the inequality, with a method that places the loops, and with the definition.

Usage: python verify.py [N]   (terms 0 to N, default 20)

The second method subtracts 2 from the degrees of the vertices that carry a loop and tests the rest with
the procedure of Havel and Hakimi. It is enough to try the loops on the L largest degrees, for each L:
if d_u >= d_v and only v has a loop, u has two neighbours x, y, other than v, that are not neighbours of v,
so the loop can go to u and the edges ux, uy to v. The degrees do not change.
The third method (n <= 7) tries every choice of distinct pairs of vertices, equal or not.
"""
import sys
from functools import lru_cache
from multiprocessing import Pool
from pathlib import Path

from count import parts, realizable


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
    for loops in range(len(d) + 1):
        if loops and d[loops - 1] < 2:
            return False
        if havel_hakimi([x - 2 for x in d[:loops]] + d[loops:]):
            return True
    return False


def by_definition(d):
    k = len(d)
    pairs = [(i, j) for i in range(k) for j in range(i, k)]

    @lru_cache(None)
    def run(p, left):
        if p == len(pairs):
            return not any(left)
        i, j = pairs[p]
        if any(left[:i]):
            return False
        new = list(left)
        new[i] -= 1
        new[j] -= 1
        return (min(new) >= 0 and run(p + 1, tuple(new))) or run(p + 1, left)
    return run(0, tuple(d))


def count_with_largest(args):
    n, top = args
    one = two = three = 0
    for rest in parts(2 * n - top, top):
        d = [top] + rest
        one += not realizable(d)
        two += not place_loops(d)
        three += n <= 7 and not by_definition(d)
    return one, two, three


if __name__ == "__main__":
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    terms = [int(line.split()[1]) for line in (Path(__file__).parent / "terms.txt").read_text().splitlines()]
    ok = terms[0] == 0
    with Pool() as pool:
        for n in range(1, last + 1):
            rows = pool.map(count_with_largest, [(n, top) for top in range(1, 2 * n + 1)], chunksize=1)
            found = {sum(r[i] for r in rows) for i in range(3 if n <= 7 else 2)}
            ok &= found == {terms[n]}
            print(n, terms[n], "ok" if found == {terms[n]} else f"mismatch {found}", flush=True)
    sys.exit(not ok)
