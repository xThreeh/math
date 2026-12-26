"""Forcibly connected graphical partitions of 2n (every realization is connected).

Usage: python tools/math_forcibly_connected.py NMAX [WORKERS]

A graphical partition d (k positive parts, largest d1) has a disconnected realization iff it
splits into two nonempty graphical sub-multisets. Take B = the parts of one component that
misses a vertex of degree d1. Then B is graphical, 2 <= |B| <= k - d1 - 1 and max(B) <= |B| - 1,
and d minus B is graphical. Conversely any such B gives a disconnected realization. So we search
only those B (small, low-degree); if k - d1 - 1 < 2 the partition is forcibly connected outright.

Independent checks: the plain split search in tools/math_graphical_family.py (n <= 21) and
Table 8 of K. Wang, arXiv:1803.00673 (2n = 10, 20, ..., 170).
Writes data/math/forcibly_connected.json.
"""
import json, sys
from multiprocessing import Pool
from pathlib import Path


def graphical(d):
    """d nonincreasing list of positive ints with even sum; Erdos-Gallai."""
    pre, k_len = 0, len(d)
    for k in range(1, k_len + 1):
        pre += d[k - 1]
        tail = 0
        for x in d[k:]:
            tail += x if x < k else k
        if pre > k * (k - 1) + tail:
            return False
        if d[k - 1] <= k:  # remaining terms are covered (standard shortcut)
            break
    return True


def graphical_full(d):
    pre = 0
    for k in range(1, len(d) + 1):
        pre += d[k - 1]
        if pre > k * (k - 1) + sum(min(x, k) for x in d[k:]):
            return False
    return True


def forcibly_connected(d):
    """d nonincreasing tuple, graphical."""
    k = len(d)
    if k == 0:
        return True
    d1 = d[0]
    smax = k - d1 - 1
    if smax < 2:
        return True
    vals = sorted(set(d))
    cnt = {v: d.count(v) for v in vals}
    # choose B as counts per value v with v <= |B|-1, |B| in [2, smax]
    res = [False]

    def rec(i, chosen, size, total):
        if res[0]:
            return
        if i == len(vals):
            if size >= 2 and total % 2 == 0 and max((v for v, c in chosen if c), default=0) <= size - 1:
                b = sorted((v for v, c in chosen for _ in range(c)), reverse=True)
                if graphical_full(b):
                    rest = []
                    for v in sorted(vals, reverse=True):
                        rest += [v] * (cnt[v] - dict(chosen).get(v, 0))
                    if graphical_full(rest):
                        res[0] = True
            return
        v = vals[i]
        if v > smax - 1:  # v must be <= |B|-1 <= smax-1
            rec(len(vals), chosen, size, total)
            return
        top = min(cnt[v] - (1 if v == d1 else 0), smax - size)
        for c in range(top + 1):
            rec(i + 1, chosen + [(v, c)], size + c, total + c * v)

    rec(0, [], 0, 0)
    return not res[0]


def parts(n, maxp):
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in parts(n - p, p):
            yield (p,) + rest


def count(n):
    g = f = 0
    for first in range(1, 2 * n + 1) if n else [0]:
        it = [()] if n == 0 else ((first,) + r for r in parts(2 * n - first, first))
        for d in it:
            if graphical_full(list(d)):
                g += 1
                if forcibly_connected(d):
                    f += 1
    return n, g, f


if __name__ == "__main__":
    nmax = int(sys.argv[1])
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    out = Path("data/math/forcibly_connected.json")
    done = json.loads(out.read_text()) if out.exists() else {}
    todo = [n for n in range(nmax + 1) if str(n) not in done]
    with Pool(workers) as pool:
        for n, g, f in pool.imap(count, todo):
            done[str(n)] = [g, f]
            out.write_text(json.dumps(done, indent=0))
            print(n, g, f, flush=True)
