"""Second count of the partial triple systems on n labelled points, by another order and with other code.

The last point goes first: its triples meet the other n - 1 points in r disjoint pairs, and the number of ways to
complete the system depends only on r. After that the point with the most free pairs is removed, again and again, together
with the pairs of a matching among its neighbours. Graphs are stored as their adjacency bits, with the points sorted by
an invariant, so equal keys always mean isomorphic graphs. The totals are Python integers.

For n <= 7 the systems are also listed one by one from the definition. The columns are n, all the systems, and those that
cover every point; for the last n the terms of the first step are printed too.

Needs numpy and numba:  python recount.py 13
"""
import sys
from itertools import combinations
from math import comb, factorial

import numpy as np
from numba import njit

ROOM = np.zeros(200000, np.int64)


@njit
def key_of(a, n):
    inv = np.zeros(n, np.int64)
    for i in range(n):
        inv[i] = np.sum(a[i, :n])
    for _ in range(3):
        new = np.zeros(n, np.int64)
        for i in range(n):
            s = 0
            for j in range(n):
                if a[i, j]:
                    x = inv[j] * 2654435761 + 12345
                    x ^= x >> 15
                    s += x * x
            new[i] = (inv[i] * 1000003 ^ s) * 31 + 7
        inv = new
    p = np.argsort(inv)
    k = 0
    for i in range(1, n):
        for j in range(i):
            k = k << 1 | a[p[i], p[j]]
    return k


@njit
def without_a_point(key, n, out):
    """Keys of the graphs left by the point of largest degree and each matching among its neighbours."""
    a = np.zeros((n, n), np.int64)
    for i in range(n - 1, 0, -1):
        for j in range(i - 1, -1, -1):
            a[i, j] = a[j, i] = key & 1
            key >>= 1
    v = 0
    for i in range(n):
        if np.sum(a[i]) > np.sum(a[v]):
            v = i
    rest = np.array([i for i in range(n) if i != v])
    m = n - 1
    b = np.zeros((m, m), np.int64)
    for i in range(m):
        for j in range(m):
            b[i, j] = a[rest[i], rest[j]]
    near = [i for i in range(m) if a[v, rest[i]]]
    d, found = len(near), 0
    # choice[q]: -2 not tried, -1 left alone, -3 already paired with an earlier neighbour, otherwise the partner of q
    used, q = 0, 0
    choice = np.full(d + 1, -2)
    while q >= 0:
        if q == d:
            out[found] = key_of(b, m)
            found += 1
            q -= 1
            continue
        c = choice[q]
        if c == -2:
            if used >> q & 1:
                choice[q] = -3
            else:
                choice[q] = -1
                used |= 1 << q
            q += 1
            choice[q] = -2
            continue
        if c == -3:
            choice[q] = -2
            q -= 1
            continue
        if c == -1:
            c = q
        else:
            used &= ~(1 << c)
            b[near[q], near[c]] = b[near[c], near[q]] = 1
        c += 1
        while c < d and (used >> c & 1 or not b[near[q], near[c]]):
            c += 1
        if c == d:
            used &= ~(1 << q)
            choice[q] = -2
            q -= 1
            continue
        choice[q] = c
        used |= 1 << c
        b[near[q], near[c]] = b[near[c], near[q]] = 0
        q += 1
        choice[q] = -2
    return found


def first_step(m, r):
    """The same step for the complete graph on m points without r disjoint pairs, whose key may need 66 bits."""
    a = np.ones((m, m), np.int64) - np.eye(m, dtype=np.int64)
    for i in range(r):
        a[2 * i, 2 * i + 1] = a[2 * i + 1, 2 * i] = 0
    b, out = a[:m - 1, :m - 1].copy(), {}

    def go(left):
        if not left:
            k = int(key_of(b, m - 1))
            out[k] = out.get(k, 0) + 1
            return
        x, left = left[0], left[1:]
        go(left)
        for y in left:
            if b[x, y]:
                b[x, y] = b[y, x] = 0
                go([z for z in left if z != y])
                b[x, y] = b[y, x] = 1
    go([i for i in range(m - 1) if a[m - 1, i]])
    return out


def completions(m, r):
    """Systems on m points in which no triple holds one of r given disjoint pairs."""
    if m < 2:
        return 1
    graphs = first_step(m, r)
    for size in range(m - 1, 1, -1):
        new = {}
        for k, w in graphs.items():
            found = without_a_point(k, size, ROOM)
            for x, t in zip(*(u.tolist() for u in np.unique(ROOM[:found], return_counts=True))):
                new[x] = new.get(x, 0) + w * t
        graphs = new
    return sum(graphs.values())


def systems(n, show=False):
    if n == 0:
        return 1
    total = 0
    for r in range((n - 1) // 2 + 1):
        ways = factorial(n - 1) // (factorial(n - 1 - 2 * r) * 2 ** r * factorial(r))
        value = completions(n - 1, r)
        if show:
            print(f"  {r} pairs: {ways} * {value}", flush=True)
        total += ways * value
    return total


def listed(n):
    """(all the systems, those that cover every point), one by one from the definition."""
    triples = [set(t) for t in combinations(range(n), 3)]

    def grow(i, chosen):
        every, cover = 1, int(len(set().union(*chosen)) == n)
        for j in range(i, len(triples)):
            if all(len(triples[j] & t) < 2 for t in chosen):
                x, y = grow(j + 1, chosen + [triples[j]])
                every, cover = every + x, cover + y
        return every, cover
    return grow(0, [])


if __name__ == "__main__":
    top, b = int(sys.argv[1]) if len(sys.argv) > 1 else 11, []
    for n in range(top + 1):
        b.append(systems(n, show=n == top))
        a = sum((-1) ** (n - k) * comb(n, k) * b[k] for k in range(n + 1))
        if n <= 7 and listed(n) != (b[n], a):
            raise SystemExit(f"the list for n = {n} does not agree")
        print(n, b[n], a, flush=True)
