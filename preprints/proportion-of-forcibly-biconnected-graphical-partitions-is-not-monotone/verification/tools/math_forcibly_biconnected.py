"""Forcibly biconnected graphical partitions of 2n (every realization is 2-connected), g2f(2n) in Wang's notation.

Usage: python tools/math_forcibly_biconnected.py NMAX [WORKERS]

Criterion (split): a graphical partition d has a realization that is not 2-connected iff some part v can be
written v = a + b (a, b >= 0) and the other parts split into nonempty A, B with A + {a} and B + {b} graphical.
Glue the two graphs at v; a = 0 gives a disconnected realization. Conversely, a cut vertex v (or a disconnected
realization) gives such a split. Only forcibly connected partitions are candidates. At least 3 vertices needed.

Independent check: walk(d) visits every labeled realization (2-switches connect them: Hakimi 1962; Fulkerson,
Hoffman and McAndrew 1965) and tests 2-connectivity with networkx. Positive control: Table 7 of K. Wang,
arXiv:1805.01771 (2n = 10, 20, 30, 40: 2, 10, 55, 262).

Wang conjectures (Section 4.3, question 2) that g2f(2n)/g1f(2n) decreases for n >= 5. It does not: the ratio rises
at n = 8 -> 9 (4/33 -> 7/54), 14 -> 15 and 17 -> 18.
Writes data/math/forcibly_biconnected.json: {n: [g1f, g2f]}.
"""
import importlib.util
import json
import sys
from functools import lru_cache
from itertools import product
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location("math_forcibly_connected", Path(__file__).resolve().with_name("math_forcibly_connected.py"))
_fc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_fc)
forcibly_connected, parts = _fc.forcibly_connected, _fc.parts


@lru_cache(maxsize=None)
def graphical(d):
    """d nonincreasing tuple of positive ints; full Erdos-Gallai."""
    if sum(d) % 2:
        return False
    for k in range(1, len(d) + 1):
        if sum(d[:k]) > k * (k - 1) + sum(min(x, k) for x in d[k:]):
            return False
    return True


def _graphical_with(ms, extra):
    return graphical(tuple(sorted([x for x in ms if x] + ([extra] if extra else []), reverse=True)))


def has_non_biconnected_realization(d):
    if len(d) < 3:
        return True
    for v in sorted(set(d), reverse=True):
        rest = list(d)
        rest.remove(v)
        cnt = {}
        for x in rest:
            cnt[x] = cnt.get(x, 0) + 1
        keys = list(cnt)
        for choice in product(*[range(cnt[k] + 1) for k in keys]):
            other = tuple(cnt[k] - c for k, c in zip(keys, choice))
            if choice > other:  # A and B play the same role
                continue
            A = [k for k, c in zip(keys, choice) for _ in range(c)]
            if not A or len(A) == len(rest):
                continue
            B = [k for k, c in zip(keys, other) for _ in range(c)]
            for a in range(v + 1):
                b = v - a
                if a <= len(A) and b <= len(B) and _graphical_with(A, a) and _graphical_with(B, b):
                    return True
    return False


def forcibly_biconnected(d):
    d = tuple(d)
    return graphical(d) and forcibly_connected(d) and not has_non_biconnected_realization(d)


def walk(d):
    """Independent test: every labeled realization of d is 2-connected (small d only)."""
    import networkx as nx

    if len(d) < 3:
        return False
    G = nx.empty_graph(len(d))
    rem = list(enumerate(d))
    while rem:  # Havel-Hakimi
        rem.sort(key=lambda t: -t[1])
        v, k = rem.pop(0)
        for i in range(k):
            u, du = rem[i]
            G.add_edge(v, u)
            rem[i] = (u, du - 1)
        rem = [t for t in rem if t[1] > 0]
    key = lambda H: frozenset(frozenset(e) for e in H.edges())
    seen, stack = {key(G)}, [G]
    while stack:
        H = stack.pop()
        if not nx.is_biconnected(H):
            return False
        E = list(H.edges())
        for i, (a, b) in enumerate(E):
            for c, e in E[i + 1:]:
                for x, y in ((c, e), (e, c)):
                    if len({a, b, x, y}) < 4 or H.has_edge(a, x) or H.has_edge(b, y):
                        continue
                    K = H.copy()
                    K.remove_edges_from([(a, b), (c, e)])
                    K.add_edges_from([(a, x), (b, y)])
                    k = key(K)
                    if k not in seen:
                        seen.add(k)
                        stack.append(K)
    return True


def count(n):
    g1 = g2 = 0
    for d in parts(2 * n, 2 * n):
        if not graphical(d) or not forcibly_connected(d):
            continue
        g1 += 1
        if not has_non_biconnected_realization(d):
            g2 += 1
    return n, g1, g2


if __name__ == "__main__":
    nmax = int(sys.argv[1])
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    out = {}
    with Pool(workers) as pool:
        for n, g1, g2 in pool.imap(count, range(1, nmax + 1)):
            out[str(n)] = [g1, g2]
            print(n, g1, g2, round(g2 / g1, 6) if g1 else 0, flush=True)
    if (ROOT / "data" / "math").is_dir():  # inside the repository; the copy sent with the note only prints
        (ROOT / "data" / "math" / "forcibly_biconnected.json").write_text(json.dumps(out, indent=0), encoding="utf-8")
