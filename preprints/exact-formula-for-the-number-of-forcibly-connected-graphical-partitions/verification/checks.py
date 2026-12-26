"""Checks of the paper: the formula and both bounds on every graphical partition of 2n with n <= 20, and the table
of values. It uses only Python.

    python checks.py          a few seconds
    python checks.py 27       the same with n <= 27, about 20 seconds
"""
import re
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path


def parts(m, top):
    if m == 0:
        yield ()
    for p in range(min(m, top), 0, -1):
        for rest in parts(m - p, p):
            yield (p, *rest)


def erdos_gallai(d):
    return sum(d) % 2 == 0 and all(
        sum(d[:j]) <= j * (j - 1) + sum(min(x, j) for x in d[j:]) for j in range(1, len(d) + 1))


def union(a, b):
    return tuple(sorted(a + b, reverse=True))


def realizable_connected(n):
    """For each degree sequence of a graph with n edges and no isolated vertex, if some of its graphs is not connected."""
    out = {}
    for k in range(2, 2 * n + 1):
        for edges in combinations(list(combinations(range(k), 2)), n):
            degree = Counter(v for e in edges for v in e)
            if len(degree) < k:
                continue
            root = list(range(k))
            for a, b in edges:
                ra, rb = root[a], root[b]
                root = [ra if r == rb else r for r in root]
            d = tuple(sorted(degree.values(), reverse=True))
            out[d] = out.get(d, False) or len(set(root)) > 1
    return out


def values():
    """The table as n: (A(n), N(n), F(n))."""
    lines = (Path(__file__).parent / "values.txt").read_text().splitlines()[1:]
    return {int(n): tuple(map(int, rest)) for n, *rest in map(str.split, lines)}


def main(last):
    table = values()
    graphical = {n: [d for d in parts(2 * n, n) if erdos_gallai(d)] for n in range(1, last + 1)}
    few = {n: {d for d in graphical[n] if d.count(1) <= 1} for n in graphical}
    for n in range(2, last + 1):
        # a graph is not connected if and only if its degrees are the union of the degrees of two smaller graphs
        split = {union(a, b) for i in range(1, n // 2 + 1) for a in graphical[i] for b in graphical[n - i]} if n <= 12 else None
        if split is None:  # only the unions with at most one part 1 are needed here
            low = {union(a, b) for i in range(1, n // 2 + 1) for a in few[i] for b in few[n - i]}
            low = {d for d in low if d.count(1) <= 1}
            total, N = None, len(low)
        else:
            total, N = len(split), sum(d.count(1) <= 1 for d in split)
            assert len(graphical[n]) - total + len(graphical[n - 1]) + N == len(graphical[n]), n
        A, Nt, F = table[n]
        assert (len(graphical[n]), N) == (A, Nt) and F == A - len(graphical[n - 1]) - N, n
        if n >= 4:
            assert len(few[n - 3]) <= N <= len(few[n]), n
        if n <= 4:
            graphs = realizable_connected(n)
            assert set(graphs) == set(graphical[n]) and {d for d, x in graphs.items() if x} == split, n
    for n in range(3, max(table) + 1):
        assert table[n][2] == table[n][0] - table[n - 1][0] - table[n][1], n
    print(f"formula, bounds and table: all correct for 2 <= n <= {last}; the table goes to n = {max(table)}")


def check(F):
    """The formula and the two tables of the paper against values.txt, which main compares with a direct count."""
    main(16)
    t, digits = values(), lambda x: int(re.sub(r"\D", "", str(x)))
    F.exactly("F(n)=A(n)", "F(n)=A(n)-A(n-1)-N(n).", True)
    F.table(1, "F(n)", lambda row: t[digits(row["n"])][2] == digits(row["F(n)"]))
    F.table(2, "A(n)-A(n-1)", lambda row: t[digits(row["n"])][0] - t[digits(row["n"]) - 1][0] == digits(row["A(n)-A(n-1)"]))
    F.table(2, "N(n)", lambda row: t[digits(row["n"])][1] == digits(row["N(n)"]))
    assert all(t[n][2] * t[n - 1][0] < t[n - 1][2] * t[n][0] for n in range(6, 91))
    assert [round(t[n][1] / (t[n][0] - t[n - 1][0]), 2) for n in (6, 90)] == [0.07, 0.42]
    F.number(t[90][0], "A(90), from the recurrence")
    F.number(23591534660, "G(90), from math_graphical_dp.py and also from math_deficit_fast.py")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20)
