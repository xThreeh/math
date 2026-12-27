"""The parameters of the 49 codes, computed from the matrices in codes.txt. It uses Python 3.10 or later and NumPy 2.

    python checks.py          about a minute
"""
import re
import sys
from pathlib import Path

import numpy as np

CONJ, INV = {0: 0, 1: 1, 2: 3, 3: 2}, {1: 1, 2: 3, 3: 2}  # 2 is w and 3 is w^2 = w + 1


def times(a, b):
    return 0 if 0 in (a, b) else (a + b - 2) % 3 + 1


def reduced(rows):
    rows, k = [r[:] for r in rows], 0
    for j in range(len(rows[0])):
        p = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if p is None:
            continue
        rows[k], rows[p] = rows[p], rows[k]
        u = INV[rows[k][j]]
        rows[k] = [times(u, x) for x in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][j]:
                f = rows[i][j]
                rows[i] = [a ^ times(f, b) for a, b in zip(rows[i], rows[k])]
        k += 1
        if k == len(rows):
            break
    return rows[:k]


def gram(rows):
    out = []
    for r in rows:
        out.append([])
        for s in rows:
            x = 0
            for u, v in zip(r, s):
                x ^= times(u, CONJ[v])
            out[-1].append(x)
    return out


def orthogonal(rows):
    """A basis of the vectors x with H x^dagger = 0."""
    rows = reduced(rows)
    n, out = len(rows[0]), []
    pivots = [next(j for j, x in enumerate(r) if x) for r in rows]
    for f in range(n):
        if f not in pivots:
            v = [0] * n
            v[f] = 1
            for r, p in zip(rows, pivots):
                v[p] = r[f]
            out.append([CONJ[x] for x in v])
    return out


def pack(v):
    return sum((x & 1) << i for i, x in enumerate(v)), sum((x >> 1) << i for i, x in enumerate(v))


def lightest(basis):
    """The least weight in the span, and one vector of that weight. The first nonzero coefficient is 1."""
    low, high = np.zeros(1, np.uint64), np.zeros(1, np.uint64)
    n, best = len(basis[0]), (99, None)
    for r in basis:
        parts = [pack([times(c, x) for x in r]) for c in range(4)]
        a, b = low ^ np.uint64(parts[1][0]), high ^ np.uint64(parts[1][1])
        w = np.bitwise_count(a | b)
        i = int(w.argmin())
        if w[i] < best[0]:
            best = int(w[i]), [(int(a[i]) >> j & 1) | (int(b[i]) >> j & 1) << 1 for j in range(n)]
        if r is not basis[-1]:
            low = np.concatenate([low ^ np.uint64(x) for x, _ in parts])
            high = np.concatenate([high ^ np.uint64(z) for _, z in parts])
    return best


def codes():
    text = (Path(__file__).parent / "codes.txt").read_text(encoding="utf-8")
    for block in text.strip().split("\n\n")[1:]:
        head, *rows = block.split("\n")
        n, k, d, c = map(int, re.match(r"\[\[(\d+),(\d+),(\d+);(\d+)\]\]", head).groups())
        yield (n, k, d, c, int(re.search(r"before: (\d+)", head)[1])), [[int(x) for x in r] for r in rows]


def parameters(rows):
    n, r = len(rows[0]), len(rows)
    assert len(reduced(rows)) == r
    c = len(reduced(g)) if any(map(any, g := gram(rows))) else 0
    d, x = lightest(orthogonal(rows))
    assert len(reduced([*rows, x])) == r + 1  # the lightest vector is not in the row space of H
    return n, n - 2 * r + c, d, c


def results():
    return [head for head, rows in codes() if parameters(rows) == head[:4]]


def check(F):
    good, listed = {h[:4] for h in results()}, [(h, r) for h, r in codes()]
    before = {h[:4]: h[4] for h, _ in listed}
    F.exactly(r"c=\operatorname{rank}(HH^\dagger),", r"c=\operatorname{rank}(HH^\dagger),", len(good) == len(listed) == 49)
    F.exactly(r"k=n-2r+c", r"k=n-2r+c", len(good) == 49)
    names = {0: "0", 1: "1", 2: r"\omega", 3: r"\omega^2"}
    first = " ; ".join(" ".join(names[x] for x in row) for row in listed[0][1])
    F.exactly(r"H=\begin{pmatrix}", r"H=\begin{pmatrix} " + first + r" \end{pmatrix}.", listed[0][0][:4] == (9, 3, 4, 2))
    key = lambda row: tuple(int(row[x]) for x in "nkdc")
    for table in (1, 2):
        for column in "nkdc":
            F.table(table, column, lambda row: key(row) in good)
        F.table(table, "d_0", lambda row: before.get(key(row)) == int(row["d_0"]) <= int(row["d"]))
    F.number(49, "the codes in codes.txt")
    assert sum(h[2] > h[4] for h, _ in listed) == 42 and sum(h[2] == h[4] for h, _ in listed) == 7
    F.number(42, "the codes in codes.txt with d > d_0")
    F.number(7, "the codes in codes.txt with d = d_0")
    F.number(89, "the codes of the deposit of November 2026")
    F.number(19, "the least length in that deposit")
    F.number(47, "the greatest length in that deposit")
    F.number(30, "the greatest length")


def main():
    good = results()
    assert len(good) == 49 and all(d >= before for *_, d, _, before in good) and sum(d > before for *_, d, _, before in good) == 42
    print(len(good), "codes have the parameters given in codes.txt, with the exact distance")


if __name__ == "__main__":
    sys.exit(main())
