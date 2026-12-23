"""Labelled simple graphs on n vertices with exactly one triangle: the binomial transform, and a list for n <= 7.

COVERING holds the numbers of these graphs without isolated vertices, from the sequence A372171 of the OEIS
(https://oeis.org, CC BY-SA 4.0). The columns are n and the number of graphs; for n <= 7 every graph is also tested.

Run:  python terms.py
"""
from itertools import combinations
from math import comb

COVERING = (0, 0, 0, 1, 12, 220, 5460, 191975, 9596160, 683389812, 69270116040, 9971744070090, 2032431646485900,
            584437846186489438, 236192495624151891552)


def listed(n):
    place = {p: i for i, p in enumerate(combinations(range(n), 2))}
    triangles = [sum(1 << place[p] for p in combinations(t, 2)) for t in combinations(range(n), 3)]
    return sum(sum(g & t == t for t in triangles) == 1 for g in range(1 << len(place)))


for n in range(len(COVERING)):
    total = sum(comb(n, k) * COVERING[k] for k in range(n + 1))
    if n <= 7 and listed(n) != total:
        raise SystemExit(f"the list and the formula differ for n = {n}")
    print(n, total, flush=True)
