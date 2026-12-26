"""The numbers of the paper, without Lean.

    python checks.py          about a minute; it needs networkx

It counts again both kinds of partition for n <= 11, compares the split criterion with the walk over all the
realizations for n <= 7, and checks the rises of the ratio on the table of the paper.
"""
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in (HERE, *HERE.parents) if (p / "tools/math_forcibly_biconnected.py").exists())
sys.path.insert(0, str(ROOT / "tools"))
import math_forcibly_biconnected as fb  # noqa: E402

data = {int(k): tuple(v) for k, v in json.loads((ROOT / "data/math/forcibly_biconnected.json").read_text(encoding="utf-8")).items()}
r = {n: Fraction(g2, g1) for n, (g1, g2) in data.items() if g2}
EIGHT = [(4, 4, 3, 3, 2), (4, 4, 2, 2, 2, 2), (4, 3, 3, 3, 3), (3, 3, 3, 3, 2, 2)]
NINE = [(5, 5, 2, 2, 2, 2), (5, 4, 3, 2, 2, 2), (4, 4, 4, 3, 3), (4, 4, 4, 2, 2, 2), (4, 4, 3, 3, 2, 2), (4, 3, 3, 3, 3, 2), (3, 3, 3, 3, 3, 3)]


def listed(n):
    return {tuple(sorted(d, reverse=True)) for d in fb.parts(2 * n, 2 * n) if fb.graphical(d) and fb.forcibly_biconnected(d)}


def main():
    for n in range(1, 12):
        assert tuple(fb.count(n)[1:]) == data[n], n
    walked = 0
    for n in range(3, 8):
        for d in fb.parts(2 * n, 2 * n):
            if fb.graphical(d):
                assert fb.forcibly_biconnected(d) == fb.walk(d), d
                walked += 1
    print("counted again up to n = 11; the two methods agree on", walked, "partitions")

    wang = {10: (2, 8), 20: (10, 81), 30: (55, 586), 40: (262, 3308), 50: (1062, 15748), 60: (4171, 66843)}
    assert all(data[k // 2] == (g1, g2) for k, (g2, g1) in wang.items())
    assert r[8] == Fraction(4, 33) and r[9] == Fraction(7, 54) and r[9] - r[8] == Fraction(5, 594) and r[14] - r[13] == Fraction(1, 110292)
    assert [n for n in sorted(r) if n - 1 in r and r[n] > r[n - 1]] == [9, 14, 15, 18, 22, 24, 26, 28]
    assert [n for n in sorted(r) if n + 2 in r and r[n + 2] >= r[n]] == [8, 13]
    print("the ratio rises at n = 9, 14, 15, 18, 22, 24, 26 and 28; Wang's table agrees at six values")
    assert listed(8) == set(EIGHT) and listed(9) == set(NINE)


def check(F):
    """The displayed formulas and the table of the paper."""
    up = r[9] == Fraction(7, 54) > Fraction(4, 33) == r[8]
    F.exactly(r"\frac{7}{54}", r"\frac{g_{2f}(18)}{g_{1f}(18)}=\frac{7}{54}\;>\;\frac{4}{33}=\frac{g_{2f}(16)}{g_{1f}(16)}", up)
    for n, rows in ((8, EIGHT), (9, NINE)):
        good, k = listed(n) == set(rows), 0
        for size in (2, 2) if n == 8 else (2, 2, 2, 1):
            line = r",\quad ".join("(" + ",".join(map(str, d)) + ")" for d in rows[k:k + size])
            F.exactly("(" + ",".join(map(str, rows[k])) + ")", line, good)
            k += size

    def ratio(row):
        n, (value, star) = int(row["n"]), re.match(r"([\d.]+)(.*)", str(row["r(n)"])).groups()
        return value == f"{float(r[n]):.5f}" and bool(star) == (n - 1 in r and r[n] > r[n - 1])

    F.number(110292, "r(14) - r(13) = 1/110292, checked in main")
    F.table(1, "n", lambda row: int(row["n"]) in data)
    F.table(1, r"\head{g_{1f}(2n)}", lambda row: int(row[r"\head{g_{1f}(2n)}"]) == data[int(row["n"])][0])
    F.table(1, r"\head{g_{2f}(2n)}", lambda row: int(row[r"\head{g_{2f}(2n)}"]) == data[int(row["n"])][1])
    F.table(1, "r(n)", ratio)


if __name__ == "__main__":
    main()
