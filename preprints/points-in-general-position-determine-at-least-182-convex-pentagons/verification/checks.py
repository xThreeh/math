"""How each number of paper.tex is verified. Python 3 only, no other packages.

    python checks.py [FOLDER]     FOLDER has the outputs run-*.txt; by default data/ next to this file

Every line of an output is a block of configurations with 11 points: its number, how many it has, the
steps, the solutions tested, how many of them failed the axioms ("bad") and how many configurations
with 12, 13, ..., 17 points were kept. A set with 17 points would appear in a line FOUND.
"""
from __future__ import annotations

import re
import sys
from itertools import combinations
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEVELS = [408767, 4788149, 33857480, 127351488, 172019709, 132435840, 0]
BLOCKS = 4088
LINE = re.compile(r"chunk (\d+) (\d+) nodes \d+ raw \d+ bad (\d+) counts((?: \d+){6}) \.$")


def convex(five) -> bool:
    """Five points in convex position: none of them is inside a triangle of others."""
    def turn(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]) > 0
    return not any(turn(a, b, p) == turn(b, c, p) == turn(c, a, p)
                   for p in five for a, b, c in combinations([q for q in five if q != p], 3))


def pentagons(points) -> int:
    return sum(convex(f) for f in combinations(points, 5))


def figure(tex: str) -> list[tuple[int, int]]:
    """The points of the figure, in thousandths."""
    return [(round(1000 * float(x)), round(1000 * float(y)))
            for row in re.findall(r"\\foreach \\p in \{(.*?)\} \\fill", tex)
            for x, y in re.findall(r"\((-?[\d.]+),(-?[\d.]+)\)", row)]


def upper(n: int) -> int:
    return comb(n // 2, 5) + comb((n + 1) // 2, 5)


def limits(n: int, t: int) -> dict[int, int]:
    out = {n: t}
    while n > 11:
        t, n = t * (n - 5) // n, n - 1
        out[n] = t
    return out


def read_run(path: Path) -> dict[int, tuple]:
    blocks = {}
    for line in path.read_text(encoding="ascii").splitlines():
        if line.startswith("FOUND"):
            raise SystemExit(f"{path.name}: {line}")
        m = LINE.match(line)
        if m:
            value = int(m[2]), int(m[3]), tuple(map(int, m[4].split()))
            if blocks.setdefault(int(m[1]), value) != value:
                raise SystemExit(f"{path.name}: block {m[1]} appears with two different results")
    return blocks


def tests(folder: Path = HERE / "data") -> list[tuple[str, bool]]:
    tex = (HERE / "paper.tex").read_text(encoding="utf-8") if (HERE / "paper.tex").exists() else ""
    out = [("upper bound 182, 252, 378", [upper(n) for n in (17, 18, 19)] == [182, 252, 378]),
           ("averages 252 and 342", (-(-18 * 182 // 13), -(-19 * 252 // 14)) == (252, 342)),
           ("limits of the table", list(limits(17, 181).values()) == [181, 127, 87, 58, 37, 22, 12])]
    if tex:
        pts = figure(tex)
        out += [("figure: 17 points, no three on a line, 182 pentagons",
                 len(pts) == 17 and pentagons(pts) == 182 and all(
                     (b[0] - a[0]) * (c[1] - a[1]) != (b[1] - a[1]) * (c[0] - a[0]) for a, b, c in combinations(pts, 3)))]
        shown = [int(x.replace(r"\,", "")) for x in re.findall(r"^\$1\d\$ & .*? & \$([\d\\,]+)\$", tex, re.M)]
        out.append(("table equal to the output", shown == LEVELS))
    runs = [read_run(p) for p in sorted(folder.glob("run-*.txt"))]
    out.append(("two complete runs", len(runs) == 2 and all(set(r) == set(range(BLOCKS)) for r in runs)))
    for i, r in enumerate(runs, 1):
        sums = [sum(v[0] for v in r.values()), *(sum(v[2][k] for v in r.values()) for k in range(6))]
        out.append((f"run {i}: totals {sums}, none rejected", sums == LEVELS and not any(v[1] for v in r.values())))
    out.append(("the two runs agree in every block", len(runs) == 2 and runs[0] == runs[1]))
    return out


def check(F):
    ok = dict(tests())
    assert all(ok.values()), [k for k, v in ok.items() if not v]
    F.exactly(r"\mu_5(n)\le", r"\mu_5(n)\le\binom{\lfloor n/2\rfloor}{5}+\binom{\lceil n/2\rceil}{5}",
              ok["upper bound 182, 252, 378"])
    F.exactly(r"T\,\frac{n-5}{n}", r"\Big\lfloor T\,\frac{n-5}{n}\Big\rfloor", ok["limits of the table"])
    F.table(1, "pentagons", lambda r: limits(17, 181)[int(r["n"])] == int(re.sub(r"\D", "", str(r["pentagons"]))))
    F.table(1, "configurations", lambda r: LEVELS[int(r["n"]) - 11] == int(re.sub(r"\D", "", str(r["configurations"]))))
    controls = (HERE / "data" / "controls.txt").read_text(encoding="ascii")
    assert "2 3 16 135 3315 158830" in controls and "at most 182 pentagons: found 1496" in controls
    second, first = re.findall(r"^n=13 configs=38207840 (?:within reach=33857480 )?\| (.*)$", controls, re.M)
    assert first == second and sum(int(x.split(":")[1]) for x in first.split()) == 38207840
    F.number(38207840, "data/controls.txt")
    for x in (3315, 158830, 1496):
        F.number(x, "data/controls.txt")
    F.number(BLOCKS, "blocks in data/run-1.txt and data/run-2.txt")


if __name__ == "__main__":
    results = tests(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "data")
    for name, ok in results:
        print("OK  " if ok else "FAIL", name)
    raise SystemExit(not all(ok for _, ok in results))
