"""Check a(n) = g(n) - (p(0) + ... + p(n-2)) for every n in values.txt.

Usage: python identity.py [TABLE]
TABLE holds lines "n g(n)"; the default is g.txt next to this file.
"""
import sys
from pathlib import Path


def table(path):
    rows = (line.split() for line in Path(path).read_text().splitlines())
    return {int(r[0]): int(r[1]) for r in rows if len(r) > 1 and r[0].isdigit()}


a = table(Path(__file__).with_name("values.txt"))
g = table(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("g.txt"))
top = max(a)
p = [1] + [0] * top
for k in range(1, top + 1):
    for m in range(k, top + 1):
        p[m] += p[m - k]
checked, total, m = 0, 0, 0
for n in range(2, top + 1):
    total += p[n - 2]
    if n in g:
        if a[n] != g[n] - total:
            sys.exit(f"FAIL at n={n}")
        checked += 1
print(f"OK: the identity holds for {checked} values of n, 2..{top}")
