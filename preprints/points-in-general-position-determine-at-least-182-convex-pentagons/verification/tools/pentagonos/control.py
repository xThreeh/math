"""Control for the convex pentagon search, written apart from the C++ programs.

    python tools/pentagonos/control.py ancestro 17 12 SALIDA.bin [NIVEL.bin]

Builds the known arrangement with C(9,5)+C(8,5) = 182 convex pentagons from real coordinates, counts
its pentagons one by one, removes a point of largest degree again and again, as the search does, and
writes the 12 points that are left in the format of extiende.cpp. The search started from them with
T = 182 must come back to the arrangement; with NIVEL.bin the 12 points must also be in that list.
    python tools/pentagonos/control.py contar CLAVE_HEX N    counts the pentagons of a FOUND line
"""
from __future__ import annotations

import struct
import sys
from itertools import combinations
from math import comb
from pathlib import Path

M, WORDS = 18, 11
TRI = {}
for d in range(3, M):
    for b in range(2, d):
        for a in range(1, b):
            TRI[a, b, d] = len(TRI)


def curves(n: int) -> list[tuple[int, int]]:
    """Two facing curves, each bulging towards the other: only five points of one curve are convex."""
    up, low = (n + 1) // 2, n // 2
    return [(7 * i, 10**6 + 49 * i * i) for i in range(up)] + [(7 * i + 3, -(10**6) - (7 * i + 3) ** 2) for i in range(low)]


def signs(p: list[tuple[int, int]]) -> dict[tuple[int, int, int], int]:
    s = {}
    for a, b, c in combinations(range(len(p)), 3):
        v = (p[b][0] - p[a][0]) * (p[c][1] - p[a][1]) - (p[b][1] - p[a][1]) * (p[c][0] - p[a][0])
        if not v:
            raise ValueError("three points on a line")
        v = 1 if v > 0 else -1
        for t in ((a, b, c), (b, c, a), (c, a, b)):
            s[t] = v
        for t in ((b, a, c), (a, c, b), (c, b, a)):
            s[t] = -v
    return s


def convex(s: dict, five: tuple[int, ...]) -> bool:
    """Convex position: every point is an end of an edge with the other three on one side."""
    out = {q for q in five for r in five if q != r and all(s[q, r, x] > 0 for x in five if x not in (q, r))}
    return len(out) == len(five)


def pentagons(s: dict, pts: list[int]) -> list[tuple[int, ...]]:
    return [f for f in combinations(pts, 5) if convex(s, f)]


def canonical(s: dict, pts: list[int]) -> tuple[int, ...]:
    """Smallest of the codes read around each hull point, in both senses, as eleven 64-bit words."""
    best = None
    for h in pts:
        rest = [q for q in pts if q != h]
        first = [q for q in rest if all(s[h, q, x] > 0 for x in rest if x != q)]
        if not first:
            continue
        order = [h, *sorted(rest, key=lambda q: sum(s[h, x, q] > 0 for x in rest if x != q))]
        for o, sg in ((order, 1), ([h, *order[:0:-1]], -1)):
            w = [0] * WORDS
            for d in range(3, len(o)):
                for b in range(2, d):
                    for a in range(1, b):
                        if s[o[a], o[b], o[d]] * sg > 0:
                            t = TRI[a, b, d]
                            w[t >> 6] |= 1 << (t & 63)
            best = tuple(w) if best is None else min(best, tuple(w))
    return best


def ancestor(s: dict, pts: list[int], size: int) -> list[int]:
    while len(pts) > size:
        five = pentagons(s, pts)
        deg = {q: sum(q in f for f in five) for q in pts}
        top = max(deg.values())
        pts = min(([x for x in pts if x != q] for q in pts if deg[q] == top), key=lambda r: canonical(s, r))
    return pts


def from_key(words: tuple[int, ...], n: int) -> dict:
    s = {}
    for a, b, c in combinations(range(n), 3):
        v = 1 if a == 0 or words[TRI[a, b, c] >> 6] >> (TRI[a, b, c] & 63) & 1 else -1
        s.update({t: v for t in ((a, b, c), (b, c, a), (c, a, b))})
        s.update({t: -v for t in ((b, a, c), (a, c, b), (c, b, a))})
    return s


def main(argv: list[str]) -> int:
    if argv[0] == "contar":
        w = tuple(int(argv[1][16 * i:16 * i + 16], 16) for i in range(WORDS))
        print(len(pentagons(from_key(w, int(argv[2])), list(range(int(argv[2]))))))
        return 0
    n, size, out = int(argv[1]), int(argv[2]), argv[3]
    s, pts = signs(curves(n)), list(range(n))
    total = len(pentagons(s, pts))
    left = ancestor(s, pts, size)
    key = canonical(s, left)
    with open(out, "wb") as h:
        h.write(struct.pack(f"<{WORDS}Q", *key))
    print(f"{n} points, {total} pentagons (formula {comb((n + 1) // 2, 5) + comb(n // 2, 5)}); {size} left with {len(pentagons(s, left))}")
    print("whole arrangement", "".join(f"{w:016x}" for w in canonical(s, pts)))
    if len(argv) > 4:
        data, z = Path(argv[4]).read_bytes(), struct.pack(f"<{WORDS}Q", *key)
        at = data.find(z)
        while at % (8 * WORDS) and at >= 0:
            at = data.find(z, at + 1)
        print("in the list" if at >= 0 else "NOT IN THE LIST")
        return at < 0
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
