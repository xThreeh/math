"""Every number of the paper, without Lean: the three multiplications, the seven families, the single orders and the count.

    python checks.py          about one minute; it needs numpy
"""
import json
import re
import sys
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = next(d for d in (d / "proofs" / "hamilton-squares" for d in (HERE, *HERE.parents)) if (d / "familias.json").exists())
THREADS = {13: ("hilos13.json", 2, 1, ()), 17: ("hilos17.json", 1, 4, (1,)), 29: ("hilos29.json", 2, 1, (4, 10, 17, 27))}


def load(name):
    return json.loads((DATA / name).read_text(encoding="utf-8"))


def decomposition(n, cycles):
    """(n-1)/4 cyclic orders of all the points, with every pair at distance 1 or 2 exactly once"""
    if 4 * len(cycles) != n - 1:
        return False
    seen = bytearray(n * n)
    for h in cycles:
        if len(h) != n or len(set(h)) != n:
            return False
        for d in (1, 2):
            for i in range(n):
                a, b = sorted((h[i], h[(i + d) % n]))
                if a == b or seen[a * n + b]:
                    return False
                seen[a * n + b] = 1
    return True


def counts(n):
    """how many times the closed walk uses each slope (Lemma 3)"""
    t, r = divmod(n, 3)
    return [(t + 1, t, t - 1), (t + 2, t, t - 1), (t + 2, t + 1, t - 1)][r]


def walk(n):
    seq = [v for v, c in enumerate(counts(n)) for _ in range(c)]
    w = [None] * n
    for place, v in zip([*range(0, n, 2), *range(1, n, 2)], seq):
        w[place] = v
    assert all(w[i] != w[(i + 1) % n] for i in range(n)), n
    return w


def full(n, m):
    name, step, s, fixed = THREADS[m]
    x = load(name)
    x = x[0] if isinstance(x[0][0], list) else x
    out = [[((c + step * r) % n, (y + a) % m) for r in range(n) for c, y in x] for a in range(m)]
    w, three = walk(n), (0, s, -s)
    for f in [[a] * n for a in fixed] + [[three[(v + i) % 3] for v in w] for i in range(3)]:
        assert gcd(sum(f), m) == 1, (n, m)
        y, h = 0, []
        for _ in range(m):
            for c in range(n):
                h.append((c, y))
                y = (y + f[c]) % m
        out.append(h)
    return out


def colours(n):
    col = [i % 3 for i in range(n)]
    if n % 3 == 1:
        col[-1] = 3
    if n % 3 == 2:
        col[-2:] = [3, 4]
    assert all(col[i] != col[(i + d) % n] for i in range(n) for d in (1, 2)), n
    return col


def hollow(n, m):
    col = colours(n)
    return [[(c, k if s == 0 else (j + s * k) % m) for k in range(m) for c, s in enumerate(col)] for j in range(m)]


def multiply(base, m):
    n = len(base[0])
    return [[h[c] * m + y for c, y in g] for i, h in enumerate(base) for g in (full(n, m) if i == 0 else hollow(n, m))]


def prime(n):
    return n > 1 and all(n % p for p in range(2, int(n**0.5) + 1))


def good(q):
    """prime with 4 | ord_q(2)"""
    if not prime(q) or q == 2:
        return False
    k, x = 1, 2 % q
    while x != 1:
        k, x = k + 1, 2 * x % q
    return k % 4 == 0


SINGLE = (73, 77, 81, 85, 89, 93, 117, 121, 133, 145, 153, 161, 165, 209, 221, 253)
FAMILY = {9: 11, 13: 11, 17: 11, 21: 23, 25: 11, 29: 11, 37: 11}


def settled(top):
    known = {n for n in range(5, 70, 4) if n != 9} | {105}  # Parczyk, Rathke and Szabo
    known |= {q for q in range(5, top + 1) if good(q)}
    published = set(known)
    known |= set(SINGLE) | {m * q for m, low in FAMILY.items() for q in range(low, top // m + 1) if good(q) and gcd(m, q) == 1}
    while True:
        new = {13 * n for n in known if n >= 9} | {m * n for m in (17, 29) for n in known if n >= 9 and n % m}
        new = {n for n in new if n <= top} - known
        if not new:
            return published, known
        known |= new


def differences(m):
    """height differences, up to sign, that the cycles of Table 1 leave out at column distance 1 and 2; None if one is repeated"""
    name, step, _, _ = THREADS[m]
    x = load(name)
    x = x[0] if isinstance(x[0][0], list) else x
    if len(x) != m or sorted(y % m for _, y in x) != list(range(m)):
        return None
    seen = []
    for i in range(m):
        for k in (1, 2):
            c, y = (x + [[a + step, b] for a, b in x])[i + k]
            c, y = c - x[i][0], y - x[i][1]
            c, y = (c, y % m) if c > 0 or c == 0 and y % m <= m // 2 else (-c, -y % m)
            seen.append((c, y))
    if len(set(seen)) != 2 * m or {y for c, y in seen if c == 0} != set(range(1, m // 2 + 1)) or max(c for c, _ in seen) > 2:
        return None
    return [set(range(m)) - {y for c, y in seen if c == k} for k in (1, 2)]


def check(F):
    def left(m, one, two):
        return differences(m) == [{v % m for v in one}, {v % m for v in two}]

    fixed = THREADS[29][3]
    F.exactly(r"\text{difference }1", r"\begin{array}{r@{\quad}l@{\quad}l}m&\text{difference }1&\text{difference }2", True)
    F.exactly(r"13&0,", r"13&0,\pm1&0,\pm1", left(13, (0, 1, -1), (0, 1, -1)))
    F.exactly(r"17&0,", r"17&0,\pm4,1&0,\pm4,2", left(17, (0, 4, -4, 1), (0, 4, -4, 2)))
    F.exactly(r"29&0,", r"29&0,\pm1,F&0,\pm1,2F\end{array}", left(29, (0, 1, -1, *fixed), (0, 1, -1, *(2 * f for f in fixed))))
    F.table(1, r"\text{difference }1", lambda r: left(*{13: (13, (0, 1, -1), (0, 1, -1)), 17: (17, (0, 4, -4, 1), (0, 4, -4, 2)),
                                                        29: (29, (0, 1, -1, *fixed), (0, 1, -1, *(2 * f for f in fixed)))}[int(r["m"])]))

    def points(r):
        name, step, _, _ = THREADS[int(r["m"])]
        x = load(name)
        x = x[0] if isinstance(x[0][0], list) else x
        return int(r["w"]) == step and [[int(a), int(b)] for a, b in re.findall(r"\((-?\d+),(\d+)\)", str(r["points"]))] == [[a, b % int(r["m"])] for a, b in x]

    F.table(2, "points", points)
    F.table(2, "w", points)
    nine = next(c for c in load("familias.json") if c["m"] == 9)
    printed = F.papel.tex[F.papel.tex.index("the certificate has"):F.papel.tex.index("The other six certificates")]
    lists = [[int(x) for x in g.split(",")] for g in re.findall(r"\((-?\d+(?:,-?\d+)*)\)", printed)]
    same = nine["w"] == -2 and lists == nine["X"] + [g for _, g in nine["rectos"]] + nine["completo"]
    F.exactly(r"(0,0),(0,4),(-8,5)", r"\begin{gathered}(0,0),(0,4),(-8,5),(-8,8),(-10,6),", same)
    F.exactly(r"(-6,2),(-2,3)", r"(-6,2),(-2,3),(-2,1),(-3,7).\end{gathered}", same)
    before, after = settled(2000)
    total = {n for n in range(5, 2001, 4) if n != 9}
    for value, text in ((len(total), "orders"), (len(total & before), "known before"), (len(total & after), "solved now"), (min(total - after), "least open order"),
                        (min(total - before), "least order open before")):
        F.number(value, text)
    F.limit(2000)


def main():
    bad = 0

    def say(ok, text):
        nonlocal bad
        bad += not ok
        print("ok " if ok else "BAD", text)

    say(all(len(set(counts(n))) == 3 and sum(counts(n)) == n and max(counts(n)) <= (n - 1) // 2
            and max(counts(n)) - min(counts(n)) < 13 for n in range(9, 2000, 2)), "Lemma 3: the walk exists for odd n from 9 to 1999")
    k13 = [[a * i % 13 for i in range(13)] for a in (1, 3, 4)]
    say(decomposition(13, k13), "K_13")
    for m in (13, 17, 29):
        big = multiply(k13, m)
        say(decomposition(13 * m, big), f"K_{13 * m} from K_13")
        big[1][0], big[1][1] = big[1][1], big[1][0]
        say(not decomposition(13 * m, big), f"K_{13 * m} with two points exchanged is rejected")
    say(decomposition(2197, multiply(multiply(k13, 13), 13)), "K_2197 = K_{13^3}")
    sys.path[:0] = [str(HERE / "tools"), str(HERE.parents[2] / "tools")]
    import hamilton_familia as fam
    for m, low in FAMILY.items():
        q = next(q for q in range(low, 200) if good(q) and gcd(m, q) == 1)
        c = fam.familias()[m]
        say(bool(fam.certificado(c)), f"certificate m = {m}")
        h = fam.orden(c, q)
        say(decomposition(m * q, [[int(v) for v in g] for g in h]), f"K_{m * q} = K_{{{m}·{q}}} from it")
    before, after = settled(2000)
    total = {n for n in range(5, 2001, 4) if n != 9}
    print(len(total), "orders up to 2000;", len(total & before), "known before;", len(total & after), "now; open:", sorted(total - after)[:8])
    say(not (set(SINGLE) & before), "none of the single orders was known")
    return bad


if __name__ == "__main__":
    sys.exit(bool(main()))
