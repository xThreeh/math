"""Check the constructions and the finite computations of the paper. Standard library and numpy."""

from concurrent.futures import ThreadPoolExecutor
from math import gcd

import numpy as np

PATTERNS = {8: "10100101", 12: "101010010101", 16: "1011011101001000", 20: "10110110110100100100", 24: "110110100111001001011000"}
ARCS = {m - 1: [m // 2 - 1 + int(c) for c in p] for m, p in PATTERNS.items()}
THRESHOLDS = {8: (1, 2, 3), 12: (5,), 16: (1, 2, 3, 4, 5, 6, 7), 20: (9,), 24: (9, 10, 11)}


def blowup(n, k, t):
    """Closed neighbourhoods of the k-th power of the cycle C_n with cliques of size t."""
    return [{(i + e) % n * t + r for e in range(-k, k + 1) for r in range(t)} for i in range(n) for _ in range(t)]


def arcs(d, order):
    f = ARCS[d]
    return [{(a - f[a % (d + 1)] + e) % order for e in range(d + 1)} for a in range(order)]


def graph(closed, d):
    """Regular of degree d, without loops, symmetric and connected."""
    assert all(a in c and len(c) == d + 1 for a, c in enumerate(closed))
    assert all(a in closed[b] for a, c in enumerate(closed) for b in c)
    seen, todo = {0}, [0]
    while todo:
        for b in closed[todo.pop()] - seen:
            seen.add(b)
            todo.append(b)
    assert len(seen) == len(closed)


def partitions(closed, d, s):
    """Number of s-partitions, straight from the definition, over all the subsets."""
    order, total = len(closed), 0
    masks = [sum(1 << b for b in c if b != a) for a, c in enumerate(closed)]
    for start in range(0, 1 << order, 1 << 20):
        part = np.arange(start, min(start + (1 << 20), 1 << order), dtype=np.uint32)
        for a, mask in enumerate(masks):
            inside = np.bitwise_count(part & np.uint32(mask))
            member = part >> np.uint32(a) & 1 == 1
            part = part[np.where(member, inside >= s, d - inside >= d - s)]
        total += int(((part != 0) & (part != (1 << order) - 1)).sum())
    return total


def period(word):
    n = len(word)
    return next(p for p in range(1, n + 1) if all(word[i] == word[(i + p) % n] for i in range(n)))


def follow(codes, x, m, theta):
    """The windows at x + 1 after the windows at x that follow the rule. Digit i of a code is the letter at place x + i."""
    ones = np.bitwise_count(codes) >= theta
    for e in range(m):
        if ARCS[m - 1][(x + e) % m] == e:
            keep = ones == (codes >> np.uint32(e) & 1 == 1)
            codes, ones = codes[keep], ones[keep]
    half = np.unique(codes >> np.uint32(1))
    return np.concatenate([half, half | np.uint32(1 << m - 1)])


def longest(m, theta):
    """Least length at which every word from a place 0 modulo m has broken the rule or has m equal consecutive letters."""
    codes, length = np.arange(1, (1 << m) - 1, dtype=np.uint32), m
    while len(codes):
        codes = follow(codes, length - m, m, theta)
        codes = codes[(codes != 0) & (codes != (1 << m) - 1)]
        length += 1
    return length


def returns(m, theta):
    """Whether a word that follows the rule can have m equal letters, then a different one, and later m equal letters."""
    full = (1 << m) - 1
    known = [np.zeros(0, dtype=np.uint32)] * m
    new = [np.array([1 << m - 1, full >> 1], dtype=np.uint32)] * m
    while any(map(len, new)):
        known = [np.union1d(a, b) for a, b in zip(known, new)]
        after = [follow(new[x - 1], x - 1, m, theta) for x in range(m)]
        if any(((c == 0) | (c == full)).any() for c in after):
            return True
        new = [np.setdiff1d(c, a) for a, c in zip(known, after)]
    return False


def words(k, n, theta):
    """The words of period n that follow the rule of Section 2."""
    numbers = np.arange(1 << n, dtype=np.uint32)
    for i in range(n):
        mask = np.uint32(sum(1 << (i + e) % n for e in range(-k, k + 1)))
        numbers = numbers[(np.bitwise_count(numbers & mask) >= theta) == (numbers >> np.uint32(i) & 1 == 1)]
    return [[int(w) >> i & 1 for i in range(n)] for w in numbers]


def proof_steps(word, k, theta):
    """The numbered formulas of Section 3 on one word that is not constant."""
    n = len(word)
    b = lambda i: word[i % n]
    window = lambda i: sum(b(j) for j in range(i - k, i + k + 1))
    top = 40 * (k + 1) ** 2 + 4 * n
    u = [i for i in range(n, top) if b(i) and not b(i - 1)]
    v = [next(i for i in range(x, x + n) if not b(i + 1)) for x in u]
    c = [0]
    for x, y in zip(u, v):
        c.append(c[-1] + y - x + 1)
    for x, y in zip(u, v):
        assert b(x + k) and not b(x - k - 1) and window(x) == theta
        assert not b(y + k + 1) and b(y - k) and window(y) == theta
    m = next(i for i in range(len(u)) if u[i] <= u[0] + k <= v[i])
    p = 2 * m + 1
    assert 1 <= 2 * m <= k
    diffs = set()
    for j in range(1, len(u) - max(p * m, 3 * m) - 2):
        assert u[j + m] <= u[j] + k <= v[j + m] <= v[j] + k < u[j + m + 1] - 1
        assert theta == c[j + 2 * m] - c[j] + u[j + m] + k - u[j + 2 * m] + 1
        assert theta == c[j + 2 * m + 1] - c[j] - v[j + m] + k + u[j]
        assert c[j + 3 * m + 1] - c[j + 2 * m + 1] == c[j + m] - c[j]
        assert u[j + p * m] - u[j] == sum(u[j + i * m + m] - u[j + i * m] for i in range(p))
        diffs.add(u[j + p * m] - u[j])
    assert len(diffs) == 1
    size = diffs.pop()
    assert 1 <= size <= p * k <= k * (k + 1) and all(b(i) == b(i + size) for i in range(n))


def section_3(ranges=((2, 17), (3, 17), (4, 17), (5, 17))):
    tried = 0
    for k, top in ranges:
        for n in range(2 * k + 1, top + 1):
            for theta in range(1, k + 1):
                found = words(k, n, theta)
                periods = {period(w) for w in found}
                assert max(periods) <= k * (k + 1)
                if all(gcd(n, p) == 1 for p in range(2, k * (k + 1) + 1)):
                    assert periods == {1}
                for w in found:
                    if len(set(w)) == 2:
                        proof_steps(w, k, theta)
                        tried += 1
    return tried


def cycles(k, theta):
    """The least periods of all the periodic words of the Proposition that are not constant: the graph of the words of
    2k letters, without the vertices that lie on no closed walk, is a union of disjoint cycles."""
    full, follow = (1 << 2 * k) - 1, {}
    for x in range(1 << 2 * k + 1):
        if (x.bit_count() >= theta) == bool(x >> k & 1):
            follow.setdefault(x & full, []).append(x >> 1)
    size = None
    while size != len(follow):
        size, reached = len(follow), {z for v in follow.values() for z in v}
        follow = {s: v for s, w in follow.items() if s in reached and (v := [z for z in w if z in follow])}
        follow = {s: v for s, w in follow.items() if (v := [z for z in w if z in follow])}
    assert all(len(v) == 1 for v in follow.values())
    left, out = set(follow) - {0, full}, set()
    while left:
        start = s = left.pop()
        count = 1
        while (s := follow[s][0]) != start:
            left.remove(s)
            count += 1
        out.add(count)
    assert all(n <= k * (k + 1) for n in out)
    return sorted(out)


def first_graphs():
    """The nine graphs of Section 2, from the definition."""
    for n, k, t, s in ((7, 2, 1, 1), (11, 2, 1, 1), (13, 2, 1, 1), (13, 3, 1, 1), (13, 3, 1, 2), (17, 3, 1, 2), (5, 1, 2, 1), (5, 1, 4, 3), (7, 1, 3, 2)):
        closed, d = blowup(n, k, t), t * (2 * k + 1) - 1
        graph(closed, d)
        assert partitions(closed, d, s) == partitions(closed, d, d - s) == 0
        for i in range(3):  # the rule of Section 2 against the definition, on random sets
            part = np.random.default_rng(i).integers(0, 2, len(closed))
            for x, near in enumerate(closed):
                own = sum(part[y] == part[x] for y in near) - 1
                assert (own >= (s if part[x] else d - s)) == (part[x] == (sum(part[y] for y in near) >= s + 1))
    assert partitions(blowup(12, 2, 1), 4, 2) > 0
    return True


def enlarged(d, order, t):
    """The graph of arcs with a clique of t vertices in place of each vertex."""
    return [{b * t + r for b in c for r in range(t)} for c in arcs(d, order) for _ in range(t)]


def second_graphs():
    """The graphs of Section 4."""
    for d in ARCS:
        for q in range(2, 8):
            for t in (1, 2, 3):
                graph(enlarged(d, q * (d + 1), t), t * (d + 1) - 1)
    for order in (16, 24):
        assert partitions(arcs(7, order), 7, 1) == partitions(arcs(7, order), 7, 2) == 0
    assert partitions(arcs(11, 24), 11, 4) == 0
    return partitions(arcs(7, 16), 7, 3) == 32


def searches():
    """The table of the finite search. No row has a word that comes back to m equal letters."""
    rows = [(m, theta) for m in THRESHOLDS for theta in THRESHOLDS[m]]
    with ThreadPoolExecutor(4) as pool:
        assert not any(pool.map(lambda row: returns(*row), rows))
        return dict(zip(rows, pool.map(lambda row: longest(*row), rows)))


def weights(k):
    """The numbers w_i of Section 5 for i from 0 to 2k."""
    return [1] + [2] * (k - 1) + [1] + [2] * k


def two_sizes(k, h, t):
    """The graph of Section 5: cliques of w_i t vertices around a cycle."""
    n = (2 * k + 1) * h
    cliques = [i for i in range(n) for _ in range(weights(k)[i % (2 * k + 1)] * t)]
    return [{b for b, j in enumerate(cliques) if min((i - j) % n, (j - i) % n) <= k} for i in cliques]


def third_graphs():
    """The graphs of Section 5."""
    for k in range(2, 9):
        for h in (2, 3):
            for t in (1, 2):
                graph(two_sizes(k, h, t), 4 * k * t - 1)
    small = two_sizes(2, 3, 1)
    for i in range(20):  # the rule of Section 5 against the definition, on random words
        word = np.random.default_rng(i).integers(0, 2, 15)
        part = [word[j] for j in range(15) for _ in range(weights(2)[j % 5])]
        place = [j for j in range(15) for _ in range(weights(2)[j % 5])]
        for x, near in enumerate(small):
            total = sum(weights(2)[j % 5] * word[j % 15] for j in range(place[x] - 2, place[x] + 3))
            assert sum(part[y] for y in near) == total
    return partitions(small, 7, 2) == partitions(two_sizes(3, 2, 1), 11, 4) == 0


def step(codes, x, k):
    """The windows of 2k+1 letters at x + 1 after those at x that follow the rule of Section 5 with threshold 2k-1. The
    bits of a code above the first 2k+1 do not change."""
    size, w = 2 * k + 1, weights(k)
    total = sum((codes >> e & 1) * w[(x + e) % size] for e in range(size))
    codes = codes[(total >= 2 * k - 1) == (codes >> k & 1 == 1)]
    half = (codes & (1 << size) - 1) >> 1 | codes >> size << size
    return np.unique(np.concatenate([half, half | 1 << size - 1]))


def moving(codes, k):
    """The windows that are not constant."""
    low = codes & (1 << 2 * k + 1) - 1
    return codes[(low != 0) & (low != (1 << 2 * k + 1) - 1)]


def weighted_search():
    """Lemma of Section 5: the length for k = 8, and the number of windows left for k = 7 after checking the two sets."""
    for k in (7, 8):  # part (iii)
        size, full = 2 * k + 1, (1 << 2 * k + 1) - 1
        known = [np.zeros(0, dtype=np.int64)] * size
        new = [np.array([1 << size - 1, full >> 1], dtype=np.int64)] * size
        while any(map(len, new)):
            known = [np.union1d(a, b) for a, b in zip(known, new)]
            after = [step(new[x - 1], (x - 1) % size, k) for x in range(size)]
            assert all(len(moving(c, k)) == len(c) for c in after)
            new = [np.setdiff1d(c, a) for a, c in zip(known, after)]
    codes, length = np.arange(1, (1 << 17) - 1, dtype=np.int64), 17
    while len(codes):
        codes, length = moving(step(codes, length - 17, 8), 8), length + 1
    left = np.arange(1, (1 << 15) - 1, dtype=np.int64)
    for x in range(75):
        left = moving(step(left, x, 7), 7)
    pairs = left | left << 15  # each window with the one where it started
    for x in range(15):
        pairs = moving(step(pairs, x, 7), 7)
    edges = [(int(c >> 15), int(c & (1 << 15) - 1)) for c in pairs]
    near = {int(c): [] for c in left}
    for a, b in edges:
        near[a].append(b)  # a KeyError here would be a window outside the ones that are left
        near[b].append(a)
    side = {}
    for first in near:
        todo = [] if first in side else [first]
        side.setdefault(first, 0)
        while todo:
            a = todo.pop()
            for b in near[a]:
                if b not in side:
                    side[b] = 1 - side[a]
                    todo.append(b)
    assert all(side[a] != side[b] for a, b in edges) and edges
    return length, len(left)


def covered(d, s):
    power = (d + 1) & -(d + 1)
    return 2 * min(s, d - s) < d + 1 - power


def second(d, s):
    """The second theorem."""
    return any((d + 1) % m == 0 and min(s, d - s) < (m // 2 - 1) * (d + 1) // m for m in (*PATTERNS, 28, 32))


def values():
    """The corollaries, the remarks after the theorems and the thresholds that the search has to cover."""
    for d in range(4, 2000):
        for s in range(1, d // 2 + 1):
            if d % 2 == 0:
                assert covered(d, s) == (2 * s != d)
            if d % 4 == 1:
                assert covered(d, s) == (abs(2 * s - d) != 1)
            if d <= 34:
                assert (abs(2 * s - d) >= 2) == (covered(d, s) or second(d, s))
            if d >= 16 and 9 * s < 4 * (d + 1):
                assert covered(d, s) or second(d, s)
    for m in PATTERNS:
        for t in range(1, 40):
            for s in range(1, (m // 2 - 1) * t):
                assert s // t + 1 in THRESHOLDS[m] or covered(m * t - 1, s)
    for t in range(1, 40):
        assert all(covered(28 * t - 1, s) for s in range(1, 12 * t))
        assert all(s // t + 1 == 13 for s in range(12 * t, 13 * t)) and all(s // t + 1 == 15 for s in range(14 * t, 15 * t))
    left = [(d, s) for d in range(4, 39) for s in range(1, d // 2 + 1) if d - 2 * s >= 2 and not covered(d, s) and not second(d, s)]
    return left == [(35, 16)]


def check(F):
    three, one, two = section_3() > 0, first_graphs() and values(), second_graphs()
    last = third_graphs() and weighted_search() == (232, 522)
    F.exactly(r"<\frac{d+1-2^a}2", r"\min(s,d-s)<\frac{d+1-2^a}2.", one)
    F.exactly(r"x\in A", r"x\in A\iff |N[x]\cap A|\ge s+1.", one)
    F.exactly(r"\iff S_i", r"b_i=1\iff S_i\ge\theta,", one)
    F.exactly(r"S_i=", r"S_i=\sum_{j=i-k}^{i+k}b_j,", one)
    F.exactly(r"b_{u+k}=1", r"b_{u+k}=1,\quad b_{u-k-1}=0,\quad S_u=\theta.", three)
    F.exactly(r"b_{v+k+1}=0", r"b_{v+k+1}=0,\quad b_{v-k}=1,\quad S_v=\theta.", three)
    F.exactly(r"u_{j+m}\le", r"u_{j+m}\le u_j+k\le v_{j+m}\le v_j+k<u_{j+m+1}-1.", three)
    F.exactly(r"\theta =c_{j+2m}-c_j", r"\theta&=c_{j+2m}-c_j+u_{j+m}+k-u_{j+2m}+1,", three)
    F.exactly(r"\theta =c_{j+2m+1}", r"\theta&=c_{j+2m+1}-c_j-v_{j+m}+k+u_j.", three)
    F.exactly(r"c_{j+3m+1}", r"c_{j+3m+1}-c_{j+2m+1}=c_{j+m}-c_j.", three)
    F.exactly(r"x_{j+pm}", r"x_{j+pm}-x_j=\sum_{i=0}^{p-1}\bigl(x_{j+im+m}-x_{j+im}\bigr).", three)
    F.exactly(r"(\frac m2-1)t", r"\min(s,d-s)<\Bigl(\frac m2-1\Bigr)t.", two)
    F.exactly("f(i)=", r"f(i)=\frac m2-1+c_i", two)
    F.exactly(r"(0\le i<m)", r"(0\le i<m).", two)
    F.exactly(r"\sum_{j\in J_i}", r"b_i=1\iff\sum_{j\in J_i}b_j\ge\theta,", two)
    F.exactly(r"\lfloor s/t", r"\theta=\lfloor s/t\rfloor+1.", two)
    F.exactly(r"\sum_{j=i-k}^{i+k}w_jb_j", r"b_i=1\iff\sum_{j=i-k}^{i+k}w_jb_j\ge\theta.", last)
    F.table(1, "c", lambda f: PATTERNS[int(f["m"])] == str(f["c"]))
    found = searches()
    F.table(2, r"\theta", lambda f: int(f[r"\theta"]) in THRESHOLDS[int(f["m"])])
    F.table(2, "L", lambda f: found[int(f["m"]), int(f[r"\theta"])] == f["L"])
    lengths = {(k, th): cycles(k, th) for k in range(1, 7) for th in range(1, k + 1)}
    assert all((lengths[k, th] != []) == (th >= 3) for k, th in lengths)
    F.table(3, "k", lambda f: f["k"] in range(3, 7))
    F.table(3, r"\theta", lambda f: 3 <= f[r"\theta"] <= f["k"])
    F.table(3, "k(k+1)", lambda f: f["k(k+1)"] == f["k"] * (f["k"] + 1))
    F.table(3, "D", lambda f: str(f["D"]) == ",".join(map(str, lengths[f["k"], f[r"\theta"]])))
    F.limit(34)
    for value in (16, 24, 32, 17):
        F.number(value, "the small graphs and words of Section 6")
    if last:
        for value in (215, 232, 75, 522, 90, 30):
            F.number(value, "the search of Section 5")


def main():
    print("words of Section 3 checked:", section_3())
    assert first_graphs() and values() and second_graphs() and third_graphs()
    for k in range(3, 7):
        print("k =", k, "periods", {theta: cycles(k, theta) for theta in range(3, k + 1)})
    for (m, theta), length in searches().items():
        print("m =", m, "theta =", theta, "L =", length)
    print("Section 5: L = %d for k = 8, and %d windows in two sets for k = 7" % weighted_search())
    print("all checks passed")


if __name__ == "__main__":
    main()
