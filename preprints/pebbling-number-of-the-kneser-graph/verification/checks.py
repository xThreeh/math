"""Check the weight function for K(9,4) and the lemmas of the paper. Standard library and numpy."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product

import numpy as np

POINTS = frozenset(range(9))
ROOT = frozenset(range(4))
VERTICES = [frozenset(v) for v in combinations(range(9), 4)]
U = frozenset({5, 6, 7, 8})
PAIRS = list(combinations(range(4), 2))
MU = {(0, 1): 5, (2, 3): 5, (0, 2): 6, (1, 3): 6, (0, 3): 7, (1, 2): 7}


def b(i):
    return frozenset(range(5)) - {i}


def c(i, x):
    return (U - {x}) | {i}


def other(P):
    return tuple(i for i in range(4) if i not in P)


def adjacent(v, w):
    return not v & w


def core():
    """Weights of the 23 core vertices."""
    w = {U: 80}
    w.update({b(i): 40 for i in range(4)})
    w.update({c(i, x): 20 for i in range(4) for x in (5, 6, 7)})
    w.update({frozenset(P) | {4, MU[P]}: 14 for P in PAIRS})
    assert len(w) == 23
    return w


def hung():
    """The 58 other vertices of the support: (vertex, weight, the vertex it hangs from)."""
    out = [(c(i, 8), 20, b(i)) for i in range(4)]
    for P in PAIRS:
        R = other(P)
        for x in range(5, 9):
            if x != MU[P]:
                out.append((frozenset(P) | {4, x}, 10, c(R[0], x)))
    for P in PAIRS:
        R = other(P)
        for Q in combinations(range(5, 9), 2):
            v = frozenset(P) | frozenset(Q)
            if MU[P] in Q:
                x = next(x for x in range(5, 9) if x not in Q)
                out.append((v, 5, frozenset(R) | {4, x}))
            else:
                out.append((v, 7, frozenset(R) | {4, MU[P]}))
    return out


def weights():
    """The whole weight function. Every hung vertex has at most half the weight of its support."""
    w = core()
    for v, x, p in hung():
        assert v not in w and adjacent(v, p) and 2 * x <= w[p]
        w[v] = x
    assert len(w) == 81 and sum(w.values()) == 1040
    return w


def layers():
    """Vertices by distance to the root, found by a search."""
    out, seen = [{ROOT}], {ROOT}
    while out[-1]:
        out.append({v for v in VERTICES if v not in seen and any(adjacent(v, a) for a in out[-1])})
        seen |= out[-1]
    return out[:-1]


def averages():
    w = weights()
    return [(len(L), sum(w.get(v, 0) for v in L), Fraction(sum(w.get(v, 0) for v in L), len(L))) for L in layers()[1:]]


def bound():
    m = min(a for _, _, a in averages())
    return int(sum(weights().values()) / m) + 1


def branches():
    """For each branch, the three raised vertices next to it and the c-vertex between them."""
    raised = [frozenset(P) | {4, MU[P]} for P in PAIRS]
    out = []
    for i in range(4):
        near = {}
        for k, y in enumerate(raised):
            for x in (5, 6, 7):
                if adjacent(y, c(i, x)):
                    near[x] = near.get(x, ()) + (k,)
        assert all(len(near[x]) == 1 for x in (5, 6, 7))
        out.append([near[x][0] for x in (5, 6, 7)])
    assert Counter(k for near in out for k in near) == Counter({k: 2 for k in range(6)})
    return out


def least(state, need):
    """Minimal numbers of pairs on the three raised vertices that give `need` pebbles on b."""
    ok = [a for a in product(range(2 * need + 1), repeat=3)
          if state[0] + sum((p + x) // 2 for p, x in zip(a, state[1:])) >= need]
    return [a for a in ok if not any(z != a and all(s <= t for s, t in zip(z, a)) for z in ok)]


def symmetries():
    """The permutations of {0,1,2,3}, with the permutation of {5,6,7} that keeps the raised vertices."""
    out = []
    for g in permutations(range(4)):
        h = {MU[P]: MU[tuple(sorted(g[i] for i in P))] for P in PAIRS}
        out.append((g, h))
    return out


SYMMETRIES = symmetries()
TOP = 15


def image(S, symmetry):
    """Move the pebbles on b_i and c_{i,x} by a symmetry."""
    g, h = symmetry
    out = [None] * 4
    for i in range(4):
        row = [S[i][0], 0, 0, 0]
        for x in (5, 6, 7):
            row[h[x] - 4] = S[i][x - 4]
        out[g[i]] = tuple(row)
    return tuple(out)


def reaches(moves, full, ones):
    """Whether two pebbles can be brought to u from these pairs on the raised vertices, with one pebble
    on b_i for i in full and one on each c_{i,x} in ones. All ways to share the pairs are tried."""
    raised, near = [PAIRS[k] for k in range(6)], branches()
    ways = [[(j, moves.get(P, 0) - j) for j in range(moves.get(P, 0) + 1)] for P in raised]
    for way in product(*ways):
        up = 0
        for i in range(4):
            on = int(i in full)
            for x in (5, 6, 7):
                k = near[i][x - 5]
                on += (way[k][other(PAIRS[k]).index(i)] + int((i, x) in ones)) // 2
            up += on // 2
        if up >= 2:
            return True
    return False


def core_maximum():
    """Largest 28h + W over all configurations with u empty, at most one pebble on each b and c,
    any number of pairs on the raised vertices, and no way to bring two pebbles to u."""
    near = branches()
    states = list(product((0, 1), repeat=4))
    two, four = {s: least(s, 2) for s in states}, {s: least(s, 4) for s in states}

    def place(i, a):
        v = [0] * 6
        for k, x in zip(near[i], a):
            v[k] = x
        return tuple(v)

    A = [{s: [place(i, a) for a in two[s]] for s in states} for i in range(4)]
    B = [{s: [place(i, a) for a in four[s]] for s in states} for i in range(4)]
    pairs = {(i, j, s, t): {tuple(x + y for x, y in zip(p, q)) for p in A[i][s] for q in A[j][t]}
             for i, j in combinations(range(4), 2) for s in states for t in states}
    vectors = np.array(list(product(range(9), repeat=6)), dtype=np.int8)
    vectors = vectors[vectors.sum(axis=1) <= TOP]
    h = vectors.sum(axis=1)
    masks, best, count = {}, 0, 0
    for S in product(states, repeat=4):
        if any(image(S, g) < S for g in SYMMETRIES):
            continue
        bad = set().union(*(B[i][S[i]] for i in range(4)),
                          *(pairs[i, j, S[i], S[j]] for i, j in combinations(range(4), 2)))
        solved = np.zeros(len(vectors), dtype=bool)
        for z in bad:
            if z not in masks:
                masks[z] = (vectors >= np.array(z)).all(axis=1)
            solved |= masks[z]
        assert solved[h == TOP].all()
        if not solved.all():
            W = sum(40 * s[0] + 20 * sum(s[1:]) for s in S)
            left = h[~solved]
            count += len(left)
            best = max(best, 28 * int(left.max()) + W)
    return best, count


@cache
def steps():
    """The inequalities of the proof of Lemma 2, over all the values they can take."""
    small = list(product((0, 1), repeat=4))
    for s in small:
        for p in product(range(9), repeat=3):
            if s[0] + sum((a + x) // 2 for a, x in zip(p, s[1:])) <= 1:
                assert 20 * sum(p) + 40 * s[0] + 20 * sum(s[1:]) <= 100
    near = branches()
    for v in product(range(7), repeat=6):
        h = sum(v)
        if h > 6:
            continue
        q = [sum(v[k] for k in near[i]) for i in range(4)]
        assert sum(q) == 2 * h and max(q) <= h
        for k in range(1, min(h, 4) + 1):
            assert sum(min(a, k - 1) for a in q) >= 2 * (k - 1)
            assert 3 * h >= 5 * k or 28 * h + 440 - 40 * k <= [428, 444, 432, 448][k - 1]
    assert [max(h for h in range(k, 9) if 3 * h < 5 * k) for k in range(1, 5)] == [1, 3, 4, 6]
    assert all(28 * h <= 40 * h - 20 * k for k in range(1, 5) for h in range(9) if 3 * h >= 5 * k)
    assert all(n <= 2 * (n // 2) + 1 for n in range(100))
    return True


def rows():
    """The rows of Table 1: the class of a vertex, its distance to the root, how many there are, and the weight."""
    w, L = weights(), layers()
    dist = {v: d for d, layer in enumerate(L) for v in layer}
    kinds = {"u": [U], "b_i": [b(i) for i in range(4)],
             "c_{i,x}": [c(i, x) for i in range(4) for x in range(5, 9)]}
    A = {(P, x): frozenset(P) | {4, x} for P in PAIRS for x in range(5, 9)}
    D = {(P, Q): frozenset(P) | frozenset(Q) for P in PAIRS for Q in combinations(range(5, 9), 2)}
    kinds[r"a_{P,x}, x=\mu(P)"] = [v for (P, x), v in A.items() if x == MU[P]]
    kinds[r"a_{P,x}, x\ne\mu(P)"] = [v for (P, x), v in A.items() if x != MU[P]]
    kinds[r"d_{P,Q}, \mu(P)\notin Q"] = [v for (P, Q), v in D.items() if MU[P] not in Q]
    kinds[r"d_{P,Q}, \mu(P)\in Q"] = [v for (P, Q), v in D.items() if MU[P] in Q]
    out = []
    for name, vs in kinds.items():
        ds, ws = {dist[v] for v in vs}, {w[v] for v in vs}
        assert len(ds) == len(ws) == 1 and len(set(vs)) == len(vs)
        out.append((name, ds.pop(), len(vs), ws.pop()))
    assert sum(r[2] for r in out) == 81
    return out


@cache
def everything():
    assert adjacent(ROOT, U) and all(adjacent(U, b(i)) for i in range(4))
    assert all(adjacent(b(i), c(i, x)) for i in range(4) for x in range(5, 9))
    table = rows()
    assert [n * x for _, _, n, x in table] == [80, 160, 320, 84, 180, 126, 90]
    assert [(n, t) for n, t, _ in averages()] == [(5, 80), (20, 160), (40, 320), (60, 480)]
    assert [m for _, _, m in averages()] == [16, 8, 8, 8]
    assert bound() == 131 and len(VERTICES) == 126 and len(hung()) == 58
    best, count = core_maximum()
    assert best == 476 and steps()
    assert 28 * 7 + 2 * 40 + 10 * 20 == 476 and not reaches({(2, 3): 7}, (2, 3), [(0, 6), (0, 7), (1, 6), (1, 7)]
                                                           + [(i, x) for i in (2, 3) for x in (5, 6, 7)])
    return table, best, count


def check(F):
    table, best, _ = everything()
    ok = best <= 480 and steps()
    names = {frozenset(map(int, "5678")): U, frozenset(map(int, "0234")): b(1), frozenset(map(int, "1568")): c(1, 7)}
    sets = all(v == x for v, x in names.items())
    F.exactly("u=5678", r"u=5678,", sets)
    F.exactly("b_i=", r"b_i=\{0,1,2,3,4\}\setminus\{i\},", sets and adjacent(U, b(0)))
    F.exactly("c_{i,x}=", r"c_{i,x}=\{i\}\cup\{5,6,7,8\}\setminus\{x\},", sets)
    F.exactly("a_{P,x}=", r"a_{P,x}=P\cup\{4,x\},", ok)
    F.exactly("d_{P,Q}=", r"d_{P,Q}=P\cup Q.", ok)
    F.exactly("80+160", r"80+160+320+84+180+126+90=1040.", sum(n * x for _, _, n, x in table) == 1040)
    F.exactly("h=", r"h=\sum_P\Bigl\lfloor\frac{C(a_P)}2\Bigr\rfloor,", ok)
    F.exactly("28h+W", r"28h+W\le480.", ok)
    F.exactly("q_i=", r"q_i=\sum_{P\not\ni i}\Bigl\lfloor\frac{C(a_P)}2\Bigr\rfloor,", ok)
    F.exactly("B_i=", r"B_i=40C(b_i)+20\sum_{x\le7}C(c_{i,x}).", ok)
    F.exactly(r"\sum_iq_i", r"\sum_iq_i=2h,", ok)
    F.exactly(r"q_i\le h", r"q_i\le h,", ok)
    F.exactly("W=80C(u)", r"W=80C(u)+\sum_iB_i.", ok)
    F.exactly("20j+B_i", r"20j+B_i\le100.", ok)
    F.exactly(r"+C(c_{i,x})}2", r"C(b_i)+\sum_{x\le7}\Bigl\lfloor\frac{p_x+C(c_{i,x})}2\Bigr\rfloor\le1.", ok)
    F.exactly("400+80C(u)", r"40h+W\le400+80C(u).", ok)
    F.exactly("480+20k", r"40h+W\le480+20k.", ok)
    F.exactly(r"\sum_i\min", r"\sum_i\min(q_i,k-1)\ge2(k-1).", ok)
    F.exactly("w'(C)+tC(v)", r"w'(C)+tC(v)\le w'(C')+t\le M+t.", ok)
    F.exactly("w(C)", r"w(C)\le564+80+180+126+90=1040.", 480 + 6 * 14 == 564 and 564 + sum(x for _, x, _ in hung()) == 1040)
    mean = [m for _, _, m in averages()]
    F.exactly(r"\overline w(v)", r"\overline w(v)=\begin{cases}16&\text{at distance }1,", mean[0] == 16)
    F.exactly(r"\end{cases}", r"8&\text{at distances }2,3,4.\end{cases}", mean[1:] == [8, 8, 8])
    lines = iter(table), iter(table)
    F.table(1, r"\head{\text{number}}", lambda f: f[r"\head{\text{number}}"] == next(lines[0])[2])
    F.table(1, "w", lambda f: f["w"] == next(lines[1])[3])
    sizes = [len(L) for L in layers()[1:]]
    totals = [sum(n * m for n, m in zip(sizes, ws)) for ws in ((16, 8, 8, 7), (16, 7, 7, 7))]
    assert totals == [980, 920] and [t // 7 + 1 for t in totals] == [141, 132]
    assert sum(core().values()) == 564 and sum(weights().values()) == 1040
    F.exactly("2(1-C(b_i))", r"j+\sum_{x\le7}C(c_{i,x})\le2(1-C(b_i))+3,", ok)
    for value in (*totals, 920 // 7, 476):
        F.number(value, "the totals of Section 4 and the maximum of Section 5")
    F.number(1040, "the total weight")
    F.number(123, "the root, written as 0123")
    F.number(5678, "the vertex u")


def main():
    table, best, count = everything()
    for row in table:
        print(*row, sep="   ")
    print("total weight", sum(weights().values()), "bound", bound())
    print("core configurations", count, "maximum of 28h+W", best)
    print("all checks passed")


if __name__ == "__main__":
    main()
