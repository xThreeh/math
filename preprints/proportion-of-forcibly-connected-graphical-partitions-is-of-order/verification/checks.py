"""The combinatorial steps of the paper on all the small cases, and the size of the constants. It uses only Python.

    python checks.py          about a minute
"""
import math
import sys
from functools import lru_cache


def parts(n, top=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, top or n), 0, -1):
        for rest in parts(n - a, a):
            yield (a, *rest)


def erdos_gallai(d):
    return sum(d) % 2 == 0 and all(sum(d[:i]) <= i * (i - 1) + sum(min(i, x) for x in d[i:]) for i in range(1, len(d) + 1))


def walk(d):
    """The side of the Durfee square and the multiplicities m and g."""
    side = sum(1 for i, x in enumerate(d, 1) if x >= i)
    column = [sum(1 for x in d if x >= k) for k in range(1, d[0] + 1)]
    m = [0] + [d[side:].count(k) for k in range(1, side + 1)]
    g = [0] + [column[side:].count(k) for k in range(1, side + 1)]
    return side, m, g


def back(side, m, g):
    rows = [side + sum(g[k] for k in range(i, side + 1)) for i in range(1, side + 1)]
    return tuple(rows + [k for k in range(side, 0, -1) for _ in range(m[k])])


def values(side, m, g):
    return [sum(min(i, k) * (m[k] - g[k]) for k in range(1, side + 1)) for i in range(1, side + 1)]


def slack(d):
    return min(v - i for i, v in enumerate(values(*walk(d)), 1))


@lru_cache(None)
def graphical(n):
    return [d for d in parts(2 * n) if slack(d) >= 0]


def forced(d):
    """No division of the parts into two nonempty graphical partitions."""
    n = len(d)
    for mask in range(1, 1 << (n - 1)):  # the first part stays in the second one
        one = tuple(d[i + 1] for i in range(n - 1) if mask >> i & 1)
        if sum(one) % 2 == 0 and erdos_gallai(one) and erdos_gallai(tuple(d[i] for i in range(n) if i == 0 or not mask >> (i - 1) & 1)):
            return False
    return True


def unions(n):
    """The graphical partitions of 2n that are a union of two."""
    return {tuple(sorted(a + b, reverse=True)) for i in range(1, n // 2 + 1) for a in graphical(i) for b in graphical(n - i)}


def tight_with(n, j):
    """The tight partitions of 2n with largest part n - j."""
    return [(n - j, *rest) for rest in parts(n + j, n - j) if 0 <= slack((n - j, *rest)) <= 1]


def steps(top=13):
    """Sections 2 to 4, for 2 <= n <= top. It returns the pairs A(n), F(n)."""
    counts = {1: (1, 1)}
    for n in range(2, top + 1):
        every, good = list(parts(2 * n)), graphical(n)
        assert good == [d for d in every if erdos_gallai(d)]
        assert all(back(*walk(d)) == d and sum(d) == walk(d)[0] ** 2 + sum(k * (a + b) for k, (a, b) in enumerate(zip(*walk(d)[1:]))) for d in every)
        free = set(good) - unions(n)
        if n <= 7:
            assert free == {d for d in good if forced(d)}
        for d in good:
            assert not (slack(d) <= 1 and d not in free) and not (d in free and d.count(1) >= 2 and slack(d) > 1)
        counts[n] = len(good), len(free)
        zero = [d for d in good if min(walk(d)[1][1], walk(d)[2][1]) == 0]
        assert len(zero) == counts[n][0] - counts[n - 1][0] >= counts[n][1]
        seen = set()
        for d in zero:
            side, m, g = walk(d)
            for j in range(2, side + 1):
                if min(m[j], g[j]):
                    a, b = m[:], g[:]
                    a[j] -= 1
                    b[j] -= 1
                    a[1] += j
                    b[1] += j
                    e = back(side, a, b)
                    assert e not in seen and sum(e) == 2 * n and slack(e) == slack(d)
                    seen.add(e)
        dropped = {}
        for d in good:
            side, m, g = walk(d)
            a = slack(d) // 2
            if m[1] >= a:
                e = back(side, [0, m[1] - a, *m[2:]], [0, g[1] + a, *g[2:]])
                assert sum(e) == 2 * n and slack(e) in (0, 1) and (a, e) not in dropped
                dropped[a, e] = d
        for t in range(4):
            assert sum(1 for a, _ in dropped if a <= t) <= (t + 1) * counts[n][1]
    return counts


def flip(top=11):
    """The exchange by blocks, on all the partitions of 2n with n <= top."""
    done = 0
    for n in range(4, top + 1):
        for d in parts(2 * n):
            side, m, g = walk(d)
            v = values(side, m, g)
            for size in range(1, side + 1):
                if any(v[i - 1] < i for i in range(size, side + 1)):
                    continue
                weight = sum(k * (m[k] + g[k]) for k in range(1, size + 1))
                for s in (1, 2, 3):
                    q = max(1, -(-3 * weight // (2 * s)))
                    blocks = {}
                    for k in range(1, size + 1):
                        e = k.bit_length() - 1
                        blocks.setdefault((e, s * k // 2 ** e), []).append(k)
                    assert len(blocks) <= s * (1 + math.log2(size))
                    a, b = m[:], g[:]
                    for block in blocks.values():
                        if sum(m[k] - g[k] for k in block) < 0:
                            for k in block:
                                a[k], b[k] = b[k], a[k]
                    assert all(x >= i - 3 * weight / s - 1e-9 for i, x in enumerate(values(side, a, b), 1))
                    a[1] += 2 * q
                    assert slack(back(side, a, b)) >= 0
                    done += 1
    return done


def uniform():
    """The bound for the parts at most j, with the constant of the proof."""
    for j in (4, 5):
        for size in (j ** 3, 3 * j ** 3):
            low, high = [1] + [0] * size, [1] + [0] * size
            for k in range(1, 2 * j + 1):
                way = low if k <= j else high
                for u in range(k, size + 1):
                    way[u] += way[u - k]
            every = [low[u] * high[size - u] for u in range(size + 1)]
            for delta in range(j ** 3 // 2, size // 2 + 1, 7):
                far = sum(x for u, x in enumerate(every) if abs(2 * u - size) >= 2 * delta)
                assert far <= (size + 1) / size * 4 * j ** 2 * math.exp(6 - (j - 1) * 36 * delta ** 2 / (49 * size ** 2)) * sum(every)


def moment():
    for a in (.01, .1, .5):
        for k in (1, 3, 10):
            for b in (.05, .2, .5):
                y, t = math.exp(-a * k), b * a * k
                left = (1 - y) ** 2 / ((1 - y * math.exp(t)) * (1 - y * math.exp(-t)))
                right = 1 / (1 - (math.sinh(t / 2) / math.sinh(a * k / 2)) ** 2)
                if not (math.isclose(left, right, rel_tol=1e-9) and right <= 1 / (1 - b * b) + 1e-12 and 1 / (1 - b * b) <= math.exp(2 * b * b)):
                    return False
    return True


def lists(counts):
    """The end of the two lists."""
    for k in range(3, 9):
        for j in range(k // 2 + 1):
            n = k * (k - 1) // 2 - j
            if n > 13:
                continue
            free = set(graphical(n)) - unions(n)
            assert sum(1 for d in free if len(d) == k) == (counts[j][0] if j else 1)
    for n in range(3, 13):
        free = set(graphical(n)) - unions(n)
        row = [sum(1 for d in free if d[0] == n - j) for j in range(n // 3 + 1)]
        assert row == [len(tight_with(n, j)) for j in range(n // 3 + 1)] == STABLE[:len(row)]


STABLE = [1, 2, 5, 12, 22, 44, 78, 140, 231, 396]


def main():
    counts = steps()
    print("sections 2 to 4 hold for n <= 13; A and F:", counts)
    print("the exchange by blocks holds in", flip(), "cases")
    uniform()
    assert moment() and identities() and sizes(counts)
    lists(counts)
    for j in range(8):
        assert len(tight_with(3 * j or 3, j)) == len(tight_with((3 * j or 3) + 1, j)) == STABLE[j]
    assert [len(tight_with(3 * j, j)) for j in (8, 9)] == STABLE[8:]
    print("the end of the two lists agrees, with the common values", STABLE)
    print("F(n) sqrt(n) / A(n):", {n: round(f * math.sqrt(n) / a, 3) for n, (a, f) in counts.items()})


def identities(top=9):
    """The identities between V, T and the sums of the last part of section 4."""
    for n in range(2, top + 1):
        for d in parts(2 * n):
            side, m, g = walk(d)
            v, t = values(side, m, g), [sum(k * (m[k] - g[k]) for k in range(1, j + 1)) for j in range(side + 1)]
            for i in range(1, side + 1):
                if v[i - 1] - i != i * (i - 1) + sum(min(i, x) for x in d[i:]) - sum(d[:i]):
                    return False
            if not math.isclose(v[0], t[side] / side + sum(t[j] / (j * (j + 1)) for j in range(1, side)), abs_tol=1e-9):
                return False
            for j in range(1, side // 2 + 1):
                rows, columns = ([sum(k * w[k] for k in range(1, u + 1)) for u in (j, 2 * j)] for w in (m, g))
                if 2 * rows[0] - rows[1] - (2 * columns[0] - columns[1]) != 2 * t[j] - t[2 * j]:
                    return False
    return all(4 * a * b * (a + b) ** 2 == (a + b) ** 2 * ((a + b) ** 2 - (a - b) ** 2) for a in range(1, 9) for b in range(1, 9))


def sizes(counts):
    """The growth of A(n) in the range computed; the constants of the paper are not explicit."""
    return all(0 < math.sqrt(n) * (1 - counts[n - 1][0] / counts[n][0]) < math.pi / math.sqrt(3) for n in range(3, max(counts) + 1))


FORMULAS = [
    (r"""V_i=\sum_{k=1}^{D}\min(i,k) \xi_k ,""", "walks"),
    (r"""1\le i\le D .""", "walks"),
    (r"""V_i-i=i(i-1)+\sum_{l>i}\min(i,\lambda_l)-\sum_{l\le i}\lambda_l .""", "walks"),
    (r"""A(n)-A(n-1)\le(\frac4L+Cn^{5/4}e^{-c\sqrt n})A(n)\le\frac{C}{\sqrt n}A(n)""", "sizes"),
    (r"""A(n+a)\le e^{Ca/\sqrt n}A(n), A(n-a)\le Ce^{-ca/\sqrt n}A(n).""", "sizes"),
    (r"""\#\{\lambda: a\le T, m_1\ge a\}\le(T+1)F(n).""", "walks"),
    (r"""\mathbb E e^{\beta\alpha k\xi_k} =\frac{(1-y)^2}{(1-ye^{\beta\alpha k})(1-ye^{-\beta\alpha k})} =(1-\frac{\sinh^2(\beta\alpha k/2)}{\sinh^2(\alpha k/2)})^{-1}\le\frac1{1-\beta^2}\le e^{2\beta^2},""", "averages"),
    (r"""4XY=(X+Y)^2(1-\frac{(X-Y)^2}{(X+Y)^2}).""", "averages"),
    (r"""\frac{M+1}{M} 4j^2e^6\exp(-(j-1)\frac{36 \delta^2}{49 M^2}).""", "parts_"),
    (r"""\sum_{k\in B}w(k) \xi'_k\ge-\frac1s\sum_{k\in B}k |\xi_k| .""", "walks"),
    (r"""V'_i\ge\frac iL V'_L-\frac Ws\ge i-\frac{3W}s\ge i-2q .""", "walks"),
    (r"""(M_j-\frac M2)-(G_j-\frac G2)=T_j-\frac{T_{2j}}2>0.08 h_j,""", "walks"),
    (r"""Cj^2\exp(-\frac{cj^{3/4}}{\log^2j}) |Q|""", "parts_"),
    (r"""|Q|\le2^{s(2+\log_2j)}A(n+q)\le\exp(C\sqrt j\log j) A(n).""", "walks"),
    (r"""T_j=T_J-\sum_{j<k\le J}k\xi_k\le h_J+R\sqrt n .""", "walks"),
    (r"""V_1=\sum_{k=1}^{D}\xi_k=\frac{T_D}D+\sum_{j<D}\frac{T_j}{j(j+1)}\le C_0\sqrt n,""", "walks"),
]


def check(F):
    """An inequality with constants that are not explicit is tested through the finite statements that prove it."""
    counts = steps()
    uniform()
    good = {"walks": identities() and flip() > 0, "sizes": sizes(counts), "averages": moment(), "parts_": identities()}
    for text, kind in FORMULAS:
        F.exactly(text, text, good[kind])
    for value in STABLE:
        F.number(value, "tight_with(3 * j, j)")


if __name__ == "__main__":
    sys.exit(main())
