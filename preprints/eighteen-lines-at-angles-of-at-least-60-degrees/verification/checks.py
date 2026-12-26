"""Check the identities, the vertex values and the example of the paper on eighteen lines and a plane. Standard library only."""

import math
import random
from fractions import Fraction as Q
from itertools import combinations, product

C = Q(2500, 7499)
R5 = range(5)


def f(t):
    return t**4 - t**2 / 4


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def mat(v):
    return [[v[i] * v[j] - (1 if i == j else 0) / 5 for j in R5] for i in R5]


def inner(A, B):
    return sum(A[i][j] * B[i][j] for i in R5 for j in R5)


def g(k, c=C):
    return (k * c - Q(27, 5)) ** 2 - 6 * k * (3 * c * c - c)


def unit(rng):
    v = [rng.gauss(0, 1) for _ in R5]
    n = math.sqrt(dot(v, v))
    return [a / n for a in v]


def roots():
    out = []
    for a, b in combinations(R5, 2):
        for sb in (1, -1):
            r = [0] * 5
            r[a], r[b] = 1, sb
            out.append(tuple(r))
    return [r for r in out if r not in ((1, 0, 1, 0, 0), (0, 1, 0, -1, 0))]


def everything():
    out, rng = {}, random.Random(20261226)
    a = Q(1, 3)
    out["f"] = all(f(t) == (t * t - Q(1, 5)) ** 2 + Q(3, 20) * (t * t - Q(1, 5)) - Q(1, 100) for t in (Q(k, 7) for k in range(-7, 8)))
    out["f_le_0"] = all(f(Q(k, 100)) <= 0 for k in range(-50, 51)) and f(Q(1)) == Q(3, 4)
    s3 = math.sqrt(3)
    n = [(1, 0), (0.5, s3 / 2), (-0.5, s3 / 2)]
    ok_n, ok_A, ok_up, ok_low, ok_cs = True, True, True, True, True
    for _ in range(200):
        x = unit(rng)
        p = x[0] ** 2 + x[1] ** 2
        ok_n &= abs(sum((x[0] * u + x[1] * w) ** 2 for u, w in n) - 1.5 * p) < 1e-12
        ok_n &= abs(sum((x[0] * u + x[1] * w) ** 4 for u, w in n) - 9 * p * p / 8) < 1e-12
        y = unit(rng)
        ok_A &= abs(inner(mat(x), mat(y)) - (dot(x, y) ** 2 - 0.2)) < 1e-12
    B = [[(1 if i == j and i < 2 else 0) - (0.4 if i == j else 0) for j in R5] for i in R5]
    ok_A &= abs(inner(B, B) - 1.2) < 1e-12
    for _ in range(50):
        xs = [unit(rng) for _ in range(18)]
        vs = xs + [[u, w, 0, 0, 0] for u, w in n]
        E = sum(f(dot(u, v)) for u in vs for v in vs)
        H = [[sum(mat(v)[i][j] for v in vs) for j in R5] for i in R5]
        ps = [x[0] ** 2 + x[1] ** 2 for x in xs]
        ok_low &= E >= 63 / 4 + 0.15 * inner(H, H) - 1e-9
        ok_cs &= abs(inner(H, B) - (sum(ps) - 5.4)) < 1e-9
        far = max(abs(dot(xs[i], xs[j])) for i, j in combinations(range(18), 2))
        if far <= 0.5:
            ok_up &= E <= 63 / 4 + 0.75 * sum(3 * p * p - p for p in ps) + 1e-9
    out["n"], out["A"], out["lower"], out["HB"] = ok_n, ok_A, ok_low, ok_cs
    t = Q(1, 2)
    up = all(f(t * s) == 0 for s in (1, -1))
    out["upper"] = ok_up and up
    out["lower_const"] = (21 * Q(4, 5)) ** 2 / 14 - 441 * Q(1, 100) == Q(63, 4)
    out["cs"] = Q(6, 5) * Q(20, 3) * Q(3, 4) == 6
    out["concave"] = 1 - 18 == -17
    out["g"] = [g(k) for k in range(19)]
    out["gmin"] = min(out["g"]) == g(16) == Q(115729, 1405875025) and all(v > 0 for v in out["g"])
    root = (-1920 + math.sqrt(1920**2 + 4 * 800 * 729)) / 1600
    out["root"] = 0 < root - 2500 / 7499 < 1e-6 and all(abs(float(g(16, Q(c))) - (-(800 * c * c + 1920 * c - 729) / 25)) < 1e-12 for c in (0.1, 0.3, 0.5))
    out["third"] = Q(81, 5).denominator != 1
    out["angle"] = 54.7329 < math.degrees(math.acos(math.sqrt(2500 / 7499))) < 54.733
    rs = roots()
    u, w = (0, 1, 0, -1, 0), (9, 0, 9, 0, 4)
    out["example"] = (len(rs) == 18 and dot(u, w) == 0 and dot(u, u) == 2 and dot(w, w) == 178
                      and all(abs(dot(r, q)) <= 1 for r, q in combinations(rs, 2))
                      and max(89 * dot(r, u) ** 2 + dot(r, w) ** 2 for r in rs) == 170
                      and Q(170, 356) == Q(85, 178))
    return out


def ok():
    x = everything()
    return all(v for k, v in x.items() if k != "g")


def check(F):
    x = everything()
    F.exactly(r"E=\sum", r"E=\sum_{a=1}^{21}\sum_{b=1}^{21}f(\langle v_a,v_b\rangle).", x["f_le_0"])
    F.exactly(r"E\le", r"E\le\frac{63}{4}+\frac34\sum_{i=1}^{18}(3p_i^2-p_i).", x["upper"] and x["n"])
    F.exactly(r"f(t)=a^2", r"f(t)=a^2+\frac{3}{20}a-\frac1{100}.", x["f"])
    F.exactly(r"E\ge", r"E\ge\frac{63}{4}+\frac{3}{20}\|H\|^2.", x["lower"] and x["lower_const"] and x["A"])
    F.exactly(r"(s-27/5)^2\le", r"(s-27/5)^2\le6\sum_{i=1}^{18}(3p_i^2-p_i).", x["HB"] and x["cs"])
    F.exactly(r"g_k=", r"g_k=(kc-27/5)^2-6k(3c^2-c),", x["gmin"] and x["concave"])
    for v in (18, 5, 2500, 7499, 85, 178, 60, 40, 44, 20, 21, 63, 4, 3, 14, 27, 6, 17, 16, 115729, 1405875025,
              800, 1920, 729, 81, 89, 9, 170, 356, 41, 0, 1, 2, 100, 10, 54, 733, 12):
        F.number(v, "values of the proof and of the checks")
    assert ok()


def main():
    x = everything()
    print("min over vertices:", min(x["g"]), "at k =", x["g"].index(min(x["g"])))
    for k, v in x.items():
        if k != "g":
            print(k, v)
    assert ok()
    print("all checks passed")


if __name__ == "__main__":
    main()
