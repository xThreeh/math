"""The formulas of the paper on exact and numerical cases. It uses only Python.

    python checks.py          a few seconds
"""
import math
import random
import sys
from fractions import Fraction as Q


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def boost(K, v, p):
    """Formula (1) of the paper."""
    t, x = p
    n = dot(v, v)
    if n == 0:
        return p
    g = 1 / math.sqrt(1 - K * n)
    c = (g - 1) / n * dot(v, x) - g * t
    return g * (t - K * dot(v, x)), [a + c * b for a, b in zip(x, v)]


def reflect(w, x):
    c = 2 * dot(w, x) / dot(w, w)
    return [a - c * b for a, b in zip(x, w)]


def near(p, q):
    return all(math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-9) for a, b in zip([p[0], *p[1]], [q[0], *q[1]]))


def hypotheses(rng, K, dim):
    """(H1) to (H7), equation (2), the two lemmas and the invariant form, for K >= 0."""
    top = 1 / math.sqrt(K) if K else 3
    draw = lambda: [rng.uniform(-1, 1) for _ in range(dim)]
    v = [a * top * 0.9 / math.sqrt(dim) for a in draw()]
    n, r = dot(v, v), rng.uniform(-1, 1)
    p = rng.uniform(-2, 2), draw()
    minus = [-a for a in v]
    good = near(boost(K, [0.0] * dim, p), p)
    good &= near((0, boost(K, v, (1.5, [1.5 * a for a in v]))[1]), (0, [0.0] * dim))
    w = draw()
    s = lambda q: (q[0], reflect(w, q[1]))
    good &= near(boost(K, reflect(w, v), s(p)), s(boost(K, v, p)))
    good &= near(boost(K, v, boost(K, minus, p)), p)
    sv = lambda q: (q[0], reflect(v, q[1]))
    good &= near(boost(K, minus, p), sv(boost(K, v, sv(p))))
    total = [(1 + r) / (1 + K * r * n) * a for a in v]
    good &= near(boost(K, v, boost(K, [r * a for a in v], p)), boost(K, total, p))
    good &= boost(K, v, (1.0, [0.0] * dim))[0] > 0
    across = [a - dot(w, v) / n * b for a, b in zip(w, v)]
    good &= near(boost(K, v, (0.0, across)), (0.0, across))
    t, x = boost(K, v, p)
    return good and math.isclose(t * t - K * dot(x, x), p[0] ** 2 - K * dot(p[1], p[1]), rel_tol=1e-8, abs_tol=1e-8)


def longitudinal(rng):
    """Lemma 3 and equation (3) in exact arithmetic, and that no other sign choice of (b, d) is left."""
    a, n = Q(rng.randint(1, 30), rng.randint(1, 30)), Q(rng.randint(1, 30), rng.randint(1, 30))
    beta = (1 - a * a) / a
    b, d = -a, a
    K = -beta / (a * n)
    return (a * a - b * beta, b * (a - d), d * d - b * beta) == (1, 0, 1) and 1 - K * n == (a * a + a * beta) / a**2 == 1 / a**2


def line(rng):
    """The diagonal entries of the product of the two matrices, and what their equality says."""
    q = lambda: Q(rng.randint(1, 30), rng.randint(1, 30)) * rng.choice((1, -1))
    a, a1, beta, beta1, r, n = abs(q()), abs(q()), q(), q(), q(), abs(q())
    first, second = [[a, beta], [-a, a]], [[a1, beta1 / r], [-r * a1, a1]]
    m = [[sum(first[i][k] * second[k][j] for k in (0, 1)) for j in (0, 1)] for i in (0, 1)]
    same = -beta / (a * n) - (-beta1 / (a1 * r * r * n))
    return (m[0][0], m[1][1]) == (a * a1 - r * beta * a1, a * a1 - a * beta1 / r) and m[1][1] - m[0][0] == same * -r * a * a1 * n


def rotation(rng):
    """For K < 0 the boost is a rotation, and one of its powers sends (1, 0) to a time that is not positive."""
    K, v = -rng.uniform(0.01, 4), [rng.uniform(0.01, 3)]
    k, th = math.sqrt(-K), math.atan(math.sqrt(-K) * v[0])
    t, X = rng.uniform(-2, 2), rng.uniform(-2, 2)
    t1, x1 = boost(K, v, (t, [X / k]))
    good = near((t1, [k * x1[0]]), (t * math.cos(th) + X * math.sin(th), [X * math.cos(th) - t * math.sin(th)]))
    m = math.ceil(math.pi / 2 / th)
    return good and math.pi / 2 <= m * th < math.pi and math.cos(m * th) <= 1e-12


def results():
    rng = random.Random(1910)
    return (
        all(hypotheses(rng, K, dim) for K in (0, 0.25, 1, 3) for dim in (1, 2, 3, 5) for _ in range(500)),
        all(longitudinal(rng) for _ in range(3000)),
        all(line(rng) for _ in range(3000)),
        all(rotation(rng) for _ in range(3000)),
    )


def check(F):
    maps, one, two, turn = results()
    F.exactly(r"t' =\gamma", r"t' =\gamma (t-K\langle v,x\rangle), x' =x+(\frac{\gamma-1}{\|v\|^2}\langle v,x\rangle-\gamma t)v,", maps)
    F.exactly(r"\Lambda_{-v}=S_v", r"\Lambda_{-v}=S_v\Lambda_vS_v .", maps)
    F.exactly(r"a^2-b\beta=1", r"a^2-b\beta=1, b(a-d)=0, d^2-b\beta=1 .", one)
    F.exactly(r"1-K_v\|v\|^2=", r"1-K_v\|v\|^2=\frac{a^2+a\beta}{a^2}=\frac1{a^2}>0 .", one)
    F.exactly(r"\begin{pmatrix}a \beta", r"\begin{pmatrix}a \beta ; -a a\end{pmatrix},", two)
    F.exactly(r"\begin{pmatrix}a' \beta'/r", r"\begin{pmatrix}a' \beta'/r ; -ra' a'\end{pmatrix}.", two)
    F.exactly(r"t'=t\cos", r"t'=t\cos\theta+X\sin\theta,", turn)
    F.exactly(r"X'=X\cos", r"X'=X\cos\theta-t\sin\theta ,", turn)


def main():
    assert all(results())
    print("the maps of the theorem, the two lemmas, the matrices and the rotation: all as in the paper")


if __name__ == "__main__":
    sys.exit(main())
