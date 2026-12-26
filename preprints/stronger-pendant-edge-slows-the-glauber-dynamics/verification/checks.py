"""The formulas and numbers of the paper, without Lean.

    python checks.py          less than one minute; it needs numpy
"""
import itertools
import random
import sys
from fractions import Fraction

import numpy as np


def gap(n, edges, field):
    """second eigenvalue of the negative generator: each vertex at rate one takes a new spin from its conditional law"""
    states = list(itertools.product((-1, 1), repeat=n))
    index = {s: i for i, s in enumerate(states)}
    e = np.array([sum(j * s[a] * s[b] for (a, b), j in edges.items()) + sum(h * x for h, x in zip(field, s)) for s in states])
    p = np.exp(e - e.max())
    p /= p.sum()
    a = np.zeros((len(states), len(states)))
    for s, i in index.items():
        for x in range(n):
            k = index[s[:x] + (-s[x],) + s[x + 1:]]
            rate = p[k] / (p[i] + p[k])
            a[i, k] -= rate * np.sqrt(p[i] / p[k])
            a[i, i] += rate
    return np.linalg.eigvalsh((a + a.T) / 2)[1]


def slope(n, edges, field, edge, d=1e-5):
    up, down = dict(edges), dict(edges)
    up[edge] += d
    down[edge] -= d
    return (gap(n, up, field) - gap(n, down, field)) / (2 * d)


class Dual:
    """a number with its derivative, in exact fractions"""
    def __init__(self, v, d=0):
        self.v, self.d = Fraction(v), Fraction(d)

    def __add__(self, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(self.v + o.v, self.d + o.d)

    def __mul__(self, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(self.v * o.v, self.v * o.d + self.d * o.v)

    def __truediv__(self, o):
        return self * Dual(1 / o.v, -o.d / o.v**2)

    __radd__, __rmul__ = __add__, __mul__


def identity(rounds=200):
    """the derivative of Q in the proof, with x = exp(eta) and y = exp(J), exactly at random rational points"""
    rng = random.Random(5)
    for _ in range(rounds):
        x, y, al, be, de, fpp = (Fraction(rng.randint(1, 10**6), rng.randint(1, 10**6)) for _ in range(6))
        fmp, fpm = fpp - al, fpp - be
        fmm = fpm - al - de
        ch, up = (y + 1 / y) / 2, y / (y + 1 / y)
        ap, am = up * fpp + (1 - up) * fpm, (1 - up) * fmp + up * fmm
        bp, bm = (fpp - fpm) / (2 * ch), (fmp - fmm) / (2 * ch)
        t = Dual(y, y)  # exp(J), whose derivative is itself
        cosh = lambda z: (z + Dual(1) / z) * Fraction(1, 2)  # noqa: E731
        plus = ap - am + Dual(bp) / t + t * -bm
        minus = ap - am + t * -bp + Dual(bm) / t
        q = (plus * plus / cosh(t * x) + minus * minus / cosh(Dual(x) / t)) / cosh(t)
        P, S, R = x**2 * y**2 + 1, x**2 + y**2, y**2 + 1
        right = -8 * x * y**2 / (P**2 * R * S**2) * (
            x**2 * (x**2 + 1) * (y**2 - 1) * R**2 * al**2 + (x**2 + 1) * P * R * S * al * be
            + P * R * (x**2 * (y**2 - 1) + x**2 * y**2 + y**2) * al * de + P**2 * S * be * de + y**2 * P**2 * de**2)
        if q.d != right or plus.v != al or minus.v != al + de:
            return False
    return True


def model():
    """formula (1), the function phi and Lemma 4 and Q on a graph with a pendant edge, with random functions a and b"""
    rng = np.random.default_rng(3)
    n, u, v = 5, 0, 4
    S = np.array(list(itertools.product((-1, 1), repeat=n)))
    index = {tuple(s): i for i, s in enumerate(S)}
    flip = np.array([[index[tuple(s * np.where(np.arange(n) == x, -1, 1))] for s in S] for x in range(n)])
    edges = {(0, 1): .4, (0, 2): .9, (1, 2): .3, (2, 3): .7}
    field = np.array([.5, -.3, .2, .8, 0.0])
    tail = {}
    a, b = (np.array([tail.setdefault((k, *s[:v]), rng.normal()) for s in S]) for k in "ab")
    same = lambda x, y: bool(np.allclose(x, y, atol=1e-10))  # noqa: E731
    ok, seen = {k: True for k in ("law", "ray", "phi", "cond", "Q")}, []
    for J in (.2, 1.1):
        now = {**edges, (u, v): J}
        w = np.exp(sum(j * S[:, x] * S[:, y] for (x, y), j in now.items()) + S @ field)
        pi = w / w.sum()

        def mean(f, x):
            return (pi * f + pi[flip[x]] * f[flip[x]]) / (pi + pi[flip[x]])

        def cov(f, g, x):
            return mean(f * g, x) - mean(f, x) * mean(g, x)

        for x in range(n):  # the conditional law is the one that the rates of `gap` use
            local = sum(j * S[:, y + z - x] for (y, z), j in now.items() if x in (y, z)) + field[x]
            ok["law"] &= same(mean(S[:, x].astype(float), x), np.tanh(local))
        size = len(S)
        form = sum(np.array([[pi @ cov(e, g, x) for g in np.eye(size)] for e in np.eye(size)]) for x in range(n))
        half = 1 / np.sqrt(pi)
        ok["ray"] &= same(np.linalg.eigvalsh(form * half[:, None] * half)[1], gap(n, now, field))
        phi = S[:, v] * np.cosh(J) - S[:, u] * np.sinh(J)
        ok["phi"] &= same(mean(phi, v), 0) and same(cov(phi, phi, v), 1)
        f = a + b * phi
        for x in (1, 2, 3):
            ok["cond"] &= same(cov(f, f, x), cov(a, a, x) + 2 * phi * cov(a, b, x) + phi**2 * cov(b, b, x))
        seen.append([pi @ f**2 - (pi @ f)**2, *(pi @ cov(f, f, x) for x in range(n) if x != u)])
        for s in S[(S[:, u] == 1) & (S[:, v] == 1)]:
            block = [index[(i, *s[1:v], k)] for i in (1, -1) for k in (1, -1)]
            (ap, _, am, _), (bp, _, bm, _) = a[block], b[block]
            eta = field[u] + edges[0, 1] * s[1] + edges[0, 2] * s[2]
            plus = ap - am + np.exp(-J) * bp - np.exp(J) * bm
            minus = ap - am - np.exp(J) * bp + np.exp(-J) * bm
            q = (plus**2 / np.cosh(eta + J) + minus**2 / np.cosh(eta - J)) / np.cosh(J)
            ok["Q"] &= same(pi[block] @ cov(f, f, u)[block] / pi[block].sum(), q / (8 * np.cosh(eta)))
    ok["fJ"] = same(seen[0], seen[1])
    return ok


def graphs(rounds=150):
    """the largest derivative of the gap with respect to a pendant edge, on random graphs"""
    rng = np.random.default_rng(7)
    worst = -9.0
    for _ in range(rounds):
        n = int(rng.integers(3, 7))
        edges = {(a, b): float(rng.uniform(0, 1.5)) for a in range(n - 1) for b in range(a + 1, n - 1) if rng.random() < .7}
        edges[0, n - 1] = float(rng.uniform(.01, 1.5))
        worst = max(worst, slope(n, edges, [*rng.uniform(-2, 2, n - 1), 0.0], (0, n - 1)))
    return worst


def check(F):
    ok, exact = model(), identity()
    F.exactly(r"\pi(\sigma)=", r"\pi(\sigma)=\frac1Z\exp\Bigl(\sum_{xy\in E}J_{xy}\sigma_x\sigma_y+\sum_{x\in V}h_x\sigma_x\Bigr)", ok["law"])
    F.exactly(r"\gamma=\min", r"\label{ray}\gamma=\min\{\mathcal E(f):\Var f=1\}", ok["ray"])
    F.exactly(r"\varphi_J=\sigma_v", r"\varphi_J=\sigma_v\cosh J-\sigma_u\sinh J", ok["phi"])
    F.exactly(r"f_J=a+b", r"f_J=a+b\varphi_J", ok["fJ"])
    F.exactly(r"\Var_x a+2", r"\Var_x a+2\varphi_J\Cov_x(a,b)+\varphi_J^2\Var_x b", ok["cond"])
    F.exactly(r"Q(J)=", r"Q(J)=\frac1{\cosh J}\left(\frac{D_+(J)^2}{\cosh(\eta+J)}+\frac{D_-(J)^2}{\cosh(\eta-J)}\right)", ok["Q"])
    F.exactly(r"D_+(J)&=", r"\begin{aligned}D_+(J)&=a_+-a_-+e^{-J}b_+-e^{J}b_-", ok["Q"])
    F.exactly(r"D_-(J)&=", r"D_-(J)&=a_+-a_--e^{J}b_++e^{-J}b_-.\end{aligned}", ok["Q"])
    for name in (r"\alpha=D_+", r"\beta=f_", r"\delta=D_-", r"P=x^2y^2", r"S=x^2+y^2", r"R=y^2+1"):
        F.defines(name)
    F.exactly(r"Q'(J_0)=-", r"\begin{aligned}&Q'(J_0)=-\frac{8xy^2}{P^2RS^2}\Bigl[x^2(x^2+1)(y^2-1)R^2\alpha^2", exact)
    F.exactly(r"PRS\,\alpha\beta", r"&\quad+(x^2+1)PRS\,\alpha\beta", exact)
    F.exactly(r"\alpha\delta", r"&\quad+PR\bigl(x^2(y^2-1)+x^2y^2+y^2\bigr)\alpha\delta", exact)
    F.exactly(r"P^2S\,\beta\delta", r"&\quad+P^2S\,\beta\delta+y^2P^2\delta^2\Bigr].\end{aligned}", exact)
    F.exactly(r"\limsup", r"\limsup_{J\downarrow J_0}\frac{\gamma(J)-\gamma(J_0)}{J-J_0}\le0", graphs() <= 1e-7)
    F.number(150, "random graphs")


def main():
    bad = 0

    def say(ok, text):
        nonlocal bad
        bad += not ok
        print("ok " if ok else "BAD", text)

    say(identity(), "the identity for the derivative of Q, exactly at 200 rational points")
    for name, ok in model().items():
        say(ok, f"formula of the proof on a graph: {name}")
    worst = graphs()
    say(worst <= 1e-7, f"150 random graphs with a pendant edge: largest derivative of the gap {worst:.2e}")
    star = {(0, 1): 1.0, (0, 2): .5, (0, 3): .5}
    d = slope(4, star, [0, 3.0, 0, 0], (0, 1))
    say(abs(d - .2114) < 1e-4, f"star with field 3 on the leaf: derivative {d:+.4f}, so the hypothesis is needed")
    print("star with couplings 0.3, 0.7, 1.2:", [round(slope(4, {(0, 1): .3, (0, 2): .7, (0, 3): 1.2}, [0] * 4, (0, k)), 5) for k in (1, 2, 3)])
    return bad


if __name__ == "__main__":
    sys.exit(bool(main()))
