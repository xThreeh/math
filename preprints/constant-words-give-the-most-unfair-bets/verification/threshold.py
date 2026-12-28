"""Checks of the section on the number of letters: the exact formula, the limit of the difference, the constants x_q and the
table of the values n_0(q, l). It needs NumPy.

    python threshold.py         less than a minute: the formulas and the whole table
    python threshold.py 2 7     one value of the table: q and l

With c_UV(z) = sum of z^s over the shifts s in Theta(U, V), g = c_BB - c_AA, S = 1 + c_AA + c_BB, E = S - c_AB - c_BA,
r = 1 - q z and R^2 = S^2 - 4 c_AB c_BA + 4 z^l E / r (R(0) = 1), the identity of the paper gives
    sum_n delta_n q^n z^n = 4 z^l E g / (r^2 R ((1 + R)^2 - g^2)).
The values are computed in floating point, so they are not a proof.
"""
import itertools
import sys

import numpy as np

TABLE = {2: (3, [13, 27, 55, 111, 222, 443, 886]), 3: (2, [11, 33, 98, 294, 882]), 4: (2, [17, 68, 270]), 5: (2, [25, 122, 611])}
LAST = {(2, 9): 2000, (3, 6): 2000}  # the other values of n go up to 12 q^l + 60


def shifts(u, v):
    n = len(u)
    return sum(1 << s for s in range(1, n) if u[s:] == v[:n - s])


def classes(q, l):
    out = {}
    words = list(itertools.product(range(q), repeat=l))
    auto = {w: shifts(w, w) for w in words}
    seen = [w for w in words if all(x <= max(w[:i], default=-1) + 1 for i, x in enumerate(w))]  # B up to renaming
    for b in seen:
        for a in words:
            if auto[b] > auto[a]:  # the other order only changes the sign
                x, y = shifts(a, b), shifts(b, a)
                out.setdefault((auto[a], auto[b], min(x, y), max(x, y)), (a, b))
    return out


def series(q, l, keys, nmax):
    n = 2
    while n < 3 * nmax:
        n *= 2
    rho = 10 ** (-9 / n)
    x = rho * np.exp(-2j * np.pi * np.arange(n // 2 + 1) / n)
    z = x / q
    pw = [z**s for s in range(l + 1)]
    pol = {}

    def c(m):
        if m not in pol:
            pol[m] = sum((pw[s] for s in range(l) if m >> s & 1), np.zeros_like(z))
        return pol[m]
    r = 1 - x
    for aa, bb, ab, ba in keys:
        S = 1 + c(aa) + c(bb)
        g = c(bb) - c(aa)
        E = S - c(ab) - c(ba)
        R = np.sqrt(S * S - 4 * c(ab) * c(ba) + 4 * pw[l] * E / r)
        f = 4 * pw[l] * E * g / (r * r * R * ((1 + R) ** 2 - g * g))
        yield np.fft.irfft(f, n)[:nmax + 1] / rho ** np.arange(nmax + 1)


def n0(q, l):
    nmax = LAST.get((q, l), 12 * q**l + 60)
    cl = classes(q, l)
    full = sum(1 << s for s in range(1, l))
    top = (0, full, 0, full)  # the pairs of the theorem
    best = next(series(q, l, [top], nmax))
    lead = np.full(nmax + 1, -1.0)
    others = [k for k in cl if k != top]
    for d in series(q, l, others, nmax):
        lead = np.maximum(lead, np.abs(d))
    return int(np.nonzero(np.abs(best) <= lead + 1e-9)[0][-1]) + 1


C2 = np.cos((np.arange(20000) + .5) * np.pi / 20000) ** 2  # s = tan(angle) in the integrals


def limit(g, T, y):
    """Phi_{g,T}(y)."""
    return float(np.mean(np.exp(-4 * y * C2 / (T**2 * C2 + (1 + g) ** 2 * (1 - C2)))
                         - np.exp(-4 * y * C2 / (T**2 * C2 + (1 - g) ** 2 * (1 - C2)))) / 2)


def J(q, x):
    return limit(1 / (q - 1), q / (q - 1), x)


def x_q(q):
    a, b = .5, 4.
    assert J(q, a) < J(q, a + a / q) and J(q, b) > J(q, b + b / q)
    while b - a > 1e-12:
        m = (a + b) / 2
        a, b = (m, b) if J(q, m) < J(q, m + m / q) else (a, m)
    return a


def direct(a, b, q, nmax, theta=None):
    """delta_n, or the mean of exp(i theta (N_A - N_B)), for n = 0, ..., nmax, from all the words of length nmax."""
    l, out = len(a), []
    for n in range(nmax + 1):
        d = [sum((w[i:i + l] == a) - (w[i:i + l] == b) for i in range(n - l + 1)) for w in itertools.product(range(q), repeat=n)]
        out.append(np.mean(np.sign(d)) if theta is None else np.mean(np.exp(1j * theta * np.array(d))))
    return np.array(out)


def poly(m, q, n):
    return np.array([(m >> s & 1) * q ** -float(s) for s in range(n + 1)], complex)


def formulas():
    """The identity for the generating function, the formula for delta_n, the limit and the integral with arctangents."""
    for q, l, n in ((2, 3, 11), (3, 2, 7)):
        words = list(itertools.product(range(q), repeat=l))
        mul = lambda f, g: np.convolve(f, g)[:n + 1]
        for a, b in itertools.permutations(words, 2):
            if 0 not in (a[0], b[0]):
                continue
            aa, bb, ab, ba = (poly(shifts(*p), q, n) for p in ((a, a), (b, b), (a, b), (b, a)))
            one = np.eye(1, n + 1)[0]
            theta = 1.1
            t = .5j / np.tan(theta / 2)
            H = mul((.5 + t) * one + aa, (.5 - t) * one + bb) - mul(ab, ba)
            E = np.concatenate([np.zeros(l), one + aa + bb - ab - ba])[:n + 1] * q ** -float(l)
            f = direct(a, b, q, n, theta)
            assert np.allclose(mul(mul(H, np.eye(1, n + 1)[0] - np.eye(1, n + 1, 1)[0]) + E, f), H), (a, b)
            if shifts(b, b) > shifts(a, a):
                d = next(series(q, l, [tuple(shifts(*p) for p in ((a, a), (b, b), (a, b), (b, a)))], n))
                assert np.allclose(d, direct(a, b, q, n), atol=1e-8), (a, b)
    # the error of the limit is of order l / n for all the pairs
    worst = 0
    for q, l in ((2, 6), (2, 8), (3, 4)):
        keys = list(classes(q, l))
        n = np.arange(q**l // 4, 4 * q**l, q**l // 4)
        for key, d in zip(keys, series(q, l, keys, 4 * q**l)):
            g, T, E = parameters(key, q, l)[4:]
            worst = max([worst] + [abs(d[k] - limit(g, T, k * E / q**l)) * k / l for k in n])
    assert worst < 1, worst
    x = np.tan((np.arange(200000) + .5) * np.pi / 200000 - np.pi / 2)
    for g, T, y in ((.3, 1.4, 1.), (.5, 1.5, 2.), (.9, 2.1, .7)):
        a = np.arctan(x / (1 - g)) - np.arctan(x / (1 + g))
        value = 4 * y * np.mean(x * a / (T**2 + x**2) ** 2 * np.exp(-4 * y / (T**2 + x**2)) * (1 + x**2))
        assert abs(value - limit(g, T, y)) < 1e-6
    for y in (.5, 1.7, 6.):
        assert abs(J(2, y) - (np.exp(-y / 2) * np.i0(y / 2) - np.exp(-y)) / 2) < 1e-9
    assert J(2, 1.2) < J(2, 1.8)
    print("the formulas agree with direct counts; largest error of the limit:", round(worst, 3), "l/n")


def parameters(key, q, l):
    """u, v, p, p', g, T and E of a class of pairs."""
    u, v, p, r = (sum(q ** -float(s) for s in range(l) if m >> s & 1) for m in key)
    return u, v, p, r, v - u, ((1 + u + v) ** 2 - 4 * p * r) ** .5, 1 + u + v - p - r


def fixed_length(nmax=20000):
    """The limit of sqrt(n) delta_n for all the pairs of short words: the error is small, and it decreases from nmax / 4 to nmax."""
    for q, l in ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3)):
        keys = list(classes(q, l))
        for key, d in zip(keys, series(q, l, keys, nmax)):
            g, _, E = parameters(key, q, l)[4:]
            want = g * q ** (l / 2) / (2 * (np.pi * E) ** .5)
            far, near = (abs(k ** .5 * d[k] - want) for k in (nmax, nmax // 4))
            if far > 1e-2 * abs(want) or far > .6 * near + 1e-6:
                return False
    return True


def comparisons():
    """The approximation of phi_n, the value H(1), and the two comparisons after the threshold."""
    for q, l in ((2, 7), (3, 4)):
        size = 3 * q**l
        for key in classes(q, l):
            u, v, p, r, g, T, E = parameters(key, q, l)
            for tau in (0., .2, 1.):
                t = 1j * tau
                H1 = tau**2 + t * g + (T**2 - g**2) / 4
                assert abs((.5 + t + u) * (.5 - t + v) - p * r - H1) < 1e-12
                aa, bb, ab, ba = (poly(m, q, l) for m in key)
                H = np.convolve((.5 + t) * poly(1, q, l) + aa, (.5 - t) * poly(1, q, l) + bb) - np.convolve(ab, ba)
                den = np.convolve(H, [1, -1])  # phi = H / ((1 - X) H + (X / q)^l E)
                den[l:2 * l + 1] += q ** -float(l) * (poly(1, q, l) + aa + bb - ab - ba)
                phi = np.zeros(size, complex)
                for n in range(size):
                    k = min(n, len(den) - 1)
                    phi[n] = ((H[n] if n < len(H) else 0) - phi[n - k:n][::-1] @ den[1:k + 1]) / den[0]
                kappa = q ** -float(l) * E / H1
                assert np.max(np.abs(phi - (1 + kappa) ** -(np.arange(size) + 1.))) < 20 * l / q**l, (q, l, key, tau)
    for q in TABLE:
        z = x_q(q)
        for x in z * np.array([1.0001, 1.1, 1.5, 3, 10]):
            assert all(J(q, e * x) < J(q, x) for e in (1 + 1 / q) * np.array([1, 1.01, 1.3, 2, 5]))
    for q, l in ((2, 7), (3, 5), (4, 4)):
        full = sum(1 << s for s in range(1, l))
        h = sum(q ** -float(s) for s in range(1, l))
        for key in classes(q, l):
            if key[1] == full:
                g, T, E = parameters(key, q, l)[4:]
                for x in (.1, .5, 1., 2., 5., 20.):
                    assert limit(g, T, x * E) <= limit(h, 1 + h, (1 + h) ** 2 * E / T**2 * x) + 1e-12
    assert fixed_length()
    print("the approximation and the comparisons hold")


def main():
    formulas()
    comparisons()
    for q, (first, values) in TABLE.items():
        found = [n0(q, l) for l in range(first, first + len(values))]
        assert found == values, (q, found)
        print(q, found, f"{found[-1] / q ** (first + len(values) - 1):.4f} {x_q(q):.4f}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3:
        print(n0(int(sys.argv[1]), int(sys.argv[2])))
    else:
        main()
