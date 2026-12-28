"""Checks of the section on the exact threshold: the constants x_j, a_j and b_j, and the best pairs for each n. It needs NumPy.

    python phases.py            about a minute

The places of the changes, x_j q^l + a_j l + b_j, are compared with the first n for which the class j wins, among all the pairs of
words of length l and among those that use the whole alphabet. It is floating-point arithmetic, so it is not a proof.
"""
import itertools
from math import floor

import numpy as np
from threshold import TABLE, J, classes, series, shifts

# q: (x_j, a_j, b_j) for j = 0, 1, 2 and the limit of x_j, as they are printed
CONSTANTS = {2: ((1.7290, .0712, -.5916), (1.3077, .0873, .7612), (1.1697, .0895, 1.7845)),
             3: ((1.2088, -.0424, .0751), (1.0057, -.0358, 1.1851), (.9541, -.0353, 2.1595)),
             4: ((1.0517, -.0981, .2476), (.9178, -.0947, 1.2972), (.8904, -.0946, 2.2739))}
LIMIT = {2: 1.0594, 3: .9304, 4: .8817}
WHOLE = {(3, 3): (28, 29), (3, 4): (83, 83), (3, 5): (246, 246), (4, 4): (230, 230)}  # computed value and formula
M = 200000
A = (np.arange(M) + .5) * np.pi / M  # tau = tan(A - pi/2) / 2 covers the line
TAU = np.tan(A - np.pi / 2) / 2


def E(q, j):
    return sum(q ** -s for s in range(j + 1))


def integral(f):
    """(1/pi) times the integral of Im f(tau) tau / (tau^2 + 1/4)."""
    return float((f * TAU).imag.sum() * 2 / M)


def terms(q, j, x):
    """P_j(x), Q_j(x) and x-derivative of J(E_j x)."""
    G, e = 1 / (q - 1), E(q, j)
    m = 1 / (.5 - 1j * TAU + G)
    k = m / (.5 + 1j * TAU)
    y = e * x
    w = np.exp(-y * k)
    sigma, D = sum(s * q ** -s for s in range(j + 1)), q * G * G
    P = e * integral(k * (1 - y * k) * w)
    Q = integral(((sigma * k - e * D * k * m) * (1 - y * k) - e * k + e * y / 2 * k * k - q * G * y * k * m) * w)
    return P, Q, -e * integral(k * w)


def solve(f, a, b):
    for _ in range(60):
        c = (a + b) / 2
        a, b = (c, b) if f(c) * f(a) > 0 else (a, c)
    return (a + b) / 2


def mode(q):
    """Where J is largest."""
    xs = np.linspace(.01, 6, 600)
    top = xs[int(np.argmax([J(q, x) for x in xs]))]
    return solve(lambda y: J(q, y + 1e-4) - J(q, y - 1e-4), top - .02, top + .02)


def crossing(q, j):
    y = mode(q)
    x = solve(lambda x: J(q, E(q, j) * x) - J(q, E(q, j + 1) * x), y / E(q, j + 1), y / E(q, j))
    (p, r, s), (p1, r1, s1) = terms(q, j, x), terms(q, j + 1, x)
    return x, -(p - p1) / (s - s1), -(r - r1) / (s - s1)


def limit(q):
    return mode(q) * (q - 1) / q


def keys_all(q, l):
    """The overlaps of the pairs that use the whole alphabet."""
    out, words = set(), list(itertools.product(range(q), repeat=l))
    auto = {w: shifts(w, w) for w in words}
    for b in (w for w in words if all(x <= max(w[:i], default=-1) + 1 for i, x in enumerate(w))):
        for a in words:
            if auto[b] > auto[a] and len(set(a) | set(b)) == q:
                x, y = shifts(a, b), shifts(b, a)
                out.add((auto[a], auto[b], min(x, y), max(x, y)))
    return sorted(out)


def first_wins(q, l, keys, first, last):
    """For each class j from `first`, the least n from which it beats, at every n up to 3 q^l, the classes after it and the rest."""
    full = sum(1 << s for s in range(1, l))
    names = {(0, full, 0, sum(1 << s for s in range(j + 1, l))): j for j in range(l - 1 if q == 2 else l)}
    N = 3 * q ** l + 40
    d = np.abs(np.array(list(series(q, l, keys, N))))
    top = d.max(0)
    win = [{i for i in range(len(keys)) if d[i, n] >= top[n] - 1e-11} for n in range(N + 1)]
    of = [min((names.get(keys[i], 99) for i in win[n]), default=99) for n in range(N + 1)]

    found = [max(n for n in range(N + 1) if of[n] > j or n == l) + 1 for j in range(first, last + 1)]
    # the order of the winners: from half of the limit on, they are the pairs with the fewest overlaps and then each class in turn
    start = int(.5 * limit(q) * q ** l)
    order = [j for j, _ in itertools.groupby(of[start:])]
    return found, order


def nu(q, l, j):
    x, a, b = crossing(q, j)
    return x * q ** l + a * l + b


def constants():
    """The printed constants, the other formula of a_j and the limit."""
    for q, rows in CONSTANTS.items():
        for j, row in enumerate(rows):
            x, a, b = crossing(q, j)
            assert all(abs(u - v) < 6e-5 for u, v in zip((x, a, b), row)), (q, j, x, a, b)
            h = 1e-2
            low, mid, high = (J(q, E(q, j) * (x + t)) - J(q, E(q, j + 1) * (x + t)) for t in (-h, 0, h))
            assert high > low and abs(1 + x * (high - 2 * mid + low) / h ** 2 / ((high - low) / 2 / h) - a) < 1e-3, (q, j)
        assert abs(limit(q) - LIMIT[q]) < 6e-5, q
    return True


def second():
    """The expansion of delta_n to second order: the rest is small, and it decreases when l grows."""
    for q, ls in ((2, (9, 12)), (3, (6, 8))):
        for j in (0, 1, 2):
            rest = []
            for l in ls:
                full = sum(1 << s for s in range(1, l))
                d = next(series(q, l, [(0, full, 0, sum(1 << s for s in range(j + 1, l)))], 2 * q ** l))
                worst = 0
                for n in (q ** l // 2, q ** l, 2 * q ** l):
                    x = n / q ** l
                    P, W, _ = terms(q, j, x)
                    worst = max(worst, abs((abs(d[n]) - J(q, E(q, j) * x)) * q ** l - l * P - W))
                rest.append(worst)
            assert rest[1] < rest[0] / 2 and rest[1] < .1, (q, j, rest)
    return True


def rounded():
    """The formula against the table of n_0(q, l) of the other program: it differs by one in the four cases that the paper names."""
    wrong = {(q, l): floor(nu(q, l, 0)) + 1 - n for q, (first, row) in TABLE.items() for l, n in enumerate(row, first)}
    return {k: v for k, v in wrong.items() if v} == {(2, 3): 1, (2, 4): 1, (2, 5): 1, (5, 3): 1}


def whole():
    """The pairs that use the whole alphabet."""
    for (q, l), (value, formula) in WHOLE.items():
        found, _ = first_wins(q, l, keys_all(q, l), q - 2, q - 2)
        assert (found[0], floor(nu(q, l, q - 2)) + 1) == (value, formula), (q, l, found)
    return True


def between():
    """The winners before the threshold are the classes in decreasing order, and each change is where the formula says, or one before."""
    for q, l in ((2, 6), (2, 8), (3, 4), (3, 5), (4, 4)):
        last = min(3, l - 2)
        found, order = first_wins(q, l, list(classes(q, l)), 0, last)
        assert all(0 <= floor(nu(q, l, j)) + 1 - n <= 1 for j, n in enumerate(found)), (q, l, found)
        order = [j for j in order if j < 99]
        assert order == sorted(order, reverse=True) and order[-1] == 0, (q, l, order)
    return True


def main():
    for test in (constants, second, rounded, whole, between):
        print(test.__name__, test(), flush=True)


if __name__ == "__main__":
    main()
