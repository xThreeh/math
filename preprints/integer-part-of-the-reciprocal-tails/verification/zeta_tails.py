"""Integer part of the reciprocal of the tails of zeta(4) and zeta(5).

a(n) = floor(1/(1/(n+1)^4 + 1/(n+2)^4 + ...)) and b(n), the same with the exponent 5, computed in two ways:
1. from the Hurwitz zeta function, with 60 digits;
2. with exact fractions: the first terms of the tail, and bounds for the rest by integrals of x^-s.
Both are compared with the closed formulas, and the recurrences are tested.

Run: python zeta_tails.py [NMAX]    (needs mpmath; NMAX is 10000 by default)
"""
import sys
from fractions import Fraction

from mpmath import floor, mp, zeta

A = (3, -3, 1, 1, -3, 3, -1)          # the recurrence proved for the exponent 4
PRINTED = (3, -1, 1, 1, -3, 3, -1)    # the one printed in the OEIS
B = (4, -6, 5, -5, 6, -4, 1)          # the recurrence for the exponent 5


def hurwitz(s, n):
    mp.dps = 60
    return int(floor(1 / zeta(s, n + 1)))


def exact(s, n):
    """The integer part from rational bounds of the tail; more terms are added until both bounds give the same integer."""
    m, part = n, Fraction(0)
    while True:
        for h in range(m + 1, m + 41):
            part += Fraction(1, h ** s)
        m += 40
        # by convexity, the sum over h > m of h^-s lies between these two integrals
        low = part + Fraction(1, (s - 1) * (m + 1) ** (s - 1)) + Fraction(1, 2 * (m + 1) ** s)
        high = part + Fraction(2 ** (s - 1), (s - 1) * (2 * m + 1) ** (s - 1))
        if 1 / low // 1 == 1 / high // 1:
            return int(1 / low // 1)


def formula4(n):
    return 3 * n ** 3 + (9 * n * n + 7 * n) // 2 + 1 + n // 4


def formula5(n):
    m = n + 1
    return 4 * m ** 4 - 8 * m ** 3 + 9 * m * m - 5 * m + (m + 1) * (m - 2) // 3


def failures(x, c, first):
    return [n for n in range(first, len(x)) if x[n] != sum(k * x[n - i] for i, k in enumerate(c, 1))]


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
    a = [None] + [hurwitz(4, n) for n in range(1, nmax + 1)]
    b = [None] + [hurwitz(5, n) for n in range(1, min(nmax, 2000) + 1)]
    assert all(exact(4, n) == a[n] for n in range(1, min(nmax, 200) + 1))
    assert all(exact(5, n) == b[n] for n in range(1, min(nmax, 200) + 1))
    print("two computations agree for n <=", min(nmax, 200))
    assert all(a[n] == formula4(n) for n in range(1, len(a)))
    assert all(b[n] == formula5(n) for n in range(3, len(b)))
    print("formulas agree: exponent 4 for n <=", len(a) - 1, "and exponent 5 for 3 <= n <=", len(b) - 1)
    print("a(1..8) =", a[1:9])
    print("exponent 4, coefficient -3: failures", len(failures(a, A, 8)), "of", len(a) - 8)
    print("exponent 4, coefficient -1: failures", len(failures(a, PRINTED, 8)), "of", len(a) - 8)
    print("exponent 5: failures", len(failures(b, B, 10)), "of", len(b) - 10)


if __name__ == "__main__":
    main()
