"""Perfect powers among the derangement numbers D(n), 3 <= n <= N, with a sieve by q-th power residues.

If D(n) = y^q with q prime, then D(n)^((l-1)/q) == 1 or D(n) == 0 modulo every prime l = 2kq+1. For each prime
q <= log2 D(N), n is discarded for q as soon as one l rejects it. A pair (n, q) that survives 48 primes l goes to
an exact integer root. For n <= 300 the exact roots are also computed for every q, without the sieve.
Usage: python sieve.py [N]   (default 10000; needs numpy and numba)
"""
import math
import sys

import numpy as np
from numba import njit, prange


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0].astype(np.int64)


@njit(cache=False)
def is_prime(m):
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return m > 1


@njit(cache=False)
def power(a, e, m):
    r = 1
    while e:
        if e & 1:
            r = r * a % m
        a = a * a % m
        e >>= 1
    return r


@njit(parallel=True, cache=False)
def survivors(top, qs, log2D, limit):
    left = np.zeros((len(qs), 8), dtype=np.int64)  # at most 8 surviving n are kept for each q
    many = np.zeros(len(qs), dtype=np.int64)
    for i in prange(len(qs)):
        q = qs[i]
        alive = log2D >= q
        count = alive.sum()
        k = used = 0
        while count > 0 and used < limit:
            k += 1
            l = 2 * k * q + 1
            if not is_prime(l):
                continue
            used += 1
            a, b = 1, 0  # D(0), D(1)
            for n in range(2, top + 1):
                a, b = b, (n - 1) % l * ((a + b) % l) % l
                if alive[n] and b != 0 and power(b, (l - 1) // q, l) != 1:
                    alive[n] = False
                    count -= 1
        many[i] = count
        if count:
            left[i, :min(count, 8)] = np.nonzero(alive)[0][:8]
    return left, many


def root(x, q):
    y = 1 << ((x.bit_length() + q - 1) // q)
    while True:
        z = ((q - 1) * y + x // y ** (q - 1)) // q
        if z >= y:
            return y
        y = z


if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
    log2D = np.array([0.0] * 3 + [(math.lgamma(n + 1) - 1) / math.log(2) + 1e-6 for n in range(3, top + 1)])
    qs = primes_upto(int(log2D[top]))
    left, many = survivors(top, qs, log2D, 48)
    assert many.max() <= 8
    pairs = [(int(n), int(q)) for q, row in zip(qs, left) for n in row if n]
    D = [1, 0]
    for n in range(2, max([300] + [n for n, _ in pairs]) + 1):
        D.append((n - 1) * (D[-1] + D[-2]))
    found = [(n, q, root(D[n], q)) for n, q in pairs if root(D[n], q) ** q == D[n]]
    print(f"3 <= n <= {top}, {len(qs)} primes q: surviving (n, q) {pairs}, powers (n, q, root) {found}")
    small = [(n, int(q), root(D[n], int(q))) for n in range(3, 301) for q in qs if q < D[n].bit_length() and root(D[n], int(q)) ** int(q) == D[n]]
    print(f"3 <= n <= 300, exact roots for every q: powers {small}")
