"""Composite n with f(n) = 2, binomial(3n, n) = 3 or binomial(4n, n) = 4 modulo n^3, where f(n) is the Franel number.

In this program the three cases have the numbers c = 2, 3 and 4.

sieve N     prints, for each c, the composite n <= N such that every prime p dividing n divides F(n/p) - c.
compiled    tests the candidates modulo p^e for each prime power p^v that divides n exactly, where e is the largest
            exponent up to 3v with p^e < 2^50. Each value is a running product, or a sum of running products.
exact       tests the candidates with exact integers and e = 3v. The binomial coefficients are computed modulo n^3 from
            their factorization into primes, and the Franel numbers from half of their sum.
direct A B  tests all 2 <= n <= A in the cases 3 and 4, and all 2 <= n <= B in the case 2, from the definitions.

The tests read the output of the sieve. Needs numpy and numba:

    python congruences.py sieve 9999999 > candidates.txt
    python congruences.py compiled candidates.txt
    python congruences.py exact candidates.txt
    python congruences.py direct 2500 1200
"""
import math
import sys
from multiprocessing import Pool

import numpy as np
from numba import njit, prange


@njit
def is_prime_table(n):
    s = np.ones(n + 1, dtype=np.uint8)
    s[:2] = 0
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i::i] = 0
        i += 1
    return s


@njit
def power(a, e, p):
    r = 1
    a %= p
    while e:
        if e & 1:
            r = r * a % p
        a = a * a % p
        e >>= 1
    return r


@njit
def lucas(a, b, p, fact, inverse):
    r = 1
    while a or b:
        x, y = a % p, b % p
        if y > x:
            return 0
        r = r * fact[x] % p * inverse[y] % p * inverse[x - y] % p
        a //= p
        b //= p
    return r


@njit
def sieve(N, c):
    """The values F(m) modulo p are found by Lucas' theorem for small p, and by recurrences for large p."""
    prime = is_prime_table(N)
    fail = np.zeros(N + 1, dtype=np.uint8)
    small = int(math.sqrt(4.0 * N)) + 2
    for p in range(2, N // 2 + 1):
        if not prime[p]:
            continue
        M = N // p
        if p <= small:
            fact = np.ones(p, dtype=np.int64)
            for i in range(1, p):
                fact[i] = fact[i - 1] * i % p
            inverse = np.ones(p, dtype=np.int64)
            inverse[p - 1] = power(fact[p - 1], p - 2, p)
            for i in range(p - 1, 0, -1):
                inverse[i - 1] = inverse[i] * i % p
            f = np.zeros(p, dtype=np.int64)
            f[0] = 1
            f[1] = 2 % p
            for j in range(1, p - 1):
                a = (7 * j * j + 7 * j + 2) % p
                f[j + 1] = (a * f[j] + 8 * j * j % p * f[j - 1]) % p * power((j + 1) * (j + 1) % p, p - 2, p) % p
            for m in range(1, M + 1):
                if c == 2:
                    v, x = 1, m
                    while x:
                        v = v * f[x % p] % p
                        x //= p
                else:
                    v = lucas(c * m, m, p, fact, inverse)
                if (v - c) % p != 0:
                    fail[p * m] = 1
        elif c == 2:
            # here f(m) = g(m) / m!^2, with g(m+1) = (7m^2 + 7m + 2) g(m) + 8 m^4 g(m-1)
            g0, g1, h = 1, 2, 1
            for m in range(1, M + 1):
                h = h * m % p * m % p
                if (g1 - c * h) % p != 0:
                    fail[p * m] = 1
                a = (7 * m * m + 7 * m + 2) % p
                b = 8 * m * m % p * m % p * m % p
                g0, g1 = g1, (a * g1 + b * g0) % p
        else:
            # binomial(cm, m) = above / below
            above, below = 1, 1
            for m in range(M):
                for i in range(1, c + 1):
                    above = above * ((c * m + i) % p) % p
                below = below * (m + 1) % p
                for i in range(1, c):
                    below = below * (((c - 1) * m + i) % p) % p
                if (above - c * below) % p != 0:
                    fail[p * (m + 1)] = 1
    return [n for n in range(4, N + 1) if not prime[n] and not fail[n]]


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


LARGEST = 1 << 50


@njit
def product(a, b, m):
    """a * b mod m for m < 2^50. The quotient in floating point is off by a few units at most."""
    r = a * b - np.int64(float(a) * float(b) / float(m)) * m
    while r < 0:
        r += m
    while r >= m:
        r -= m
    return r


@njit
def inverse(a, m):
    t, u, r, s = 0, 1, m, a % m
    while s:
        q = r // s
        t, u = u, t - q * u
        r, s = s, r - q * s
    return t % m


@njit
def residue(c, n, p, e):
    """F(n) modulo p^e, for p^e < 2^50."""
    mod = p ** e
    above, below, t, total = 1, 1, 0, 1 % mod
    top = n if c == 2 else (c - 1) * n
    for j in range(1, n + 1):
        a, b = (n - j + 1 if c == 2 else top + j), j
        while a % p == 0:
            a //= p
            t += 1
        while b % p == 0:
            b //= p
            t -= 1
        above = product(above, a % mod, mod)
        if c == 2:
            above = product(above, inverse(b, mod), mod)
            if 3 * t < e:
                cube = product(product(above, above, mod), above, mod)
                total = (total + product(cube, p ** (3 * t) % mod, mod)) % mod
        else:
            below = product(below, b % mod, mod)
    if c == 2:
        return total
    return 0 if t >= e else product(product(above, inverse(below, mod), mod), p ** t, mod)


@njit(parallel=True)
def residues(c, ns, ps, es):
    out = np.zeros(len(ns), dtype=np.int64)
    for i in prange(len(ns)):
        out[i] = residue(c, ns[i], ps[i], es[i])
    return out


def compiled(c, numbers):
    """The candidates that pass modulo all their prime powers p^e < 2^50."""
    parts = []
    for n in reversed(numbers):
        for p, v in factor(n).items():
            e = 3 * v
            while p ** e >= LARGEST:
                e -= 1
            parts.append((n, p, e))
    found = residues(c, *(np.array(x, dtype=np.int64) for x in zip(*parts))).tolist()
    bad = {n for (n, p, e), r in zip(parts, found) if (r - c) % p ** e}
    return [n for n in numbers if n not in bad]


def franel(n, p, e):
    """f(n) modulo p^e with exact integers. The terms of k and n - k are equal."""
    mod, unit, t, total = p ** e, 1, 0, 2
    for k in range(1, n // 2 + 1):
        a, b = n - k + 1, k
        while a % p == 0:
            a //= p
            t += 1
        while b % p == 0:
            b //= p
            t -= 1
        unit = unit * a * pow(b, -1, mod) % mod
        if 3 * t < e:
            total += (1 if 2 * k == n else 2) * pow(unit, 3, mod) * p ** (3 * t)
    return total % mod


def binomial(a, b, mod, primes):
    """binomial(a, b) modulo mod, from the exponent of each prime."""
    q = primes[primes <= a]
    exponent = np.zeros(len(q), dtype=np.int64)
    x, y, z = np.full(len(q), a), np.full(len(q), b), np.full(len(q), a - b)
    while x.any():
        x, y, z = x // q, y // q, z // q
        exponent += x - y - z
    r = 1
    for p in q[exponent == 1].tolist():
        r = r * p % mod
    for p, e in zip(q[exponent > 1].tolist(), exponent[exponent > 1].tolist()):
        r = r * pow(p, e, mod) % mod
    return r


def primes_to(n):
    return np.nonzero(is_prime_table(n))[0].astype(np.int64)


def keep(primes):
    global PRIMES
    PRIMES = primes


def exact(job):
    c, n = job
    if c == 2:
        return c, n, all((franel(n, p, 3 * v) - 2) % p ** (3 * v) == 0 for p, v in factor(n).items())
    return c, n, (binomial(c * n, n, n ** 3, PRIMES) - c) % n ** 3 == 0


def direct(c, top):
    """All n <= top with F(n) = c modulo n^3, from the definitions."""
    if c == 2:
        return [n for n in range(2, top + 1) if (sum(math.comb(n, k) ** 3 for k in range(n + 1)) - 2) % n ** 3 == 0]
    return [n for n in range(2, top + 1) if (math.comb(c * n, n) - c) % n ** 3 == 0]


def read(name):
    rows = [list(map(int, line.split())) for line in open(name)]
    return {row[0]: row[1:] for row in rows}


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "sieve":
        for c in (2, 3, 4):
            print(c, *sieve(int(sys.argv[2]), c), flush=True)
    elif mode == "compiled":
        for c, numbers in read(sys.argv[2]).items():
            print(f"c = {c}: {len(numbers)} candidates, solutions {compiled(c, numbers)}", flush=True)
    elif mode == "exact":
        lists = read(sys.argv[2])
        jobs = sorted(((c, n) for c, numbers in lists.items() for n in numbers), key=lambda job: -job[1])
        primes = primes_to(max(c * max(lists[c]) for c in lists if c > 2))
        with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else None, keep, (primes,)) as pool:
            found = [(c, n) for c, n, solution in pool.imap_unordered(exact, jobs) if solution]
        for c in lists:
            print(f"c = {c}: {len(lists[c])} candidates, solutions {sorted(n for d, n in found if d == c)}")
    elif mode == "direct":
        primes = primes_to(max(int(sys.argv[2]), int(sys.argv[3]))).tolist()
        for c, top in ((2, int(sys.argv[3])), (3, int(sys.argv[2])), (4, int(sys.argv[2]))):
            found = direct(c, top)
            expected = [p for p in primes if p <= top and (c, p) != (3, 2)]
            print(f"c = {c}, 2 <= n <= {top}: the solutions are the primes{' greater than 2' if c == 3 else ''}: {found == expected}")
