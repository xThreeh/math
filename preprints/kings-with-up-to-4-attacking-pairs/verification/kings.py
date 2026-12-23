"""Placements of kings on an n x n board with 0, 1, 2, 3 and 4 attacking pairs, by two transfer matrices.

cells   adds one square at a time. The state is the occupation of the last n + 1 squares and the number of pairs so far.
rows    adds one row at a time. The state is the occupation of the last row and the number of pairs so far.
subsets lists every subset of the board, for n <= 4.

The first two work modulo several primes below 2^62, different in each, and the numbers are recovered by the Chinese
remainder theorem, with one more prime as a check. For each n the program prints n and the numbers of placements with
exactly 0, 1, 2, 3 and 4 attacking pairs.

Needs numpy and numba:  python kings.py cells 1 16
"""
import sys
import numpy as np
from numba import njit, prange

KMAX = 4


def is_prime(p):
    if p < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if p % q == 0:
            return p == q
    d, s = p - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, p)
        if x in (1, p - 1):
            continue
        for _ in range(s - 1):
            x = x * x % p
            if x == p - 1:
                break
        else:
            return False
    return True


def primes_below(start, count):
    out, p = [], start
    while len(out) < count:
        p -= 1
        if is_prime(p):
            out.append(p)
    return out


def crt(residues, mods):
    x, m = 0, 1
    for r, p in zip(residues, mods):
        t = ((r - x) * pow(m, -1, p)) % p
        x += m * t
        m *= p
    return x, m


@njit(parallel=True)
def cells(n, p):
    nb = n + 1
    ns = 1 << nb
    cur = np.zeros((ns, KMAX + 1), dtype=np.int64)
    nxt = np.zeros((ns, KMAX + 1), dtype=np.int64)
    cur[0, 0] = 1
    xbit = 1 << n
    for r in range(n):
        for c in range(n):
            for t in prange(ns):
                v = (t >> c) & 1
                oldc = (t >> n) & 1
                base = (t & ~(1 << c) & (xbit - 1)) | (oldc << c)
                for k in range(KMAX + 1):
                    nxt[t, k] = 0
                for e in range(2):
                    s = base | (e << n)
                    att = 0
                    if v == 1:
                        if c > 0 and ((s >> (c - 1)) & 1):
                            att += 1
                        if r > 0:
                            if c > 0 and e == 1:
                                att += 1
                            if (s >> c) & 1:
                                att += 1
                            if c + 1 < n and ((s >> (c + 1)) & 1):
                                att += 1
                    for k in range(KMAX + 1 - att):
                        nxt[t, k + att] = (nxt[t, k + att] + cur[s, k]) % p
            cur, nxt = nxt, cur
    res = np.zeros(KMAX + 1, dtype=np.int64)
    for s in range(ns):
        for k in range(KMAX + 1):
            res[k] = (res[k] + cur[s, k]) % p
    return res


@njit
def popc(x):
    c = 0
    while x:
        x &= x - 1
        c += 1
    return c


@njit(parallel=True)
def rows(n, p):
    nm = 1 << n
    full = nm - 1
    inrow = np.zeros(nm, dtype=np.int64)
    for a in range(nm):
        inrow[a] = popc(a & (a >> 1))
    cur = np.zeros((nm, KMAX + 1), dtype=np.int64)
    for a in range(nm):
        if inrow[a] <= KMAX:
            cur[a, inrow[a]] = 1
    nxt = np.zeros((nm, KMAX + 1), dtype=np.int64)
    for r in range(1, n):
        for b in prange(nm):
            for k in range(KMAX + 1):
                nxt[b, k] = 0
            if inrow[b] > KMAX:
                continue
            for a in range(nm):
                att = inrow[b] + popc(a & b) + popc(a & ((b << 1) & full)) + popc(a & (b >> 1))
                if att > KMAX:
                    continue
                for k in range(KMAX + 1 - att):
                    nxt[b, k + att] = (nxt[b, k + att] + cur[a, k]) % p
        cur, nxt = nxt, cur
    res = np.zeros(KMAX + 1, dtype=np.int64)
    for a in range(nm):
        for k in range(KMAX + 1):
            res[k] = (res[k] + cur[a, k]) % p
    return res


def subsets(n):
    res = [0] * (KMAX + 1)
    for code in range(1 << (n * n)):
        att = 0
        for i in range(n):
            for j in range(n):
                if (code >> (i * n + j)) & 1:
                    for di, dj in ((0, 1), (1, -1), (1, 0), (1, 1)):
                        a, b = i + di, j + dj
                        if 0 <= a < n and 0 <= b < n and (code >> (a * n + b)) & 1:
                            att += 1
        if att <= KMAX:
            res[att] += 1
    return res


def exact(fn, n, primes):
    need = n * n // 61 + 1
    use = primes[:need + 1]
    rs = [fn(n, p) for p in use]
    out = []
    for k in range(KMAX + 1):
        x, m = crt([int(r[k]) for r in rs[:-1]], use[:-1])
        assert x % use[-1] == int(rs[-1][k]), "the last prime disagrees"
        out.append(x)
    return out


if __name__ == "__main__":
    mode, first, last = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    primes = primes_below(1 << 62, 12) if mode == "cells" else primes_below((1 << 62) - (1 << 40), 12)
    for n in range(first, last + 1):
        print(n, *(subsets(n) if mode == "subsets" else exact(cells if mode == "cells" else rows, n, primes)), flush=True)
