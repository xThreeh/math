"""The number a(n) of n x n matrices with entries 0 and 1 whose square has no zero entry.

    python matrices.py all N        tests every matrix of order n, for n = 1, ..., N
    python matrices.py extension N  adds a last vertex to every matrix of order n - 1, for n = 1, ..., N
    python matrices.py symmetry N   the residue of a(n) modulo n!/2, for n = 3, ..., N

A matrix of order n is given by its rows, each a set of columns written as the bits of an integer. The square has no zero
entry if and only if, for each i, the rows with index in row i have together all the columns.

The residue comes from the even permutations of the n indices. They act on the matrices counted by a(n), so the numbers of
matrices that they fix add up to a multiple of n!/2. The identity fixes a(n) matrices, and the others are counted directly.
"""
import sys
from collections import Counter
from itertools import permutations
from math import factorial

import numpy as np
from numba import njit, prange


@njit(cache=True)
def count_for_A(rows, m, cols, U, V, g, validc0):
    full = (1 << m) - 1
    ns = 1 << m
    for k in range(m):
        cols[k] = 0
    for i in range(m):
        for k in range(m):
            if (rows[i] >> k) & 1:
                cols[k] |= 1 << i
    U[0] = 0
    V[0] = 0
    for s in range(1, ns):
        low = s & (-s)
        k = 0
        while (low >> k) != 1:
            k += 1
        U[s] = U[s ^ low] | rows[k]
        V[s] = V[s ^ low] | cols[k]
    I0 = 0
    J0 = 0
    for i in range(m):
        cov = U[rows[i]]
        if cov != full:
            I0 |= 1 << i
            J0 |= full & ~cov
    n1c = 0
    n1r = 0
    n0c = 0
    n0r = 0
    for s in range(ns):
        g[s] = 0
        validc0[s] = 0
        if (s & I0) == I0:
            if (V[s] | s) == full:
                n1c += 1
            if V[s] == full:
                n0c += 1
                validc0[s] = 1
        if (s & J0) == J0:
            if (U[s] | s) == full:
                n1r += 1
            if U[s] == full:
                n0r += 1
                g[s] = 1
    for k in range(m):
        b = 1 << k
        for s in range(ns):
            if s & b:
                g[s] += g[s ^ b]
    disj = 0
    for s in range(ns):
        if validc0[s]:
            disj += g[full & ~s]
    return n1c * n1r + n0c * n0r - disj


@njit(parallel=True, cache=True)
def ext_count(n):
    m = n - 1
    if m == 0:
        return np.int64(1)
    nm = m * m
    hi_bits = min(nm, 12)
    lo_bits = nm - hi_bits
    full = (1 << m) - 1
    parts = np.zeros(1 << hi_bits, dtype=np.int64)
    for h in prange(1 << hi_bits):
        rows = np.zeros(m, dtype=np.int64)
        cols = np.zeros(m, dtype=np.int64)
        U = np.zeros(1 << m, dtype=np.int64)
        V = np.zeros(1 << m, dtype=np.int64)
        g = np.zeros(1 << m, dtype=np.int64)
        validc0 = np.zeros(1 << m, dtype=np.int64)
        acc = np.int64(0)
        for lo in range(1 << lo_bits):
            code = (np.int64(h) << lo_bits) | lo
            for i in range(m):
                rows[i] = (code >> (i * m)) & full
            acc += count_for_A(rows, m, cols, U, V, g, validc0)
        parts[h] = acc
    return parts.sum()


@njit(parallel=True, cache=True)
def brute_par(n):
    full = (1 << n) - 1
    nm = n * n
    hi_bits = min(nm, 12)
    lo_bits = nm - hi_bits
    parts = np.zeros(1 << hi_bits, dtype=np.int64)
    for h in prange(1 << hi_bits):
        acc = np.int64(0)
        for lo in range(1 << lo_bits):
            code = (np.int64(h) << lo_bits) | lo
            ok = True
            for i in range(n):
                ri = (code >> (i * n)) & full
                u = 0
                for k in range(n):
                    if (ri >> k) & 1:
                        u |= (code >> (k * n)) & full
                if u != full:
                    ok = False
                    break
            if ok:
                acc += 1
        parts[h] = acc
    return parts.sum()


def cycle_type(p) -> tuple[int, ...]:
    seen, out = set(), []
    for i in range(len(p)):
        k = 0
        while i not in seen:
            seen.add(i)
            i, k = p[i], k + 1
        if k:
            out.append(k)
    return tuple(sorted(out, reverse=True))


def orbits(p) -> list[list[tuple[int, int]]]:
    """Orbits of the entries (i, j) under p. A fixed matrix is constant on each."""
    n, seen, out = len(p), set(), []
    for i in range(n):
        for j in range(n):
            o, e = [], (i, j)
            while e not in seen:
                seen.add(e)
                o.append(e)
                e = (p[e[0]], p[e[1]])
            if o:
                out.append(o)
    return out


@njit(parallel=True, cache=False)
def count(masks, n, lo_bits):
    m = masks.shape[0]
    full = (1 << n) - 1
    total = 0
    for hi in prange(1 << (m - lo_bits)):
        base = np.zeros(n, np.int64)
        for b in range(m - lo_bits):
            if hi >> b & 1:
                for i in range(n):
                    base[i] |= masks[lo_bits + b, i]
        rows = np.empty(n, np.int64)
        c = 0
        for lo in range(1 << lo_bits):
            for i in range(n):
                rows[i] = base[i]
            for b in range(lo_bits):
                if lo >> b & 1:
                    for i in range(n):
                        rows[i] |= masks[b, i]
            ok = True
            for i in range(n):
                r = 0
                for k in range(n):
                    if rows[i] >> k & 1:
                        r |= rows[k]
                if r != full:
                    ok = False
                    break
            c += ok
        total += c
    return total


def fixed(p) -> tuple[int, int]:
    n, orb = len(p), orbits(p)
    masks = np.zeros((len(orb), n), np.int64)
    for b, o in enumerate(orb):
        for i, j in o:
            masks[b, i] |= 1 << j
    return int(count(masks, n, min(len(orb), 12))), len(orb)


def residue(n):
    size, example = Counter(), {}
    for p in permutations(range(n)):
        t = cycle_type(p)
        if (n - len(t)) % 2 == 0:
            size[t] += 1
            example.setdefault(t, p)
    others = sum(size[t] * fixed(example[t])[0] for t in size if t[0] > 1)
    return -others % (factorial(n) // 2)


if __name__ == "__main__":
    mode, top = sys.argv[1], int(sys.argv[2])
    if mode == "symmetry":
        for n in range(3, top + 1):
            print(n, residue(n), "modulo", factorial(n) // 2, flush=True)
    else:
        for n in range(1, top + 1):
            print(n, int(brute_par(n) if mode == "all" else ext_count(n)), flush=True)
