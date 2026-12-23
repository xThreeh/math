"""Digraphs without loops on n labeled vertices that have no directed Hamiltonian path, for n >= 2.

extension  adds a vertex z to every digraph on n - 1 vertices and counts the sets of in-neighbors and out-neighbors of z
           that give no Hamiltonian path.
direct     tests every digraph on n vertices with dynamic programming over the subsets of the vertices.
orders     tests every digraph on n vertices against all the orders of the vertices.

Each line of the output has n and the number of digraphs. Needs numpy and numba:

    python digraphs.py extension 7
    python digraphs.py direct 6
    python digraphs.py orders 5
"""
import sys
from itertools import permutations

import numpy as np
from numba import njit, prange


def popcount_table():
    return np.array([bin(i).count("1") for i in range(1 << 16)], dtype=np.int64)


PC = popcount_table()


@njit(inline="always")
def pc(x, tab):
    return tab[x & 0xFFFF] + tab[(x >> 16) & 0xFFFF] + tab[(x >> 32) & 0xFFFF] + tab[(x >> 48) & 0xFFFF]


@njit(inline="always")
def _paths(m, g, arcs_a, arcs_b, end, start):
    pred = np.zeros(m, dtype=np.int64)
    succ = np.zeros(m, dtype=np.int64)
    for k in range(arcs_a.shape[0]):
        if g >> k & 1:
            succ[arcs_a[k]] |= 1 << arcs_b[k]
            pred[arcs_b[k]] |= 1 << arcs_a[k]
    end[0] = 0
    start[0] = 0
    for X in range(1, 1 << m):
        e = 0
        s = 0
        if X & (X - 1) == 0:
            e = X
            s = X
        else:
            for v in range(m):
                if X >> v & 1:
                    Y = X ^ (1 << v)
                    if end[Y] & pred[v]:
                        e |= 1 << v
                    if start[Y] & succ[v]:
                        s |= 1 << v
        end[X] = e
        start[X] = s


@njit(parallel=True)
def _extension(m, arcs_a, arcs_b, tab):
    na = arcs_a.shape[0]
    full = (1 << m) - 1
    ng = 1 << na
    nb = 4096 if ng >= 4096 else ng
    per = ng // nb
    acc = np.zeros(nb, dtype=np.int64)
    for b in prange(nb):
        end = np.zeros(1 << m, dtype=np.int64)
        start = np.zeros(1 << m, dtype=np.int64)
        T = np.zeros(m, dtype=np.int64)
        U = np.zeros(1 << m, dtype=np.int64)
        s = 0
        for g in range(b * per, (b + 1) * per):
            _paths(m, g, arcs_a, arcs_b, end, start)
            for u in range(m):
                T[u] = 0
            for X in range(1, full):
                e = end[X]
                sc = start[full ^ X]
                for u in range(m):
                    if e >> u & 1:
                        T[u] |= sc
            Ef = end[full]
            Sf = start[full]
            U[0] = Sf
            for I in range(1, 1 << m):
                low = I & -I
                u = 0
                while (low >> u) != 1:
                    u += 1
                U[I] = U[I ^ low] | T[u]
            for I in range(1 << m):
                if I & Ef == 0:
                    s += 1 << (m - pc(U[I], tab))
        acc[b] = s
    return acc.sum()


def extension(n):
    m = n - 1
    arcs = [(a, b) for a in range(m) for b in range(m) if a != b]
    return int(_extension(m, np.array([a for a, _ in arcs], dtype=np.int64),
                        np.array([b for _, b in arcs], dtype=np.int64), PC))


@njit(parallel=True)
def _direct(n, arcs_a, arcs_b):
    na = arcs_a.shape[0]
    ng = 1 << na
    nb = 4096 if ng >= 4096 else ng
    per = ng // nb
    acc = np.zeros(nb, dtype=np.int64)
    for b in prange(nb):
        end = np.zeros(1 << n, dtype=np.int64)
        start = np.zeros(1 << n, dtype=np.int64)
        s = 0
        for g in range(b * per, (b + 1) * per):
            _paths(n, g, arcs_a, arcs_b, end, start)
            if end[(1 << n) - 1] == 0:
                s += 1
        acc[b] = s
    return acc.sum()


def direct(n):
    arcs = [(a, b) for a in range(n) for b in range(n) if a != b]
    return int(_direct(n, np.array([a for a, _ in arcs], dtype=np.int64), np.array([b for _, b in arcs], dtype=np.int64)))


@njit(parallel=True)
def _orders(masks, arcs):
    total = 0
    for g in prange(1 << arcs):
        found = False
        for mask in masks:
            if g & mask == mask:
                found = True
                break
        if not found:
            total += 1
    return total


def orders(n):
    arcs = {arc: i for i, arc in enumerate((a, b) for a in range(n) for b in range(n) if a != b)}
    masks = [sum(1 << arcs[arc] for arc in zip(p, p[1:])) for p in permutations(range(n))]
    return int(_orders(np.array(masks, dtype=np.int64), len(arcs)))


if __name__ == "__main__":
    f = {"extension": extension, "direct": direct, "orders": orders}[sys.argv[1]]
    for n in range(2, int(sys.argv[2]) + 1):
        print(n, f(n), flush=True)
