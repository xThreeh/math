"""Labelled simple graphs on n vertices with a Hamiltonian cycle, by testing every graph.

For each graph, reach[X] is the set of last vertices of the paths that start at vertex 0 and visit exactly the vertices of
X. For n >= 2 a loop is never part of a Hamiltonian cycle, so the numbers h of simple graphs give 2^n h Hamiltonian graphs
with loops and 2^n (2^C(n,2) - h) others. The columns are n, h and these two numbers.

Needs numpy and numba:  python every_graph.py 8
"""
import sys
from math import comb
import numpy as np
from numba import njit, prange


@njit(parallel=True)
def _ham(n, ea, eb):
    ne = ea.shape[0]
    ng = 1 << ne
    nb = 4096 if ng >= 4096 else ng
    per = ng // nb
    acc = np.zeros(nb, dtype=np.int64)
    for b in prange(nb):
        adj = np.zeros(n, dtype=np.int64)
        reach = np.zeros(1 << n, dtype=np.int64)
        s = 0
        for g in range(b * per, (b + 1) * per):
            for v in range(n):
                adj[v] = 0
            for k in range(ne):
                if g >> k & 1:
                    adj[ea[k]] |= 1 << eb[k]
                    adj[eb[k]] |= 1 << ea[k]
            reach[1] = 1
            for X in range(3, 1 << n, 2):
                r = 0
                for v in range(1, n):
                    if X >> v & 1 and reach[X ^ (1 << v)] & adj[v]:
                        r |= 1 << v
                reach[X] = r
            if reach[(1 << n) - 1] & adj[0]:
                s += 1
        acc[b] = s
    return acc.sum()


def hamiltonian(n):
    if n < 3:
        return [0, 1, 0][n]
    e = [(a, b) for a in range(n) for b in range(a + 1, n)]
    return int(_ham(n, np.array([a for a, _ in e], dtype=np.int64), np.array([b for _, b in e], dtype=np.int64)))


if __name__ == "__main__":
    for n in range(2, int(sys.argv[1]) + 1):
        h = hamiltonian(n)
        print(n, h, 2**n * h, 2**n * (2**comb(n, 2) - h), flush=True)
