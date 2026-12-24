"""The number g(n) of graphical partitions of 2n (OEIS A000569), modulo a prime, by the recurrence of Barnes and Savage.

T. M. Barnes and C. D. Savage, "A recurrence for counting graphical partitions", Electron. J. Combin. 2 (1995) #R11,
Theorem 1. P(a,b,c,d) is the number of partitions of a with at most c parts, all of them at most b, that satisfy
d + sum_{i<=j} r_i >= j for every j up to the size of the Durfee square, where r_i is the i-th part of the conjugate
minus the i-th part. Then g(n) = P(2n,2n,2n,0).

The program goes through c = 0, ..., N. The block of a holds the values with b, d <= a, because larger values of b or
d do not change P. F keeps the values with c = a, which are also those with c > a.

Usage: python tools/math_barnes_savage.py N OUT.json
  N is the largest weight 2n. OUT.json receives g(n) modulo the prime for every n <= N/2.
"""
import json, sys, time
import numpy as np
from numba import njit

P = 4294967291  # largest prime below 2^32


@njit
def run(N, p):
    off = np.zeros(N + 2, dtype=np.int64)
    for a in range(N + 1):
        off[a + 1] = off[a] + (a + 1) * (a + 1)
    size = off[N + 1]
    prev = np.zeros(size, dtype=np.uint32)
    cur = np.zeros(size, dtype=np.uint32)
    F = np.zeros(size, dtype=np.uint32)
    # c = 0: only the empty partition
    for d in range(1):
        prev[off[0]] = 1
    F[off[0]] = 1  # P(0,0,0,0) = 1
    for c in range(1, N + 1):
        for a in range(c, N + 1):
            base = off[a]
            w = a + 1
            for b in range(a + 1):
                for d in range(a + 1):
                    if a == 0:
                        v = 1
                    elif b == 0:
                        v = 0
                    else:
                        v = np.int64(cur[base + (b - 1) * w + d])  # P(a,b-1,c,d)
                        # P(a,b,c-1,d) - P(a,b-1,c-1,d)
                        v += np.int64(prev[base + b * w + d])
                        v -= np.int64(prev[base + (b - 1) * w + d])
                        # P(a-b-c+1, b-1, c-1, d+c-b-1)
                        n2 = a - b - c + 1
                        s2 = d + c - b - 1
                        if n2 >= 0 and s2 >= 0:
                            if n2 == 0:
                                v += 1
                            elif b - 1 > 0 and c - 1 > 0:
                                k2 = b - 1
                                if k2 > n2:
                                    k2 = n2
                                if s2 > n2:
                                    s2 = n2
                                if c - 1 > n2:
                                    v += np.int64(F[off[n2] + k2 * (n2 + 1) + s2])
                                else:
                                    v += np.int64(prev[off[n2] + k2 * (n2 + 1) + s2])
                        v %= p
                        if v < 0:
                            v += p
                    cur[base + b * w + d] = v
            if a == c:
                for i in range(w * w):
                    F[base + i] = cur[base + i]
        tmp = prev
        prev = cur
        cur = tmp
    out = np.zeros(N + 1, dtype=np.int64)
    for a in range(N + 1):
        out[a] = F[off[a] + a * (a + 1) + 0]
    return out


if __name__ == "__main__":
    N = int(sys.argv[1])
    t = time.time()
    g = run(N, P)
    res = {"prime": P, "N": N, "seconds": round(time.time() - t, 1),
           "g_mod_p": {str(m // 2): int(g[m]) for m in range(0, N + 1, 2)}}
    json.dump(res, open(sys.argv[2], "w"), indent=0)
    print("done", N, res["seconds"])
