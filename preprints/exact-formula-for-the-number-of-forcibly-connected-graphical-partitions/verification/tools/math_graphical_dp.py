"""The numbers A(n) and G(n) of graphical partitions, by the method of Kohnert.

A(n) = number of graphical partitions of 2n (OEIS A000569).
G(n) = number of graphical partitions of 2n with at most one part equal to 1.

Usage: python tools/math_graphical_dp.py WMAX [PRIMES]
  WMAX is the largest weight 2n. The program writes data/math/graphical_dp.json, beside the folder tools.

Method: A. Kohnert, "Dominance order and graphical partitions", Electron. J. Combin. 11 (2004) #N4, in the form of
K. Wang, CSCI 2023, DOI 10.1109/CSCI62032.2023.00074. A partition lambda with Durfee square d splits into
L = (lambda'_j - d)_{j<=d}, M = ((d-1)^d) and R = (lambda_j - d + 1)_{j<=d}; lambda (of even weight) is graphical
iff L dominates R. So A counts the pairs (mu, nu) with mu >= nu in dominance order, l(mu) <= d, l(nu) = d and
|mu| + |nu| = 2n - d(d-1).

Let p(m,k,n,l) be the number of pairs with |mu| = m, l(mu) = k, |nu| = n, l(nu) = l and mu >= nu. Without the first
column of both (Lemma 2 of Kohnert), p(m,k,n,l) = sum_{i<=k, j<=l} p(m-k, i, n-l, j), with p(m,0,n,l) = [m=n=l=0].
With the prefix sums S over (i, j), each entry costs O(1). Only the last d+1 values of m are stored, because the
recurrence lowers m by k <= d.

At most one part equal to 1: the number of such parts of lambda is lambda'_1 - lambda'_2, which is L_1 - L_2 when
d >= 2; for d = 1 no graphical partition of weight >= 2 has at most one. Without its first column, mu has the same
mu_1 - mu_2 when l(mu) >= 2, so p1, the number of pairs with mu_1 - mu_2 <= 1, satisfies the same recurrence for
k >= 2, with p1(m,0,n,l) = p(m,0,n,l) and p1(m,1,n,l) = p(m,1,n,l) [m <= 1].

The arithmetic is modulo several primes below 2^61, joined by the Chinese remainder theorem. The result is computed
with one prime more than needed, and both answers must agree.
"""
import json, sys, time
from pathlib import Path

import numpy as np
from numba import njit
from sympy import prevprime


@njit(cache=True)
def run(W, P):
    d = 0
    while (d + 1) * (d + 2) <= W:
        d += 1
    H = W // 2
    win = d + 1
    S = np.zeros((win, H + 1, d + 1, d + 1), dtype=np.int64)
    S1 = np.zeros((win, H + 1, d + 1, d + 1), dtype=np.int64)
    A = np.zeros(H + 1, dtype=np.int64)
    G = np.zeros(H + 1, dtype=np.int64)
    for m in range(W + 1):
        r = m % win
        S[r, :, :, :] = 0
        S1[r, :, :, :] = 0
        ntop = min(m, W - m)
        for n in range(ntop + 1):
            kmax = min(d, m)
            lmax = min(d, n)
            for k in range(d + 1):
                for l in range(d + 1):
                    if k > kmax or l > lmax:
                        # S(m, k, n, l) = S(m, min(k,m), n, min(l,n))
                        kk = min(k, kmax)
                        ll = min(l, lmax)
                        S[r, n, k, l] = S[r, n, kk, ll]
                        S1[r, n, k, l] = S1[r, n, kk, ll]
                        continue
                    if k == 0:
                        pv = 1 if (m == 0 and n == 0 and l == 0) else 0
                        p1v = pv
                    else:
                        mm = m - k
                        nn = n - l
                        if nn < 0 or nn > mm:
                            pv = 0
                        else:
                            pv = S[mm % win, nn, k, l]
                        if k == 1:
                            p1v = pv if m <= 1 else 0
                        else:
                            p1v = 0 if (nn < 0 or nn > mm) else S1[mm % win, nn, k, l]
                    s = pv
                    s1 = p1v
                    if k > 0:
                        s += S[r, n, k - 1, l]
                        s1 += S1[r, n, k - 1, l]
                    if l > 0:
                        s += S[r, n, k, l - 1]
                        s1 += S1[r, n, k, l - 1]
                    if k > 0 and l > 0:
                        s -= S[r, n, k - 1, l - 1]
                        s1 -= S1[r, n, k - 1, l - 1]
                    s %= P
                    s1 %= P
                    if s < 0:
                        s += P
                    if s1 < 0:
                        s1 += P
                    S[r, n, k, l] = s
                    S1[r, n, k, l] = s1
                    if l >= 1 and k <= l:
                        w = m + n + l * (l - 1)
                        if w <= W and w % 2 == 0:
                            A[w // 2] = (A[w // 2] + pv) % P
                            if l >= 2:
                                G[w // 2] = (G[w // 2] + p1v) % P
    return A, G


def crt(residues, primes):
    x, M = 0, 1
    for a, p in zip(residues, primes):
        t = ((a - x) * pow(M, -1, p)) % p
        x += M * t
        M *= p
    return x, M


def main():
    W = int(sys.argv[1])
    nprimes = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    # A(n) <= p(2n) < exp(pi*sqrt(2*2n/3)), which gives the number of bits
    import math
    bits = math.pi * math.sqrt(2 * W / 3) / math.log(2) + 8
    if nprimes == 0:
        nprimes = int(bits // 60) + 1
    primes, q = [], 2 ** 61
    for _ in range(nprimes + 1):
        q = prevprime(q)
        primes.append(q)
    t0 = time.time()
    res = []
    for p in primes:
        A, G = run(W, np.int64(p))
        res.append((A.tolist(), G.tolist()))
        print(f"prime {p} done {time.time()-t0:.0f}s", flush=True)
    H = W // 2
    out = {}
    for n in range(H + 1):
        a1, _ = crt([r[0][n] for r in res[:-1]], primes[:-1])
        a2, _ = crt([r[0][n] for r in res], primes)
        g1, _ = crt([r[1][n] for r in res[:-1]], primes[:-1])
        g2, _ = crt([r[1][n] for r in res], primes)
        assert a1 == a2 and g1 == g2, f"CRT unstable at n={n}"
        out[n] = {"A": a1, "G": g1}
    # the empty partition
    out[0]["G"] = 1
    out[0]["A"] = 1
    dst = Path(__file__).resolve().parents[1] / "data" / "math" / "graphical_dp.json"
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(json.dumps({str(k): {kk: str(vv) for kk, vv in v.items()} for k, v in out.items()}))
    print(f"W={W} primes={len(primes)} time={time.time()-t0:.0f}s -> {dst}")


if __name__ == "__main__":
    main()
