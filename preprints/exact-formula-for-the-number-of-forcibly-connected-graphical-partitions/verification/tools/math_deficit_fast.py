"""N<=1(n): graphical partitions of 2n with at most one part 1 that are not forcibly connected.

Compiled (numba) version of the D1 column of tools/math_deficit.py, so that the exact
F(n) = A(n) - A(n-1) - N<=1(n) can go past n = 38. A(n) comes from tools/math_graphical_dp.py.

Usage: python tools/math_deficit_fast.py NMIN NMAX
Appends rows to data/math/deficit_fast.json ({n: {"G": .., "N1": ..}}).

Enumeration: partitions of 2n with all parts >= 2, plus those of 2n - 1 with parts >= 2 followed
by one 1; Erdos-Gallai prefix pruning while descending; full Erdos-Gallai test at the leaf.
Split test (same as tools/math_forcibly_connected.py): d has a disconnected realization iff there
is a sub-multiset B, graphical, 2 <= |B| <= k - d1 - 1, max(B) <= |B| - 1, with d minus B graphical
(take B = a component that misses a vertex of largest degree).
"""
import json, sys, time
from pathlib import Path

import numpy as np
from numba import njit, prange


@njit(cache=True)
def graphical(d, k):
    """d[0..k-1] nonincreasing positive, even sum assumed checked by caller."""
    if k == 0:
        return True
    suf = np.zeros(k + 1, dtype=np.int64)
    for i in range(k - 1, -1, -1):
        suf[i] = suf[i + 1] + d[i]
    lhs = 0
    q = k  # number of i with d[i] >= r
    for r in range(1, k + 1):
        lhs += d[r - 1]
        while q > 0 and d[q - 1] < r:
            q -= 1
        b = q if q > r else r
        rhs = r * (r - 1) + r * (b - r) + suf[b]
        if lhs > rhs:
            return False
    return True


@njit(cache=True)
def forcibly_connected(d, k):
    d1 = d[0]
    smax = k - d1 - 1
    if smax < 2:
        return True
    # distinct values (descending in d) -> ascending lists
    nv = 0
    vals = np.zeros(k, dtype=np.int64)
    cnts = np.zeros(k, dtype=np.int64)
    for i in range(k - 1, -1, -1):
        if nv > 0 and vals[nv - 1] == d[i]:
            cnts[nv - 1] += 1
        else:
            vals[nv] = d[i]
            cnts[nv] = 1
            nv += 1
    # usable values: v <= smax - 1
    nu = 0
    top = np.zeros(nv, dtype=np.int64)
    for i in range(nv):
        if vals[i] <= smax - 1:
            t = cnts[i] - (1 if vals[i] == d1 else 0)
            top[i] = t
            nu = i + 1
    if nu == 0:
        return True
    c = np.zeros(nu, dtype=np.int64)
    B = np.zeros(k, dtype=np.int64)
    R = np.zeros(k, dtype=np.int64)
    while True:
        # odometer step
        i = 0
        while i < nu:
            c[i] += 1
            size = 0
            for j in range(nu):
                size += c[j]
            if c[i] <= top[i] and size <= smax:
                break
            c[i] = 0
            i += 1
        if i == nu:
            return True
        size = 0
        tot = 0
        mx = 0
        for j in range(nu):
            size += c[j]
            tot += c[j] * vals[j]
            if c[j] > 0:
                mx = vals[j]
        if size < 2 or tot % 2 == 1 or mx > size - 1:
            continue
        nb = 0
        for j in range(nu - 1, -1, -1):
            for _ in range(c[j]):
                B[nb] = vals[j]
                nb += 1
        if not graphical(B, nb):
            continue
        nr = 0
        for j in range(nv - 1, -1, -1):
            left = cnts[j] - (c[j] if j < nu else 0)
            for _ in range(left):
                R[nr] = vals[j]
                nr += 1
        if graphical(R, nr):
            return False


@njit(cache=True)
def count_top(N, a, one):
    """Partitions of N - one with parts in [2, a], first part a, then `one` extra 1.
    Returns (graphical count, not-forcibly-connected count)."""
    T = N - one
    k_max = N // 2 + 2
    d = np.zeros(k_max, dtype=np.int64)
    g = 0
    nfc = 0
    if a > T or a < 2:
        return 0, 0
    # iterative DFS: position pos, remaining rem, part bound
    d[0] = a
    pos = 1
    rem = T - a
    pref = a
    # stack of current choice at each pos
    choice = np.zeros(k_max, dtype=np.int64)
    rems = np.zeros(k_max, dtype=np.int64)
    prefs = np.zeros(k_max, dtype=np.int64)
    rems[1] = rem
    prefs[1] = pref
    choice[1] = min(a, rem) + 1
    while pos >= 1:
        rem = rems[pos]
        if rem == 0:
            # leaf: d[0..pos-1] (+ one)
            k = pos
            if one == 1:
                d[k] = 1
                k += 1
            if graphical(d, k):
                g += 1
                if not forcibly_connected(d, k):
                    nfc += 1
            pos -= 1
            continue
        c = choice[pos] - 1
        if c < 2 or (rem - c != 0 and rem - c < 2):
            # try smaller part satisfying rem - c == 0 or >= 2
            while c >= 2 and rem - c == 1:
                c -= 1
            if c < 2:
                pos -= 1
                continue
        choice[pos] = c
        # EG prefix pruning: sum_{i<=r} d_i <= r(r-1) + remaining sum
        r = pos + 1
        newpref = prefs[pos] + c
        if newpref > r * (r - 1) + (rem - c) + one:
            continue
        d[pos] = c
        pos += 1
        rems[pos] = rem - c
        prefs[pos] = newpref
        choice[pos] = min(c, rem - c) + 1
    return g, nfc


@njit(parallel=True, cache=True)
def count(N):
    tops = N
    G = np.zeros(tops + 1, dtype=np.int64)
    X = np.zeros(tops + 1, dtype=np.int64)
    for a in prange(2, tops + 1):
        g0, x0 = count_top(N, a, 0)
        g1, x1 = count_top(N, a, 1)
        G[a] = g0 + g1
        X[a] = x0 + x1
    return G.sum(), X.sum()


def main():
    n0, n1 = int(sys.argv[1]), int(sys.argv[2])
    dst = Path(__file__).resolve().parents[1] / "data" / "math" / "deficit_fast.json"
    out = json.loads(dst.read_text()) if dst.exists() else {}
    for n in range(n0, n1 + 1):
        t = time.time()
        g, x = count(2 * n)
        out[str(n)] = {"G": int(g), "N1": int(x)}
        dst.write_text(json.dumps(out, indent=0))
        print(f"n={n} G={g} N1={x} {time.time()-t:.1f}s", flush=True)


if __name__ == "__main__":
    main()
