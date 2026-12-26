"""Infinite families of orders n = m q split into squares of Hamilton cycles, from one finite certificate per m.

Statement checked here for each m of proofs/hamilton-squares/familias.json: for every prime q >= q0, q not dividing m, such that the
doubling cycle of 1 in {1..(q-1)/2} has even length L >= niv, K_{m q} splits into squares of Hamilton cycles.
L is even exactly when 4 | ord_q(2) (every q = 5 mod 8). The points are Z_q x Z_m. The proof is in the paper and in Lean, HamiltonSquares/Family.lean and Family6.lean.

    python tools/hamilton_familia.py certificado          check the finite conditions, which do not depend on q
    python tools/hamilton_familia.py verificar 9 29 37    build K_{9*29}, K_{9*37} and check them edge by edge
    python tools/hamilton_familia.py producto 13 17 29    K_{29*13*17}, for certificates marked "buena"
    python tools/hamilton_familia.py lean 9 13 21         write HamiltonSquares/Family9.lean, ... from the certificates (21: six levels)
"""
import json
import sys
from functools import lru_cache
from math import gcd
from pathlib import Path

import numpy as np

DATA = Path(__file__).resolve().parents[1] / "proofs" / "hamilton-squares" / "familias.json"
LEAN = DATA.parent / "HamiltonSquares"


def familias():
    return {c["m"]: c for c in json.loads(DATA.read_text(encoding="utf-8"))}


def primo(n):
    return n > 1 and all(n % p for p in range(2, int(n**0.5) + 1))


def doblado(q):
    """length of the doubling cycle of 1 modulo sign"""
    a, L = 2 % q, 1
    while a not in (1, q - 1):
        a, L = 2 * a % q, L + 1
    return L


@lru_cache(None)
def vueltas(t, m, q):
    """slopes along q columns for each strand of the odd cycle t: once round it, plus steps to and fro over its first edges,
    with every strand's sum prime to m; None if there is no such choice"""
    n = len(t)
    if n == 1:
        return [[t[0]] * q] if gcd(q * t[0], m) == 1 else None
    if q < n:
        return None
    S, h = sum(t), (q - n) // 2
    edge = [[t[(i + d) % n] + t[(i + d + 1) % n] for d in range(3)] for i in range(n)]
    for x in range(min(h, m) + 1):
        for y in range(min(h - x, m) + 1):
            z = h - x - y
            if all(gcd(S + x * g[0] + y * g[1] + z * g[2], m) == 1 for g in edge):
                w = [0, 1] * x + [0] + [1, 2] * y + [1] + [2, 3 % n] * z + list(range(2, n))
                return [[t[(i + p) % n] for p in w] for i in range(n)]
    return None


def cubre(cyc, m):
    """slopes used by a list of odd cycles, and slopes used at the double distance"""
    J = [a for t in cyc for a in t]
    K = [(t[i] + t[(i + 1) % len(t)]) % m for t in cyc for i in range(len(t))]
    return J, K


def certificado(c):
    """the finite conditions; raises AssertionError. Returns the least q0 found for the slope sums"""
    m, w, X, R, F = c["m"], c["w"], c["X"], c["rectos"], c["completo"]
    niv = c["niv"]
    assert m % 4 == 1 and abs(w) & (abs(w) - 1) == 0 and w
    assert sorted(y for _, y in X) == list(range(m))
    used = {0: set(), **{2**i: set() for i in range(niv)}}
    Y = X + [[X[0][0] + w, X[0][1]], [X[1][0] + w, X[1][1]]]
    for i in range(m):
        for d in (1, 2):
            a, b = Y[i + d][0] - Y[i][0], (Y[i + d][1] - Y[i][1]) % m
            if a < 0:
                a, b = -a, -b % m
            if a == 0:
                b = min(b, m - b)
                assert b
            assert a in used and b not in used[a]
            used[a].add(b)
    assert used[0] == set(range(1, (m + 1) // 2))
    todo = set(range(m))
    prev = []
    for i in range(niv):
        J, K = cubre([t for v, t in R if v == i], m)
        assert sorted(J + prev + list(used[2**i])) == list(range(m))
        prev = K
    assert not prev
    J, K = cubre(F, m)
    assert sorted(J) == sorted(K) == sorted(todo)
    cyc = {tuple(t) for _, t in R} | {tuple(t) for t in F}
    assert all(len(t) % 2 for t in cyc)
    bad = max(9, max(map(len, cyc)) - 2)      # below 11 the distances 1, 2, 4, 8 may coincide
    top = max(map(len, cyc)) + 2 * m
    for q in range(3, top + 2 * m, 2):        # q -> q + 2m repeats m more steps over one edge: same sums modulo m
        if gcd(q, m) == 1 and not all(vueltas(t, m, q) for t in cyc):
            bad = max(bad, q)
    assert bad < top
    if c["buena"]:
        one = [t[0] for v, t in R if v == 0 and len(t) == 1]
        four = [t[0] for v, t in R if v == 2 and len(t) == 1]
        assert any(4 * a % m in four for a in one)
    return bad + 2


def recto(step, f, q, m):
    """straight square: columns 0, step, 2 step..., slope f[t] at the t-th step"""
    y, h = 0, []
    for t in range(q * m):
        h.append((step * t % q) * m + y)
        y = (y + f[t % q]) % m
    return h


def niveles(c, q):
    """threads and straight squares on the distances 1, 2, 4, ... of Z_q"""
    m, w = c["m"], c["w"]
    H = [[((x + r * w) % q) * m + (y + a) % m for r in range(q) for x, y in c["X"]] for a in range(m)]
    return H + [recto(2**i, f, q, m) for i, t in c["rectos"] for f in vueltas(tuple(t), m, q)]


def orden(c, q):
    """K_{mq} for a prime q"""
    m, niv, L = c["m"], c["niv"], doblado(q)
    assert primo(q) and gcd(q, m) == 1 and L % 2 == 0 and L >= niv
    H, seen = niveles(c, q), set()
    for d in range(1, q // 2 + 1):
        if d in seen:
            continue
        cyc, e = [], d
        while min(e, q - e) not in seen:
            seen.add(min(e, q - e))
            cyc.append(e)
            e = 2 * e % q
        for i in range(niv if d == 1 else 0, L, 2):
            H += [recto(cyc[i], f, q, m) for t in c["completo"] for f in vueltas(tuple(t), m, q)]
    return H


def producto(c, H, n):
    """K_{mn} from a decomposition H of K_n that contains the squares of C and of 4C, C in its cyclic order"""
    m = c["m"]
    P = {tuple(h) for h in map(normal, H)}
    C = next(h for h in H if tuple(normal([h[4 * i % n] for i in range(n)])) in P)
    D = tuple(normal([C[4 * i % n] for i in range(n)]))
    out = [[C[v // m] * m + v % m for v in h] for h in niveles(c, n)]
    for h in H:
        if normal(h) != normal(C) and tuple(normal(h)) != D:
            out += [[h[v // m] * m + v % m for v in recto(1, f, n, m)] for t in c["completo"] for f in vueltas(tuple(t), m, n)]
    return out


def normal(h):
    i = h.index(0)
    h = h[i:] + h[:i]
    return h if h[1] < h[-1] else [h[0]] + h[:0:-1]


def correcta(H, n):
    """every cycle visits all points once and every pair is covered exactly once"""
    if len(H) * 4 != n - 1 or any(sorted(h) != list(range(n)) for h in H):
        return False
    M = np.zeros((n, n), np.int8)
    for h in np.array(H):
        for d in (1, 2):
            u = np.roll(h, -d)
            M[h, u] += 1
            M[u, h] += 1
    np.fill_diagonal(M, 1)
    return bool((M == 1).all())


def cyc(t, m):
    return f"⟨{len(t) - 1}, (![{', '.join(map(str, t))}] : Fin {len(t)} → Fin {m})⟩"


def lst(L, m):
    return "[" + ",\n    ".join(cyc(t, m) for t in L) + "]"


def lean(c):
    """the Lean file HamiltonSquares/Family<m>.lean with the data of the certificate (only niv = 4)"""
    m, X, w = c["m"], c["X"], c["w"]
    assert c["niv"] == 4
    nx, pv, st = [0] * m, [0] * m, [0] * m
    for i, (x, y) in enumerate(X):
        x2, y2 = X[i + 1] if i + 1 < m else (X[0][0] + w, X[0][1])
        nx[y % m], pv[y2 % m], st[y % m] = y2 % m, y % m, x2 - x

    def v(a):
        return ", ".join(map(str, a))

    L = [[t for i, t in c["rectos"] if i == j] for j in range(3)]
    assert all(i < 3 for i, _ in c["rectos"])
    return f"""import HamiltonSquares.Family

namespace HamiltonSquares

/-! # The family `{m} q` -/

def thr{m} : Thread {m} where
  nxt := (![{v(nx)}] : Fin {m} → Fin {m})
  prv := (![{v(pv)}] : Fin {m} → Fin {m})
  stp := (![{v(st)}] : Fin {m} → ℤ)

def one{m} : List (Cyc {m}) := {lst(L[0], m)}
def two{m} : List (Cyc {m}) := {lst(L[1], m)}
def four{m} : List (Cyc {m}) := {lst(L[2], m)}
def rest{m} : List (Cyc {m}) := {lst(c["completo"], m)}

set_option maxRecDepth 100000 in
theorem cert{m} : Cert thr{m} ({w}) one{m} two{m} four{m} rest{m} where
  thread := by decide +kernel
  adv := by decide +kernel
  cyc := by decide +kernel
  count := by decide +kernel
  d0 := by decide +kernel
  d1 := by decide +kernel
  d2 := by decide +kernel
  d4 := by decide +kernel
  d8 := by decide +kernel
  full := by decide +kernel

/-- **Theorem.** `K_{{{m}q}}` splits into squares of Hamilton cycles for every prime `q ≥ 11` that does
not divide {m} and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_{m}_mul {{q : ℕ}} (hp : q.Prime) (h11 : 11 ≤ q) (hq : q.Coprime {m})
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec ({m} * q) :=
  cert{m}.sqDec hp h11 hq h4

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_{m}_mul
"""


def lean6(c, B=10, N=21):
    """the Lean file HamiltonSquares/Family<m>.lean for a certificate with six levels (m = 21)"""
    m, X, w = c["m"], c["X"], c["w"]
    assert c["niv"] == 6
    nx, pv, st = [0] * m, [0] * m, [0] * m
    for i, (x, y) in enumerate(X):
        x2, y2 = X[i + 1] if i + 1 < m else (X[0][0] + w, X[0][1])
        nx[y % m], pv[y2 % m], st[y % m] = y2 % m, y % m, x2 - x

    def v(a):
        return ", ".join(map(str, a))

    assert all(i < 5 for i, _ in c["rectos"])
    L = [[t for i, t in c["rectos"] if i == j] for j in range(5)]
    names = ["one", "two", "four", "eight", "sixteen"]
    defs = "\n".join(f"def {k}{m} : List (Cyc {m}) := {lst(t, m)}" for k, t in zip(names, L))
    args = " ".join(f"{k}{m}" for k in names)
    return f"""import HamiltonSquares.Family6

namespace HamiltonSquares

/-! # The family `{m} q`, with six levels -/

def thr{m} : Thread {m} where
  nxt := (![{v(nx)}] : Fin {m} → Fin {m})
  prv := (![{v(pv)}] : Fin {m} → Fin {m})
  stp := (![{v(st)}] : Fin {m} → ℤ)

{defs}
def rest{m} : List (Cyc {m}) := {lst(c["completo"], m)}

set_option maxRecDepth 100000 in
theorem cert{m} : Cert6 thr{m} ({w}) {B} {N} {args} rest{m} where
  thread := by decide +kernel
  adv := by decide +kernel
  cyc := by decide +kernel
  count := by decide +kernel
  d0 := by decide +kernel
  d1 := by decide +kernel
  d2 := by decide +kernel
  d4 := by decide +kernel
  d8 := by decide +kernel
  d16 := by decide +kernel
  d32 := by decide +kernel
  full := by decide +kernel

/-- **Theorem.** `K_{{{m}q}}` splits into squares of Hamilton cycles for every prime `q ≥ 23` that does
not divide {m} and such that 4 divides the order of 2 modulo `q`. -/
theorem sqDec_{m}_mul {{q : ℕ}} (hp : q.Prime) (h23 : 23 ≤ q) (hq : q.Coprime {m})
    (h4 : 4 ∣ orderOf (2 : ZMod q)) : SqDec ({m} * q) :=
  cert{m}.sqDec hp h23 (by omega) hq h4

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_{m}_mul
"""


if __name__ == "__main__":
    F = familias()
    arg = [int(x) for x in sys.argv[2:]]
    if sys.argv[1] == "certificado":
        for m, c in F.items():
            print("m", m, "niveles", c["niv"], "correcto; q0 =", certificado(c), "buena" if c["buena"] else "")
    elif sys.argv[1] == "lean":
        for m in arg:
            text = lean6(F[m]) if F[m]["niv"] == 6 else lean(F[m])
            (LEAN / f"Family{m}.lean").write_text(text, encoding="utf8", newline="\n")
    elif sys.argv[1] == "verificar":
        for q in arg[1:]:
            print("K_%d" % (arg[0] * q), correcta(orden(F[arg[0]], q), arg[0] * q), flush=True)
    else:
        n, H = arg[0] * arg[-1], orden(F[arg[0]], arg[-1])
        for m in arg[1:-1]:
            H, n = producto(F[m], H, n), n * m
        print("K_%d" % n, correcta(H, n))
