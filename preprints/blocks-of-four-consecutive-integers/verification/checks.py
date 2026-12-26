"""Check the formulas and the steps of the proof for blocks of four consecutive integers. Standard library only."""

from functools import cache
from math import isqrt, lcm, prod

SQUARES13 = {x * x % 13 for x in range(13)}


def M(n, k):
    return lcm(*range(n + 1, n + k + 1))


def P(n):
    return prod(range(n + 1, n + 5))


def jacobi(a, n):
    assert n > 0 and n % 2
    a %= n
    s = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                s = -s
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            s = -s
        a %= n
    return s if n == 1 else 0


def pell(k):
    """(u_k, v_k): the positive solutions of U^2 - 3V^2 = -2."""
    u, v = 1, 1
    for _ in range(k):
        u, v = 2 * u + 3 * v, u + 2 * v
    return u, v


def UV(t):
    return pell(2 * t)


def power(j, x, y):
    """(x + y sqrt 3)^j as a pair."""
    a, b = 1, 0
    for _ in range(j):
        a, b = a * x + 3 * b * y, a * y + b * x
    return a, b


def square(x):
    return x >= 0 and isqrt(x) ** 2 == x


@cache
def everything():
    out = {}
    out["formula"] = all((6 if n % 3 == 2 else 2) * M(n, 4) == P(n) for n in range(3000))
    out["k2"] = all(M(n, 2) == (n + 1) * (n + 2) for n in range(3000))
    out["V"] = all(P(n) == (n * n + 5 * n + 5) ** 2 - 1 and 4 * (n * n + 5 * n + 5) + 5 == (2 * n + 5) ** 2 for n in range(3000))
    seen, hits = {}, []
    for n in range(20000):
        x = M(n, 4)
        if x in seen:
            hits.append((seen[x], n))
        seen[x] = n
    out["hits"] = hits
    sols = [(U, V) for V in range(1, 3000) for U in [isqrt(3 * V * V - 2)] if U * U == 3 * V * V - 2]
    out["classify"] = sols == [p for p in map(pell, range(12)) if p[1] < 3000]
    out["nine"] = [k for k in range(60) if (4 * pell(k)[0] + 5) % 9 == 0] == [k for k in range(60) if k % 6 in (0, 2)]
    out["step"] = all(UV(t + 1) == (7 * UV(t)[0] + 12 * UV(t)[1], 4 * UV(t)[0] + 7 * UV(t)[1]) for t in range(30))
    rows = []
    for t in range(6):
        U, V = UV(t)
        rows.append((t, (4 * U + 5) % 13, (4 * V + 5) % 13))
    out["rows"] = rows
    out["period"] = all((UV(t + 6)[0] - UV(t)[0]) % 13 == 0 and (UV(t + 6)[1] - UV(t)[1]) % 13 == 0 for t in range(40))
    out["allowed"] = [t for t, x, y in rows if x in SQUARES13 and y in SQUARES13] == [0, 1, 3]
    # Case of odd t >= 3.
    A = []
    for r in range(6):
        a, b = power(2 ** r, 7, 4)
        A.append(a)
        assert a == power(2 ** (r + 1), 2, 1)[0]
        assert jacobi(-39, a) == -1
        if r:
            assert a % 8 == 1 and a % 39 == 19 and a % 13 == 6 and a % 3 == 1
    out["fixed"] = (2 * 19 * 19 - 1) % 39 == 19 and (2 * 1 - 1) % 8 == 1 and A[0] == 7
    odd = True
    for t in range(3, 400, 2):
        d, r = (t - 1) // 2, 0
        while d % 2 == 0:
            d, r = d // 2, r + 1
        a = A[r] if r < len(A) else power(2 ** r, 7, 4)[0]
        V = UV(t)[1]
        odd &= (V + 11) % a == 0 and (4 * V + 5 + 39) % a == 0
    for j in range(1, 8):
        a = power(j, 7, 4)[0]
        odd &= all((UV(s + 2 * j)[1] + UV(s)[1]) % a == 0 for s in range(12))
    out["odd"] = odd
    # Case of t divisible by 3.
    three = True
    for r in range(1, 4):
        L = 3 ** r
        c, e = power(L, 2, 1)
        b = 2 * c * e
        Mm = 4 * e * e + 1
        f1, f2 = (2 * c - 1) // 3, 2 * c + 1
        three &= c * c - 3 * e * e == 1 and power(L, 7, 4) == (2 * c * c - 1, b) and L % 12 in (3, 9)
        three &= 3 * Mm == (2 * c - 1) * (2 * c + 1) and Mm == f1 * f2 and (2 * c - 1) % 3 == 0
        three &= (b - e) % f1 == 0 and (b + e) % f2 == 0 and (3 + 4 * e) * (3 - 4 * e) == 13 - 4 * Mm
        three &= c % 13 == 0 and e % 13 in (2, 11) and f1 % 13 == 4 and f2 % 13 == 1 and (3 + 4 * e) % 13 in (8, 11)
        three &= jacobi(3 + 4 * e, Mm) == -1 and jacobi(3 + 4 * b, Mm) == -1 and jacobi(3 - 4 * b, Mm) == -1
        three &= jacobi(3 + 4 * e, f2) == jacobi(3 - 4 * e, f2)
        for q in range(1, 40):
            if q % 3:
                V = UV(L * q)[1]
                sign = 1 if q % 3 == 1 else -1
                three &= (2 * V + 1 - 2 * sign * b) % Mm == 0 and (4 * V + 5 - (3 + 4 * sign * b)) % Mm == 0
    out["three"] = three
    out["t1"] = UV(1) == (19, 11) and 4 * 19 + 5 == 9 ** 2 and 4 * 11 + 5 == 7 ** 2
    out["small"] = [t for t in range(200) if square(4 * UV(t)[0] + 5) and square(4 * UV(t)[1] + 5)] == [0, 1]
    return out


def ok():
    x = everything()
    return all(v for k, v in x.items() if k not in ("hits", "rows")) and x["hits"] == [(1, 2)]


def check(F):
    x = everything()
    good = ok()
    F.exactly("2M(n,4)", r"2M(n,4)=P(n)\quad\text{if }n\not\equiv2\pmod3,", x["formula"])
    F.exactly("6M(n,4)", r"6M(n,4)=P(n)\quad\text{if }n\equiv2\pmod3.", x["formula"])
    F.exactly("V^2-1", r"P(n)=V^2-1,", x["V"])
    F.exactly("V=n^2", r"V=n^2+5n+5.", x["V"])
    F.exactly("U^2-3V^2", r"U^2-3V^2=-2.", good)
    F.exactly("u_{k+1}", r"u_{k+1}=2u_k+3v_k,", x["classify"])
    F.exactly("v_{k+1}", r"v_{k+1}=u_k+2v_k.", x["classify"])
    F.exactly("4U+5", r"4U+5=(2m+5)^2,", x["V"])
    F.exactly("4V+5", r"4V+5=(2n+5)^2.", x["V"])
    F.exactly("U_{t+1}", r"U_{t+1}=7U_t+12V_t,", x["step"])
    F.exactly("V_{t+1}", r"V_{t+1}=4U_t+7V_t.", x["step"])
    F.exactly("V_{s+2j}", r"V_{s+2j}\equiv-V_s\pmod{a_j}.", x["odd"])
    F.exactly("4V_t+5\\equiv-39", r"4V_t+5\equiv-39\pmod a.", x["odd"])
    F.exactly("\\bigl(\\tfrac{-39}", r"\bigl(\tfrac{-39}a\bigr)=\bigl(\tfrac a3\bigr)\bigl(\tfrac a{13}\bigr)=\bigl(\tfrac6{13}\bigr)=-1.", x["odd"])
    F.exactly("3N=", r"3N=(2c-1)(2c+1)=3f_1f_2,", x["three"])
    F.exactly("13-4N", r"(3+4e)(3-4e)=13-4N.", x["three"])
    F.exactly("4V_t+5\\equiv3", r"4V_t+5\equiv3\pm4b\pmod N,", x["three"])
    F.exactly("\\tfrac{3+4e}N", r"\bigl(\tfrac{3+4e}N\bigr)=\bigl(\tfrac N{3+4e}\bigr)=\bigl(\tfrac{13}{3+4e}\bigr)=\bigl(\tfrac{3+4e}{13}\bigr)=-1,", x["three"])
    F.exactly("\\tfrac{3\\pm4b}N", r"\bigl(\tfrac{3\pm4b}N\bigr)=\bigl(\tfrac{3\pm4e}{f_1}\bigr)\bigl(\tfrac{3\mp4e}{f_2}\bigr)=\bigl(\tfrac{3+4e}{f_1}\bigr)\bigl(\tfrac{3+4e}{f_2}\bigr)=-1.", x["three"])
    rows = iter(x["rows"]), iter(x["rows"]), iter(x["rows"])
    F.table(1, "t", lambda f: f["t"] == next(rows[0])[0])
    F.table(1, "4U_t+5", lambda f: f["4U_t+5"] == next(rows[1])[1])
    F.table(1, "4V_t+5", lambda f: f["4V_t+5"] == next(rows[2])[2])
    for v in (60, 4, 13, 19, 1975, 420, 20000, 11, 81, 49, 97, 7, 39, 9, 8, 0, 12, 16, 5):
        F.number(v, "values of the proof and of the checks")
    assert good


def main():
    x = everything()
    print("collisions of M(n,4) for n < 20000:", x["hits"])
    print("residues mod 13:", x["rows"])
    assert ok()
    print("all checks passed")


if __name__ == "__main__":
    main()
