"""Checks of the paper: the first three theorems, with the pairs that attain the maximum, on all the pairs of short words,
and the table. It uses only Python and only the definitions.

    python checks.py          a few seconds
"""
import re
import sys
from itertools import combinations, permutations, product
from math import pi


def C(u, v, q):
    n = len(u)
    return sum(q ** (n - s) for s in range(1, n) if u[s:] == v[:n - s])


def constants(q, n):
    """M and D_0 of the paper."""
    M = sum(q ** j for j in range(1, n))
    return M, q ** n + M - sum(q ** j for j in range(1, n - q + 2))


def compare(q, n):
    """All the pairs of words of length n with C(B,B) > C(A,A). Returns how many there are."""
    words = list(product(range(q), repeat=n))
    own = {w: C(w, w, q) for w in words}
    M, D0 = constants(q, n)
    pairs, best, best_full = 0, set(), set()
    for b in words:
        for a in words:
            x = own[b] - own[a]
            if x <= 0:
                continue
            pairs += 1
            D = q ** n + own[a] + own[b] - C(a, b, q) - C(b, a, q)
            assert D > 0 and q ** n * x * x <= M * M * D, (q, a, b)
            if q ** n * x * x == M * M * D:
                best.add((a, b))
            if n >= q - 1 and len(set(a + b)) == q:
                assert D0 * x * x <= M * M * D, (q, a, b)
                if D0 * x * x == M * M * D:
                    best_full.add((a, b))
    assert best == {(a, (c,) * n) for c in range(q) for d in range(q) if d != c
                    for a in ((c,) * (n - 1) + (d,), (d,) + (c,) * (n - 1))}, (q, n)
    if n >= q - 1:
        run = n - q + 1
        assert best_full == {(a, (c,) * n) for c in range(q) for w in permutations(set(range(q)) - {c})
                             for a in ((c,) * run + w, w + (c,) * run)}, (q, n)
    return pairs


def large(n, q):
    """Theorem 3: the pairs that use the q letters, with q >= n + 2. B is taken up to the names of its letters."""
    d, best, most = q - n, set(), (0, 1)
    K = sum(q ** (n - d * j) for j in range(1, n) if d * j < n)
    for b in product(range(q), repeat=n):
        if any(x > max(b[:i], default=-1) + 1 for i, x in enumerate(b)):
            continue
        rest, own = set(range(q)) - set(b), C(b, b, q)
        if len(rest) > n:
            continue
        for a in product(range(q), repeat=n):
            if not rest <= set(a):
                continue
            x = own - C(a, a, q)
            if q >= 2 * n:
                assert own == C(a, a, q) == 0
            elif x > 0:
                D = q ** n + C(a, a, q) + own - C(a, b, q) - C(b, a, q)
                assert (q ** n + K) * x * x <= K * K * D
                if d not in {s for s in range(1, n) if b[s:] == b[:n - s]}:
                    assert (q - 1) * x < q ** (n - d) <= K
                    assert 9 * (q ** n + K) * x * x < 2 * q ** n * K * K < 6 * K * K * D
                if (q ** n + K) * x * x == K * K * D:
                    best.add((a, b))
    block = tuple(i % d for i in range(n))
    assert best == ({(a, block) for a in permutations(range(d, q))} if q < 2 * n else set()), (n, q)
    return True


LARGE = ((2, 4), (3, 5), (3, 6), (4, 6), (4, 7), (4, 8))


def main(last={2: 8, 3: 5, 4: 4, 5: 3}):
    pairs = sum(compare(q, n) for q in last for n in range(2, last[q] + 1))
    print(f"both theorems hold, with the stated equality, for {pairs} pairs of words")
    assert all(large(*p) for p in LARGE)
    print("the third theorem holds for (l, q) in", *LARGE)
    assert [first_n(2, 2, 80), first_n(2, 3, 80), first_n(2, 4, 80), first_n(3, 2, 60)] == [3, 13, 27, 11]
    # the words 011, 0111 and 0011 against the constant one, and the pairs obtained by exchanging letters or reversing
    before = {(3, n): "011" for n in range(5, 13)} | {(4, n): "0111" if n < 22 else "0011" for n in range(7, 27)}
    for size, last in ((3, 12), (4, 26)):
        diff = {p: differences(*p, 2, last) for p in combinations(product(range(2), repeat=size), 2)}
        for n in (n for s, n in before if s == size):
            top = max(abs(x[n]) for x in diff.values())
            A = tuple(map(int, before[size, n]))
            other = tuple(1 - x for x in A)
            assert {frozenset(p) for p, x in diff.items() if abs(x[n]) == top} == {
                frozenset(p) for p in ((A, (0,) * size), (A[::-1], (0,) * size), (other, (1,) * size), (other[::-1], (1,) * size))}
    print("the exact differences are the largest ones from the stated n")


def lengths(A, c):
    """The numbers p and r of the paper."""
    p = next(i for i, x in enumerate(A) if x != c)
    return p, next(i for i, x in enumerate(reversed(A)) if x != c)


def differences(A, B, q, last):
    """{n: q^n (P(Alice wins) - P(Bob wins))} for n up to last, exactly, by the distribution of the score."""
    size, K = len(A), q ** len(A)
    a, b = (sum(x * q ** (size - 1 - i) for i, x in enumerate(w)) for w in (A, B))
    state = [[0] * (2 * last + 3) for _ in range(K)]
    for w in range(K):
        state[w][last + (w == a) - (w == b)] = 1
    out = {}
    for n in range(size, last + 1):
        out[n] = sum(sum(row[last + 1:]) - sum(row[:last]) for row in state)
        new = []
        for v in range(K):
            row = [sum(t) for t in zip(*(state[v // q + x * q ** (size - 1)] for x in range(q)))]
            new.append([0] + row[:-1] if v == a else row[1:] + [0] if v == b else row)
        state = new
    return out


def first_n(q, size, last):
    """The first n from which, up to last, the pairs of the first theorem are the only ones with the largest difference."""
    words = list(product(range(q), repeat=size))
    diff = {p: differences(*p, q, last) for p in combinations(words, 2)}
    stated = {frozenset((a, (c,) * size)) for c in range(q) for d in range(q) if d != c
              for a in ((c,) * (size - 1) + (d,), (d,) + (c,) * (size - 1))}
    good = []
    for n in range(size, last + 1):
        top = max(abs(x[n]) for x in diff.values())
        good.append({frozenset(p) for p, x in diff.items() if abs(x[n]) == top} == stated)
    k = good.index(True)
    assert all(good[k:]) and not any(good[:k])
    return size + k


def printed_formulas():
    """The displayed formulas that are not one of the theorems, each one on all the short words."""
    ok = dict.fromkeys(("sets", "limit", "M", "lemma", "six", "two", "three"), True)
    for q, last in ((2, 6), (3, 4), (4, 3)):
        for n in range(2, last + 1):
            M, D0 = constants(q, n)
            ok["M"] &= M * (q - 1) == q ** n - q
            if q > 2 and n > 2:
                ok["six"] &= 6 * (q - 1) * M == 6 * q ** n - 6 * q < (q - 1) * (2 * q ** n + 3 * q ** (n - 1))
            words = list(product(range(q), repeat=n))
            for A in words:
                for B in words:
                    if A == B:
                        continue
                    # the shifts, with the letters numbered from 1 as in the definition
                    theta = {s for s in range(1, n) if all(A[s + i - 1] == B[i - 1] for i in range(1, n - s + 1))}
                    ok["sets"] &= C(A, B, q) == sum(q ** (n - s) for s in theta)
                    D = q ** n + C(A, A, q) + C(B, B, q) - C(A, B, q) - C(B, A, q)
                    x = C(B, B, q) - C(A, A, q)
                    if len(set(B)) == 1:
                        low = q ** n + M - sum(q ** j for j in range(1, max(lengths(A, B[0])) + 1))
                        ok["lemma"] &= D >= low and (D == low or C(A, A, q) > 0)
                    elif x > 0 and q == 2:
                        ok["two"] &= 4 * 2 ** n * x * x < 2 ** n * M * M <= 4 * M * M * D
                    elif x > 0:
                        for E in {q ** n} | ({D0} if n >= q - 1 else set()):
                            ok["three"] &= 9 * E * x * x < E * M * M < 3 * q ** n * M * M < 9 * M * M * D
    # the asymptotic formula: the error times n stays bounded when n grows
    for A, B in (("01", "00"), ("001", "000"), ("010", "000"), ("011", "010")):
        A, B = tuple(map(int, A)), tuple(map(int, B))
        D = 2 ** len(A) + C(A, A, 2) + C(B, B, 2) - C(A, B, 2) - C(B, A, 2)
        x = C(B, B, 2) - C(A, A, 2)
        real = differences(A, B, 2, 400)
        ok["limit"] &= all(abs(real[n] / 2 ** n - x / (2 * (pi * D * n) ** .5)) * n < 1 for n in (100, 200, 400))
    return ok


def check(F):
    """The displayed formulas, the two maxima and the table of the paper, from the definitions."""
    main({2: 6, 3: 4, 4: 3, 5: 3})
    ok = printed_formulas()
    F.exactly(r"C(U,V) =\sum", r"C(U,V)=\sum_{s\in\Theta(U,V)}q^{\ell-s}", ok["sets"])
    # D(A,B) is printed in two lines
    F.exactly(r"D(A,B) =q^\ell", r"D(A,B)=q^\ell+C(A,A)+C(B,B)", ok["limit"])
    F.exactly(r"-C(A,B)-C(B,A).", r"-C(A,B)-C(B,A)", ok["limit"])
    F.exactly(r"\delta_n=", r"\delta_n=\frac{C(B,B)-C(A,A)}{2\sqrt{\pi D(A,B)\,n}}+O(n^{-1})", ok["limit"])
    F.defines(r"\mu(A,B)=\frac")
    F.exactly(r"M=\sum", r"M=\sum_{j=1}^{\ell-1}q^j=\frac{q^\ell-q}{q-1}", ok["M"])
    F.exactly(r"\mu(A,B)\le\frac", r"\mu(A,B)\le\frac{M}{2\,q^{\ell/2}}", True)  # main() stops if it fails
    F.exactly(r"D_0=q^\ell+M", r"D_0=q^\ell+M-\sum_{j=1}^{m}q^j", True)
    F.exactly(r"D(A,B)\ge q^\ell+M", r"D(A,B)\ge q^\ell+M-\sum_{j=1}^{\max(p,r)}q^j", ok["lemma"])
    F.exactly(r"6(q-1)M", r"6(q-1)M=6q^\ell-6q<(q-1)(2q^\ell+3q^{\ell-1})", ok["six"])
    F.exactly(r"4\cdot2^\ell x^2", r"4\cdot2^\ell x^2<2^\ell M^2\le4M^2D(A,B)", ok["two"])
    F.exactly(r"K=\sum", r"K=\sum_{1\le j<\ell/d}q^{\ell-dj}", True)  # main() stops if large() fails
    F.exactly(r"(q-1)x\le", r"(q-1)x\le(q-1)\sum_{j=1}^{\ell-d-1}q^j<q^{\ell-d}\le K", True)
    F.exactly(r"9(q^\ell+K)x^2", r"9(q^\ell+K)x^2<2q^\ell K^2<6K^2D(A,B)", True)
    F.exactly(r"9Ex^2", r"9Ex^2<EM^2<3q^\ell M^2<9M^2D(A,B)", ok["three"])

    import importlib.util
    from pathlib import Path

    spec = importlib.util.spec_from_file_location("threshold", Path(__file__).with_name("threshold.py"))
    t = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(t)
    t.formulas()  # it stops if one of them fails, and so does the next one
    t.comparisons()
    integral = r"\int_{-\infty}^{\infty}"
    F.exactly(r"J_q(x)=\frac1{2\pi}", r"J_q(x)=\frac1{2\pi}" + integral + r"(e^{-\frac{4x}{\alpha^2(1+s^2)}}-e^{-\frac{4x}{\alpha^2+\beta^2s^2}})\frac{ds}{1+s^2}", True)
    F.exactly(r"\lim_{\ell\to\infty}", r"\lim_{\ell\to\infty}\frac{n_0(q,\ell)}{q^\ell}=x_q", all(t.n0(q, 4) / q ** 4 - t.x_q(q) < .05 for q in t.TABLE))
    F.exactly(r"4H =(", r"4H=(1+w+2c_{AA})(1-w+2c_{BB})-4c_{AB}c_{BA}", True)
    F.exactly(r"\mathcal E =1", r"\mathcal E=1+c_{AA}+c_{BB}-c_{AB}-c_{BA}", True)
    F.exactly(r"\varphi_nX^n=1", r"(1-X+\frac{X^\ell}{q^\ell}\frac{\mathcal E}{H})\sum_{n\ge0}\varphi_nX^n=1", True)
    F.exactly(r"2\pi\Phi_{g,T}(y) =", r"2\pi\Phi_{g,T}(y)=F(1+g)-F(1-g)", True)
    F.exactly(r"F(b) =", r"F(b)=" + integral + r"e^{-\frac{4y}{T^2+b^2s^2}}\frac{ds}{1+s^2}", True)
    F.exactly(r"\delta_n-\Phi_{g,T}", r"|\delta_n-\Phi_{g,T}(nE/q^\ell)|\le\frac{L(\ell+4)}n", True)
    F.exactly(r"\sqrt n\delta_n\to", r"\sqrt n\delta_n\to\frac{C(B,B)-C(A,A)}{2\sqrt{\pi D(A,B)}}", t.fixed_length())
    F.exactly(r"\kappa=", r"\kappa=\frac{q^{-\ell}E}{H(1)}", True)
    F.exactly(r"H(1)=", r"H(1)=\tau^2+i\tau g+(T^2-g^2)/4", True)
    F.exactly(r"J_q(ex)<", r"J_q(ex)<J_q(x)\text{if }x>x_q\text{ and }e\ge1+\tfrac1q", True)
    F.exactly(r"\Phi_{g,T}(xE)\le\Phi", r"\Phi_{g,T}(xE)\le\Phi_{h,1+h}(ex)", True)
    F.exactly(r"e=\frac{(1+h)", r"e=\frac{(1+h)^2E}{T^2}", True)
    F.exactly(r"\Phi_{g,T}(y) =\frac{4y}", r"\Phi_{g,T}(y)=\frac{4y}\pi" + integral.replace(r"{\infty}", r"\infty") + r"\frac{va_g(v)}{(T^2+v^2)^2}e^{-\frac{4y}{T^2+v^2}}dv", True)
    F.exactly(r"a_g(v) =", r"a_g(v)=\arctan\frac v{1-g}-\arctan\frac v{1+g}", True)

    spec = importlib.util.spec_from_file_location("phases", Path(__file__).with_name("phases.py"))
    sys.modules["threshold"] = t  # the third program imports the second one by its name
    p = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(p)
    places, order2 = p.constants() and p.rounded() and p.whole() and p.between(), p.second()
    inf = r"\int_{-\infty}^\infty"
    F.exactly(r"\nu_j=", r"\nu_j=x_jq^\ell+a_j\ell+b_j", places)
    F.exactly(r"\mathcal L[f]=", r"\mathcal L[f]=\frac1{\pi i}" + inf + r"f(\tau)\frac{\tau\,d\tau}{\tau^2+\frac14}", order2)
    F.exactly(r"\delta_n=J_q(e_jx)", r"\delta_n=J_q(e_jx)+q^{-\ell}(\ell P_j(x)+W_j(x)+o(1))", order2)
    F.exactly(r"P_j(x) =-", r"P_j(x)=-\frac{d}{dx}(x\,\frac{d}{dx}J_q(e_jx))", order2)
    F.exactly(r"W_j(x) =", r"W_j(x)=\mathcal L[((\sigma_jk-q\gamma^2e_jkm)(1-yk)", order2)  # printed in two lines
    F.exactly(r"-e_jk+", r"-e_jk+\tfrac12e_jyk^2-q\gamma\,ykm)e^{-yk}]", order2)
    F.exactly(r"a_j =1+", r"a_j=1+x_jD_j''(x_j)/D_j'(x_j)", places)
    F.exactly(r"b_j =", r"b_j=(W_{j+1}(x_j)-W_j(x_j))/D_j'(x_j)", places)

    def word(row):
        return tuple(map(int, re.sub(r"\D", "", str(row["A"]))))

    def number(x):
        return float(re.sub(r"[^\d.]", "", str(x)))

    def values(row):
        q, A = int(number(row["q"])), word(row)
        B = (1,) * len(A)
        D = q ** len(A) + C(A, A, q) + C(B, B, q) - C(A, B, q) - C(B, A, q)
        return D, (C(B, B, q) - C(A, A, q)) / (2 * D ** .5)

    def is_extremal(row):
        q, A = int(number(row["q"])), word(row)
        m = len(A) - q + 1
        return A[:m] == (1,) * m and sorted(A[m:]) == list(range(2, q + 1))

    F.table(1, r"\ell", lambda row: len(word(row)) == int(number(row[r"\ell"])))
    F.table(1, "A", is_extremal)
    F.table(1, "D_0", lambda row: values(row)[0] == constants(int(number(row["q"])), len(word(row)))[1] == int(number(row["D_0"])))
    F.table(1, r"\mu", lambda row: abs(values(row)[1] - number(row[r"\mu"])) < 6e-6)

    row_q = lambda row: int(number(row["q"]))
    found = {q: [t.n0(q, l) for l in range(first, first + len(values))] for q, (first, values) in t.TABLE.items()}
    F.table(2, r"n_0(q,\ell)", lambda row: [int(x) for x in re.findall(r"\d+", str(row[r"n_0(q,\ell)"]))] == found[row_q(row)])
    F.table(2, r"n_0/q^\ell", lambda row: abs(found[row_q(row)][-1] / row_q(row) ** (t.TABLE[row_q(row)][0] + len(found[row_q(row)]) - 1) - number(row[r"n_0/q^\ell"])) < 6e-5)
    F.table(2, "x_q", lambda row: abs(t.x_q(row_q(row)) - number(row["x_q"])) < 6e-5)
    F.table(3, "j", lambda row: int(number(row["j"])) in range(3))
    for column, i in (("x_j", 0), ("a_j", 1), ("b_j", 2)):
        F.table(3, column, lambda row, column=column, i=i: float(str(row[column]).replace("$", "").replace("\u2212", "-")) == p.CONSTANTS[row_q(row)][int(number(row["j"]))][i])


if __name__ == "__main__":
    main()
