"""How each value of paper.tex is verified. Python 3 with mpmath only.

    python checks.py          prints the two tables, the coordinates of the figures and the tests
"""
from mpmath import (asin, cos, cosh, cot, coth, findroot, hypot, iv, mp, mpc, mpf, nstr, pi, sin, sinh,
                    sqrt, tanh)

mp.dps = 30
C, A, W = mpf("2.028"), mpf("-0.132"), mpf("0.927")
SIGNS = [("0.01", -1), ("0.09", 1), ("0.22", -1), ("0.5", 1), ("0.81", -1)]


def x_of(t, a=A, w=W):
    """The only x in (0, pi/(2p)) with x cot(px) = t coth(qt + w)."""
    p, q = 1 - a, 1 + a
    m, lo, hi = t * coth(q * t + w), mpf(0), pi / (2 * p)
    for _ in range(110):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mid * cos(p * mid) > m * sin(p * mid) else (lo, mid)
    return lo


def R(t, c=C, a=A, w=W):
    x, T = x_of(t, a, w), (1 + a) * t + w
    return x * sin((1 - a) * x) * cosh(T) + t * cos((1 - a) * x) * sinh(T) - c


def g(y, c=C, a=A, w=W):
    return y * sinh((1 + a) * y - w) - c


def images(c=C, a=A, w=W, n=400):
    """The images with x >= 0 found on the axis and by the zeros of R."""
    p, q = 1 - a, 1 + a
    top = findroot(lambda t: t * coth(q * t + w) - 1 / p, mpf("0.8"))
    out = [mpc(0, findroot(lambda y: g(y, c, a, w), s)) for s in (mpf(2), -top)]
    ts = [top * k / n for k in range(1, n)]
    v = [R(t, c, a, w) for t in ts]
    for i in range(n - 2):
        if v[i] * v[i + 1] < 0:
            t = findroot(lambda s: R(s, c, a, w), (ts[i], ts[i + 1]), solver="anderson", tol=1e-40)
            out.append(mpc(x_of(t, a, w), -t))
    return out


def ratio(z, c=C):
    """b/a of the ellipse with foci +-c through z."""
    s = (abs(z - c) + abs(z + c)) / 2
    return sqrt(s * s - c * c) / s


def equation(z, c=C, a=A, w=W):
    k = z.conjugate()
    return asin(c / k) + 1j * w + a * k - z


def interval_signs():
    """Signs of R at the points of the table, with interval arithmetic on a bracket of x(t)."""
    iv.dps = 30
    p, q, w, c = iv.mpf("1.132"), iv.mpf("0.868"), iv.mpf("0.927"), iv.mpf("2.028")
    for t0, s in SIGNS:
        t = iv.mpf(t0)
        T = q * t + w
        sh, ch = (iv.exp(T) - iv.exp(-T)) / 2, (iv.exp(T) + iv.exp(-T)) / 2
        x0 = x_of(mpf(t0))
        lo, hi = iv.mpf(x0 - mpf(10) ** -15), iv.mpf(x0 + mpf(10) ** -15)
        f = [x * iv.cos(p * x) * sh - t * iv.sin(p * x) * ch for x in (lo, hi)]
        assert f[0].a > 0 and f[1].b < 0, t0
        x = iv.mpf([lo.a, hi.b])
        r = x * iv.sin(p * x) * ch + t * iv.cos(p * x) * sh - c
        assert (r.a > 0 if s > 0 else r.b < 0), t0


def main():
    interval_signs()
    print("table 1")
    for t, s in SIGNS:
        t = mpf(t)
        assert R(t) * s > 0
        print(nstr(t, 3), nstr(x_of(t), 9), nstr(R(t) * 10**5, 4))
    print("axis", [(y, nstr(g(mpf(y)), 4)) for y in ("-0.85", "-0.8", "2", "2.1")])
    assert mpf("0.81") * coth(mpf("0.868") * mpf("0.81") + W) < 1 / mpf("1.132")
    im = images()
    assert len(im) == 6
    print("table 2")
    for z in im:
        assert abs(equation(z)) < 1e-20
        k = z.conjugate()
        d = abs(A - C / (k * k * sqrt(1 - (C / k) ** 2)))
        print(nstr(z.real, 10), nstr(z.imag, 10), "b/a", nstr(ratio(z), 6), "derivative", nstr(d, 6), "magnification", nstr(1 / abs(1 - d * d), 4))
        assert abs(d - 1) > 1e-4 and ratio(z) > mpf("0.025")
    other = images(mpf("2.031"), mpf("-0.134"), mpf("0.93132"))
    print("thickest", len(other), nstr(min(ratio(z, mpf("2.031")) for z in other), 6))
    none = images(w=mpf("0.92"))
    print("source at 0.92i:", 2 * len(none) - 2)
    print("curve", " ".join(f"({float(t):.3f},{float(R(t)*10**4):.3f})" for t in [mpf(k) / 100 for k in range(1, 82)]))


def focal(a, b):
    """Half the distance between the foci: a point of the ellipse on the minor axis is at distance a from each focus."""
    from mpmath import findroot
    return findroot(lambda k: abs(mpc(k, b)) - a, a)


def reduction():
    """The four displayed identities, at points away from the solutions too."""
    p, q, near = 1 - A, 1 + A, lambda u, v: abs(u - v) < 1e-24
    ok = {"arg": True, "im": True, "re": True}
    for x, y in ((mpf("0.3"), mpf("-0.7")), (mpf("1.1"), mpf("0.4")), (mpf("0.9"), mpf("2.2"))):
        z, Y = mpc(x, y), q * y - W
        s = z - 1j * W - A * z.conjugate()
        v = z.conjugate() * sin(s)
        ok["arg"] &= near(s, mpc(p * x, Y))
        ok["im"] &= near(v.imag, x * cos(p * x) * sinh(Y) - y * sin(p * x) * cosh(Y))
        ok["re"] &= near(v.real, x * sin(p * x) * cosh(Y) + y * cos(p * x) * sinh(Y))
    ok["lens"] = all(abs(equation(z)) < 1e-20 for z in images())
    ok["x"] = all(near(x_of(t) * cot(p * x_of(t)), t * coth(q * t + W)) for t in (mpf("0.1"), mpf("0.6")))
    return ok


def small_lobes():
    """|R| < 7e-5 between the first and the third zero, on a grid of 1e-3."""
    v = [R(mpf(k) / 1000) for k in range(40, 301)]
    signs = [a for a, b in zip(v, v[1:]) if a * b < 0]
    return max(abs(x) for x in v) < 7e-5 and len(signs) == 3


def check(F):
    ok = reduction()
    interval_signs()
    assert small_lobes()
    F.exactly(r"\arcsin\frac{c}", r"\zeta=\arcsin\frac{c}{\overline{\zeta}}+\omega+\alpha\overline{\zeta}", ok["lens"])
    F.exactly(r"c^2=a^2", r"c^2=a^2-b^2", abs(focal(mpf(2), mpf(1))**2 - 3) < 1e-24)
    F.exactly(r"px+i(qy-w)", r"\zeta-\omega-\alpha\overline{\zeta}=px+i(qy-w)", ok["arg"])
    F.exactly(r"\sinh Y=y", r"x\cos px\,\sinh Y=y\sin px\,\cosh Y", ok["im"])
    F.exactly(r"\sinh Y=c", r"x\sin px\,\cosh Y+y\cos px\,\sinh Y=c", ok["re"])
    F.exactly(r"x\cot px", r"x\cot px=t\coth T", ok["x"])
    F.exactly(r"R(t)=x\sin", r"R(t)=x\sin px\,\cosh T+t\cos px\,\sinh T-c", ok["re"])
    im = [mpc(s * z.real, z.imag) for z in images() for s in (1, -1)]

    def rounds(printed, value, unit):
        return abs(mpf(str(printed)) - value) <= mpf(unit) / 2 * mpf("1.0001")

    F.table(1, "x(t)", lambda r: rounds(r["x(t)"], x_of(mpf(str(r["t"]))), "1e-6"))
    F.table(1, "10^5R(t)", lambda r: rounds(r["10^5R(t)"], 10**5 * R(mpf(str(r["t"]))), "0.1"))
    F.table(2, "y", lambda r: any(rounds(r["y"], z.imag, "1e-7") for z in im))
    F.table(2, "b/a", lambda r: any(rounds(r["b/a"], ratio(z), "1e-4") and rounds(r["y"], z.imag, "1e-7") for z in im))
    F.table(2, "x", lambda r: any(rounds(str(r["x"]).replace("\\pm", "").strip(), abs(z.real), "1e-7")
                                  and rounds(r["y"], z.imag, "1e-7") for z in im))


if __name__ == "__main__":
    main()
