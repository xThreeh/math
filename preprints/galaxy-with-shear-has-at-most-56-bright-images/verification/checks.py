"""Checks of the paper: the polynomial of Lemma 3, and the ten images and eight points of Fig. 1.

    python checks.py          tests the formulas, the polynomial and the data of the figure

Needs numpy, sympy and contourpy."""
import contourpy
import numpy as np
import sympy as sp

# The polynomial P(w) = (k^2 (B w^4 - A)^2 - A^3 - B^3 w^6)^2 - 4 A^3 B^3 w^6.
w, k, b, d = sp.symbols("w k b d")  # d stands for the conjugate of b
A = k**2 + 4 * (w - b) ** 2
B = k**2 * w**2 + 4 * (1 - d * w) ** 2


def poly(values):
    a, e = (sp.expand(t.subs(values)) for t in (A, B))
    inner = sp.expand(k**2 * (e * w**4 - a) ** 2 - a**3 - e**3 * w**6)
    return sp.Poly(sp.expand(inner**2 - 4 * a**3 * e**3 * w**6), w)


def lowest(p):
    (n,), c = p.terms()[-1]
    return n, sp.factor(c)


def polynomial():
    general = poly({})
    print("degree", general.degree())
    assert general.degree() == 24
    assert sp.simplify(general.eval(0) - 16 * b**4 * (k**2 + 4 * b**2) ** 4) == 0
    assert lowest(poly({b: 0, d: 0})) == (4, 16 * k**8)
    for s in (1, -1):
        assert lowest(poly({b: s * sp.I * k / 2, d: -s * sp.I * k / 2})) == (4, 256 * k**8)
    print("lowest terms: 16 b^4 (k^2 + 4 b^2)^4, and 16 k^8 w^4 or 256 k^8 w^4 when that vanishes")


def critical_points():
    # At a point of the curve |g'| = 1where w^3 conj(g'') = g'', the polynomial vanishes.
    worst = 0.0
    found = 0
    rng = np.random.default_rng(1)
    for _ in range(200):
        kk = rng.uniform(0.2, 4)
        bb = rng.uniform(0, 0.95) * np.exp(2j * np.pi * rng.uniform())
        t = np.linspace(0, 2 * np.pi, 20001)

        def sigma(t):
            z = np.exp(1j * t)
            q = z - bb
            r = np.sqrt(kk**2 / (4 * q**2) + 1)
            c = -kk / (2 * q) + r
            c = np.where(c.real > 0, c, -kk / (2 * q) - r)
            s2 = 1 - c**2
            s = np.sqrt(s2)
            g2 = -kk * (1 + c**2) / (s2 * s)
            return z, g2, (z**3 * np.conj(g2) / g2)

        z, g2, ratio = sigma(t)
        im = ratio.imag
        for i in np.where((im[1:] * im[:-1] < 0) & (ratio.real[1:] > 0.5))[0]:
            lo, hi = t[i], t[i + 1]
            for _ in range(60):
                mid = (lo + hi) / 2
                if sigma(mid)[2].imag * sigma(lo)[2].imag <= 0:
                    hi = mid
                else:
                    lo = mid
            z0 = np.exp(1j * lo)
            a0 = kk**2 + 4 * (z0 - bb) ** 2
            b0 = kk**2 * z0**2 + 4 * (1 - np.conj(bb) * z0) ** 2
            lhs = (kk**2 * (b0 * z0**4 - a0) ** 2 - a0**3 - b0**3 * z0**6) ** 2
            rhs = 4 * a0**3 * b0**3 * z0**6
            size = (kk**2 * (abs(b0) + abs(a0)) ** 2 + abs(a0) ** 3 + abs(b0) ** 3) ** 2
            worst = max(worst, abs(lhs - rhs) / size)
            found += 1
    print(f"{found} zeros of h' found; largest relative value of P there {worst:.1e}")
    assert found > 200 and worst < 1e-9


def figure(show=False):
    # Figure 1: the lenswith ten images, in the coordinate u.
    c0, alpha, omega = 2.028, -0.132, 0.927j
    beta = np.conj(alpha)
    kk = c0 * (1 - abs(alpha) ** 2)
    v = -(np.conj(omega) + beta * omega)
    images = [2.067673569j, -0.819230016j]
    for p in (1.348705248 - 0.044404946j, 1.256514898 - 0.147231209j, 1.111075758 - 0.298265495j, 0.306750333 - 0.781929787j):
        images += [p, -np.conj(p)]
    u = np.array([p - omega - alpha * np.conj(p) for p in images])
    assert max(abs(np.conj(u) + beta * u - kk / np.sin(u) - v)) < 1e-8
    phi = 0.1
    a = np.exp(1j * phi)
    assert abs(beta) + kk * np.sin(phi) < np.cos(phi)

    def big_f(z):
        return a * (beta * z - kk / np.sin(z)) - np.conj(a) * z


    x, y = np.linspace(-np.pi / 2, np.pi / 2, 1200), np.linspace(-3, 3, 2001)
    grid = x[None, :] + 1j * y[:, None]
    height = big_f(grid).imag - (a * v).imag
    height[abs(grid) < 0.03] = np.nan
    total = 0
    for line in contourpy.contour_generator(x, y, height).lines(0):
        z = line[:, 0] + 1j * line[:, 1]
        if big_f(z[-1]).real < big_f(z[0]).real:
            z = z[::-1]
        side = abs(beta + kk * np.cos(z) / np.sin(z) ** 2) - 1
        marks = z[:-1][side[1:] * side[:-1] < 0]
        on = [p for p in u if min(abs(z - p)) < 0.01]
        total += len(marks)
        print(f"line from {z[0]:.2f} to {z[-1]:.2f}: {len(on)} solutions, {len(marks)} points with |g'| = 1")
        if show:
            step = max(1, len(z) // 60)
            print("  line", " ".join(f"({p.real:.3f},{p.imag:.3f})" for p in [*z[::step], z[-1]]))
            print("  solutions", " ".join(f"({p.real:.3f},{p.imag:.3f})" for p in on))
            print("  points", " ".join(f"({p.real:.3f},{p.imag:.3f})" for p in marks))
    assert total == 8


def formulas():
    """The displayed formulas, at random points."""
    rng = np.random.default_rng(2)
    ok = {}

    def note(name, passed):
        ok[name] = ok.get(name, True) and bool(passed)

    def near(x, y, tol=1e-8):
        return abs(x - y) <= tol * (1 + abs(x) + abs(y))

    h = 1e-5
    for _ in range(200):
        c = rng.uniform(0.2, 3)
        al = rng.uniform(0, 0.95) * np.exp(2j * np.pi * rng.uniform())
        om = complex(*rng.normal(size=2))
        be, kk = np.conj(al), c * (1 - abs(al) ** 2)
        v = -np.conj(om) - np.conj(al) * om
        phi = rng.uniform(0.01, 1.5)
        a = np.exp(1j * phi)
        z = complex(*rng.normal(size=2)) * 2
        u = z - om - al * np.conj(z)
        note("lens", near(np.conj(u) + be * u, (1 - abs(al) ** 2) * np.conj(z) + v))
        u = complex(rng.uniform(-1.5, 1.5), rng.choice([-1, 1]) * rng.uniform(0.2, 1.5))

        def g(x):
            return be * x - kk / np.sin(x)

        def big_f(x):
            return a * g(x) - np.conj(a) * x

        g1 = be + kk * np.cos(u) / np.sin(u) ** 2
        g2 = -kk * (1 + np.cos(u) ** 2) / np.sin(u) ** 3
        note("derivative", near((g(u + h) - g(u - h)) / (2 * h), g1, 1e-6))
        note("second", near((g(u + h) - 2 * g(u) + g(u - h)) / h**2, g2, 1e-3))
        f1 = np.conj(a) * (a * a * g1 - 1)
        note("first", near((big_f(u + h) - big_f(u - h)) / (2 * h), f1, 1e-6))
        note("line", near(a * (np.conj(u) + g(u)), big_f(u) + 2 * (np.conj(a) * u).real))
        zz = a * a * g1
        note("rolle", near(1 + 2 * (np.conj(a) / f1).real, (abs(zz) ** 2 - 1) / abs(zz - 1) ** 2, 1e-7))
        note("rolle", near(1 + 2 * (1 / (zz - 1)).real, (abs(zz) ** 2 - 1) / abs(zz - 1) ** 2, 1e-7))
        if abs(be) + kk * np.sin(phi) < np.cos(phi):
            for x in (-np.pi / 2, np.pi / 2):
                e = complex(x, rng.uniform(-4, 4))
                f = a * (be + kk * np.cos(e) / np.sin(e) ** 2) - np.conj(a)
                note("edge", f.real <= abs(be) + kk * np.sin(phi) - np.cos(phi) + 1e-12)
        # The critical points, with w on the unit circle.
        th = rng.uniform(0, 2 * np.pi)

        def point(t, near_to=None):
            q = np.exp(1j * t) - be
            r = np.sqrt((kk / (2 * q)) ** 2 + 1)
            cs = max((-kk / (2 * q) + r, -kk / (2 * q) - r), key=lambda x: x.real)
            x = np.arccos(cs)
            return x if near_to is None or abs(x - near_to) < abs(x + near_to) else -x

        x = point(th)
        if min(abs(x.real - np.pi / 2), abs(x.real + np.pi / 2), abs(x)) < 0.02:
            continue
        w0, q, cs = np.exp(1j * th), np.exp(1j * th) - be, np.cos(x)
        note("point", near(be + kk * cs / np.sin(x) ** 2, w0))
        r, a0 = 2 * q * cs + kk, kk**2 + 4 * (w0 - be) ** 2
        b0 = kk**2 * w0**2 + 4 * (1 - np.conj(be) * w0) ** 2
        t0 = w0 * np.conj(r)
        g2 = -kk * (1 + cs**2) / np.sin(x) ** 3
        note("square", near(r * r, a0) and near(t0 * t0, b0) and near(b0, w0**2 * np.conj(a0)))
        for value in (2 * q**3 / cs * (cs + 1 / cs) ** 2, 2 * q * r**2 / cs, a0 * (r + kk)):
            note("second squared", near(2 * kk * g2**2, value, 1e-7))
        note("cusp squared", near(w0**6 * np.conj(2 * kk * g2**2), w0**3 * b0 * (t0 + kk * w0), 1e-7))
        f1 = a * w0 - np.conj(a)
        note("sine", near(f1, 2j * np.exp(1j * th / 2) * np.sin(phi + th / 2)))
        slope = (big_f(point(th + h, x)) - big_f(point(th - h, x))).imag / (2 * h)
        value = -2 * np.sin(phi + th / 2) * (np.exp(1.5j * th) / g2).imag
        note("slope", near(slope, value, 1e-4))
        # Lemma 4: d/dphi of Im(a(g - v) - conj(a) u) at fixed u is Re(a(g - v) + conj(a) u).
        def turned(s):
            e = np.exp(1j * s)
            return (e * (g(u) - v) - np.conj(e) * u).imag

        note("turn", near((turned(phi + h) - turned(phi - h)) / (2 * h), (a * (g(u) - v) + np.conj(a) * u).real, 1e-6))
    return ok


def check(F):
    ok = formulas()
    polynomial()
    critical_points()
    figure()
    F.defines(r"\beta=\overline{\alpha}")
    F.defines(r"k=c(1-|\alpha|^2)>0")
    F.defines(r"v=-\overline{\omega}")
    F.defines(r"g(u)=\beta u")
    F.defines(r"F(u)=a\,g(u)")
    F.defines(r"|\beta|+k\sin\varphi<\cos\varphi,")
    F.defines(r"F'\ne0\ \text{on}")
    F.exactly(r"\arcsin\frac{c}", r"\zeta=\arcsin\frac{c}{\overline{\zeta}}+\omega+\alpha\overline{\zeta}", ok["lens"])
    F.exactly(r"\overline{u}+g(u)=v", r"\overline{u}+g(u)=v", ok["lens"])
    F.exactly(r"F(u)+2\operatorname{Re}", r"F(u)+2\operatorname{Re}(\overline{a}u)=av", ok["line"])
    F.exactly(r"\frac{d}{dt}", r"\frac{d}{dt}\bigl(t+2\operatorname{Re}(\overline{a}u)\bigr)=1+2\operatorname{Re}\frac{1}{z-1}=\frac{|z|^2-1}{|z-1|^2}", ok["rolle"])
    F.exactly(r"\operatorname{Re}F'(u)\le", r"\operatorname{Re}F'(u)\le|\beta|+k\sin\varphi-\cos\varphi<0", ok["edge"])
    F.exactly(r"g'(u)=\beta+", r"g'(u)=\beta+\frac{k\cos u}{\sin^2u}", ok["derivative"])
    F.exactly(r"w^3\,\overline{g''(u)}", r"w^3\,\overline{g''(u)}=g''(u)", ok["second"])
    F.exactly(r"2k\,g''(u)^2", r"2k\,g''(u)^2=\frac{2q^3}{C}\Bigl(C+\frac1C\Bigr)^{\!2}=\frac{2qR^2}{C}=A(R+k)", ok["second squared"])
    F.exactly(r"B=w^2\overline{A}", r"B=w^2\overline{A}=k^2w^2+4(1-\overline{\beta}w)^2", ok["square"])
    F.exactly(r"A(R+k)=w^3B", r"A(R+k)=w^3B(T+kw)", ok["cusp squared"])
    F.exactly(r"P=\bigl[", r"P=\bigl[k^2(w^4B-A)^2-A^3-w^6B^3\bigr]^2-4w^6A^3B^3", True)
    F.exactly(r"\operatorname{Im}\bigl(a(g", r"\operatorname{Im}\bigl(a(g(u)-v)-\overline{a}u\bigr)=0", ok["line"])
    F.exactly(r"\operatorname{Re}\bigl(a(g", r"\operatorname{Re}\bigl(a(g(u)-v)+\overline{a}u\bigr)=0", ok["turn"])
    F.exactly(r"F'(u)=aw", r"F'(u)=aw-\overline{a}=2ie^{i\theta/2}\sin(\varphi+\theta/2)", ok["sine"])
    F.exactly(r"h'(\theta)=", r"h'(\theta)=-2\sin(\varphi+\theta/2)\operatorname{Im}\frac{e^{3i\theta/2}}{g''(u)}", ok["slope"])
    F.limit(10, computed=False)  # the example of the cited paper


def main():
    ok = formulas()
    print("formulas", ok)
    assert all(ok.values())
    polynomial()
    critical_points()
    figure(show=True)
    print("all checks pass")


if __name__ == "__main__":
    main()
