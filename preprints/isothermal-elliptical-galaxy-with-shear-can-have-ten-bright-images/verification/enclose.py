"""Ten bright images of an isothermal elliptical lens with shear, with exact intervals.

The equation, with C = 1, is

    zeta = arcsin(c / conj(zeta)) + omega + alpha conj(zeta),
    c = 2.028    alpha = -0.132    omega = 0.927 i.

With s = zeta - omega - alpha conj(zeta) it is H = conj(zeta) sin(s) - c = 0 and |Re s| < pi/2.
The Krawczyk operator encloses each solution in a box that has exactly one. The intervals have
integer ends and outward rounding, and only the standard library is used. Then each box is
checked to be outside the ellipse with foci +-c and axes 1 : 40.

    python enclose.py
"""
from fractions import Fraction as Q
from math import factorial

E = 10**45                     # an interval [a, b] keeps the integers a, b and is [a/E, b/E]
C, ALPHA, OMEGA = Q("2.028"), Q("-0.132"), Q("0.927")
RADIUS = Q(1, 10**12)
AXES = 40                      # major semiaxis / minor semiaxis
PI = (Q("3.14159265358979323846"), Q("3.14159265358979323847"))
SEEDS = [
    ("0.0000000000", "2.0676735695"),
    ("-1.3487052481", "-0.0444049459"),
    ("1.3487052481", "-0.0444049459"),
    ("1.2565148985", "-0.1472312088"),
    ("-1.2565148985", "-0.1472312088"),
    ("1.1110757581", "-0.2982654948"),
    ("-1.1110757581", "-0.2982654948"),
    ("0.3067503325", "-0.7819297870"),
    ("-0.3067503325", "-0.7819297870"),
    ("0.0000000000", "-0.8192300159"),
]


def pt(q):
    q = Q(q) * E
    return (q.numerator // q.denominator, -((-q.numerator) // q.denominator))


def ad(a, b):
    return a[0] + b[0], a[1] + b[1]


def ne(a):
    return -a[1], -a[0]


def su(a, b):
    return ad(a, ne(b))


def mu(a, b):
    p = [x * y for x in a for y in b]
    return min(p) // E, -((-max(p)) // E)


def series(x, even, sign):
    """sin, cos (sign -1), sinh, cosh (sign 1) by Taylor up to degree 60, with the remainder."""
    m = max(abs(x[0]), abs(x[1]))
    assert m <= 4 * E
    x2, t, s = mu(x, x), (pt(1) if even else x), (0, 0)
    for n in range(0 if even else 1, 60, 2):
        s = ad(s, t)
        t = mu(t, x2)
        d = (n + 1) * (n + 2)
        t = (t[0] // d, -((-t[1]) // d))
        if sign < 0:
            t = ne(t)
    r = pt(Q(4**60, factorial(60)) * 60)[1]        # cosh(4) < 60 bounds the derivative
    return s[0] - r, s[1] + r


def sincos(x, y):
    s, c = series(x, False, -1), series(x, True, -1)
    sh, ch = series(y, False, 1), series(y, True, 1)
    return (mu(s, ch), mu(c, sh)), (mu(c, ch), ne(mu(s, sh)))


def cm(a, b):
    return su(mu(a[0], b[0]), mu(a[1], b[1])), ad(mu(a[0], b[1]), mu(a[1], b[0]))


def system(x, y, c, alpha, omega):
    """H, its Jacobian matrix in (x, y) and Re s."""
    al = pt(alpha)
    s = su(x, mu(al, x)), su(ad(y, mu(al, y)), pt(omega))
    sn, cs = sincos(*s)
    zb = x, ne(y)
    h = cm(zb, sn)
    p = cm(zb, cs)                                              # dH/dzeta
    q = su(sn[0], mu(al, p[0])), su(sn[1], mu(al, p[1]))        # dH/dconj(zeta)
    j = ((ad(p[0], q[0]), su(q[1], p[1])), (ad(p[1], q[1]), su(p[0], q[0])))
    return (su(h[0], pt(c)), h[1]), j, s[0]


def inverse(j):
    (a, b), (c, d) = [[Q(e[0] + e[1], 2 * E) for e in f] for f in j]
    t = a * d - b * c
    return (d / t, -b / t), (-c / t, a / t)


def enclose(x, y, c=C, alpha=ALPHA, omega=OMEGA, radius=RADIUS):
    """The refined center if the box of half side `radius` has exactly one solution in the
    principal branch; None if this could not be proved."""
    x, y = Q(x), Q(y)
    for _ in range(8):
        h, j, _s = system(pt(x), pt(y), c, alpha, omega)
        m = inverse(j)
        f = [Q(e[0] + e[1], 2 * E) for e in h]
        x, y = (Q(round((v - m[i][0] * f[0] - m[i][1] * f[1]) * 10**30), 10**30)
                for i, v in enumerate((x, y)))
        if abs(x) > 4 or abs(y) > 4:
            return None
    h, j, _s = system(pt(x), pt(y), c, alpha, omega)
    m = [[pt(e) for e in f] for f in inverse(j)]
    box = [(pt(v - radius)[0], pt(v + radius)[1]) for v in (x, y)]
    _h, J, res = system(*box, c, alpha, omega)
    d = (pt(-radius)[0], pt(radius)[1])
    for i, v in enumerate((x, y)):
        k = su(pt(v), ad(mu(m[i][0], h[0]), mu(m[i][1], h[1])))
        for t in range(2):
            e = ad(mu(m[i][0], J[0][t]), mu(m[i][1], J[1][t]))
            k = ad(k, mu(su(pt(int(i == t)), e), d))
        if not (box[i][0] < k[0] and k[1] < box[i][1]):
            return None
    limit = pt(PI[0] / 2)[0]
    return (x, y) if -limit < res[0] and res[1] < limit else None


def outside(x, y, c=C, axes=AXES, radius=RADIUS):
    """The box is outside the ellipse with foci +-c and semiaxes in ratio axes : 1."""
    a2, b2 = c * c * Q(axes**2, axes**2 - 1), c * c / (axes**2 - 1)
    x, y = max(abs(x) - radius, 0), max(abs(y) - radius, 0)
    return x * x / a2 + y * y / b2 > 1


def count(**k):
    """The different solutions that were enclosed, and how many are outside the galaxy."""
    z = [e for e in (enclose(*s, **k) for s in SEEDS) if e]
    apart = [a for i, a in enumerate(z)
           if all(max(abs(a[0] - b[0]), abs(a[1] - b[1])) > 4 * RADIUS for b in z[:i])]
    return len(apart), sum(outside(*a, c=k.get("c", C)) for a in apart), apart


def main():
    n, f, z = count()
    for x, y in z:
        print("zeta = %+.12f %+.12f i" % (x, y))
    print("enclosed:", n, " outside the galaxy with axes 1 : %d:" % AXES, f)
    m = count(omega=Q("0.92"))[0]
    print("control, source at 0.92 i:", m, "of 10")


if __name__ == "__main__":
    main()
