"""Right triangles with vertices in the grid {0..n} x {0..k}.

    python right_triangles.py          the formulas for k = 1..20 and all the checks (under a minute)

For k >= 2 and n >= k^2 the number is k(k+1) n^2 + b n + c. The program finds b and c from the oblique
right triangles, up to horizontal translation, and compares the formula with two direct counts.
"""
from itertools import combinations
from math import gcd


def oblique(k):
    """Extent and height of every right triangle with no leg parallel to an axis and height at most k,
    up to translation. The legs are m(p,q) and l(-q,p) with p, q coprime and positive, l of either sign,
    and the half-turn gives the other two positions."""
    out = []
    for p in range(1, k + 1):
        for q in range(1, k + 1):
            if gcd(p, q) > 1:
                continue
            for m in range(1, k + 1):
                for l in range(1, k + 1):
                    for extent, height in ((m * p + l * q, max(m * q, l * p)), (max(m * p, l * q), m * q + l * p)):
                        if height <= k:
                            out += [(extent, height)] * 2
    return out


def formula(k):
    """b and c."""
    s = oblique(k)
    number = sum(k + 1 - h for _, h in s)
    extents = sum((k + 1 - h) * e for e, h in s)
    return k * (k + 1) + number, number - extents


def by_shape(k, n, s):
    return k * (k + 1) * n * (n + 1) + sum((k + 1 - h) * (n + 1 - e) for e, h in s if e <= n)


def by_right_angle(k, n):
    """For each vertex of the right angle, the pairs of points in perpendicular directions."""
    total = 0
    for px in range(n + 1):
        for py in range(k + 1):
            rays = {}
            for x in range(n + 1):
                for y in range(k + 1):
                    if (x, y) != (px, py):
                        g = gcd(x - px, y - py)
                        d = (x - px) // g, (y - py) // g
                        rays[d] = rays.get(d, 0) + 1
            total += sum(c * rays.get((-dy, dx), 0) for (dx, dy), c in rays.items())
    return total


def by_triples(k, n):
    """The definition: three points of the grid with a right angle."""
    pts = [(x, y) for x in range(n + 1) for y in range(k + 1)]

    def dot(p, q, r):
        return (q[0] - p[0]) * (r[0] - p[0]) + (q[1] - p[1]) * (r[1] - p[1])
    return sum(0 in (dot(a, b, c), dot(b, a, c), dot(c, a, b)) for a, b, c in combinations(pts, 3))


if __name__ == "__main__":
    print("k  b  c")
    for k in range(1, 21):
        b, c = formula(k)
        s = oblique(k)
        assert max(e for e, _ in s) == k * k + 1
        assert sum(k + 1 - h for e, h in s if e == k * k + 1) == (4 if k > 1 else 2)
        t = [by_shape(k, n, s) for n in range(k * k + 41)]
        first = 1 if k == 1 else k * k
        assert all(t[n] == k * (k + 1) * n * n + b * n + c for n in range(first, len(t)))
        if k > 1:
            n = k * k - 1
            assert t[n] == k * (k + 1) * n * n + b * n + c + 4
            fails = [n for n in range(3, len(t)) if t[n] != 3 * t[n - 1] - 3 * t[n - 2] + t[n - 3]]
            assert fails[-1] == k * k + 2
        print(k, b, c)
    assert all(by_shape(k, n, oblique(k)) == by_right_angle(k, n) == by_triples(k, n)
               for k in range(1, 7) for n in range(1, 8))
    print("the count by shapes, by right angles and by triples agree for k <= 6, n <= 7")
    for k in range(1, 5):
        s = oblique(k)
        assert all(by_shape(k, n, s) == by_right_angle(k, n) for n in range(1, k * k + 9))
        t = [by_right_angle(k, n) for n in range(k * k + 9)]
        print("k =", k, "recurrence fails at n =",
              [n for n in range(4, len(t)) if t[n] != 3 * t[n - 1] - 3 * t[n - 2] + t[n - 3]])
