"""The statements of the paper on runs of the procedure. It uses only Python.

    python checks.py          less than a minute
"""
import itertools
import sys
from bisect import bisect_right
from collections import Counter


def step(c):
    new = Counter(c)
    for v, x in c.items():
        new[v] += 1
        new[x] += 1
    return dict(new)


def by_hand(c):
    """The rule in words: write each written number and its count."""
    row = [v for v, x in c.items() for _ in range(x)]
    row += [x for v in set(row) for x in (v, row.count(v))]
    return dict(Counter(row))


def least_k(c):
    order = sorted(c.values())
    return max(max(x - (len(order) - bisect_right(order, x)) for x in c.values()), 0)


def passes(c, new):
    """Some count goes from below a number written in the new state to above it."""
    written = sorted(new)
    for v in new:
        low, high = c.get(v, 0), new[v]
        i = bisect_right(written, low)
        if i < len(written) and written[i] < high:
            return True
    return False


def single(top=3000):
    c, seen = {1: 1}, {}
    for t in range(top + 1):
        big = max(c.values())
        missing = big - 1 - sum(v < big for v in c)
        assert missing <= t and big <= 1 + t + len(c)
        seen[t] = big, len(c), missing
        if t < top:
            c = step(c)
    return seen


def fronts(top=60):
    """The two starts of the last theorem against the forms given in the paper."""
    a, b = {1: 4, 2: 1}, {1: 8, 3: 6, 4: 3, 6: 1}
    for t in range(top):
        good = {1: 2 * t + 4, 2 * t + 2: 1} | {2 * i: 2 * (t + 1 - i) for i in range(1, t + 1)}
        other = {1: 2 * t + 8, 3: 2 * t + 6, 2 * t + 4: 3, 2 * t + 6: 1} | {2 * i: 2 * (t + 3 - i) for i in range(2, t + 2)}
        if a != good or b != other or passes(a, step(a)) or passes(b, step(b)):
            return False
        a, b = step(a), step(b)
    return True


def bound(top=40):
    """Theorem 3 on small starts: as long as the bound fails, some count still passes over a written number."""
    done = 0
    for size in (1, 2, 3):
        for numbers in itertools.combinations(range(1, 6), size):
            for counts in itertools.product(range(1, 7), repeat=size):
                c = dict(zip(numbers, counts))
                k, last, over = least_k(c), -1, -1
                for t in range(top):
                    big = max(c.values())
                    assert big <= k + t + len(c)
                    if max(c) < big and len(c) > k + t:
                        over = t
                    new = step(c)
                    if passes(c, new):
                        last = t
                    c = new
                assert over <= last or over == top - 1
                done += 1
    return done


def rule():
    c = {1: 1}
    for _ in range(8):
        if step(c) != by_hand(c):
            return False
        c = step(c)
    return True


def check(F):
    seen, good = single(), rule() and fronts() and bound() > 0
    F.exactly("c_{t+1}(v)=", r"c_{t+1}(v)={}c_t(v)+[c_t(v)>0]+\#\{w:c_t(w)=v\}.", rule())
    F.exactly(r"D_{t+1}\ge D_t+1", r"D_{t+1}\ge D_t+1 .", all(seen[t + 1][1] > seen[t][1] for t in range(1, 3000)))
    F.exactly(r"c_t(v)\le k+t", r"c_t(v)\le k+t+\#\{w:c_t(w)>v\} .", good)
    F.exactly(r"a\ge D_r+1", r"a\ge D_r+1\ge D_0+r+1 .", good)
    F.exactly(r"c_{q+a}(x)\le u", r"c_{q+a}(x)\le u\le k+r+D_r\le k+r+a-1 .", good)
    F.exactly(r"c_{q+a}(w)\ge q+a-1", r"c_{q+a}(w)\ge q+a-1+D_q-D_0 ,", good)
    F.exactly(r"c_{q+a}(w)\ge q+a-i-1", r"c_{q+a}(w)\ge q+a-i-1+D_{q+1}\ge q+a-i+D_q .", good)
    assert seen[3000] == (63275, 61062, 2212) and round(100 * 2212 / 63275, 1) == 3.5
    assert round(seen[500][0] / 500, 1) == 9.7 and round(seen[3000][0] / 3000, 1) == 21.1
    for value in (3000, 63275, 61062, 2212, 500):
        F.number(value, "the run from a single 1, in single()")


def main():
    seen = single()
    c = {1: 1}
    for _ in range(6):
        c = step(c)
    assert sorted(c) == [1, 2, 3, 4, 5, 6, 8, 11] and rule() and fronts()
    print("from a single 1, step 3000: largest count, written numbers and unwritten ones", seen[3000])
    print("the two starts keep their forms; the bounds hold on", bound(), "small starts")


if __name__ == "__main__":
    sys.exit(main())
