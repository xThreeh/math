"""Exhaustive check of the combinatorial steps of "Almost no graphical partition is forcibly connected".

For each n: the Nash-Williams criterion against the Erdos-Gallai inequalities, the number of critical
partitions A(n)-A(n-1), their two types, and the injectivity of phi_{j,t} (Lemma 2). control() repeats the
injectivity test over ALL graphical partitions, where it must fail (negative control).
Output columns: n, A(n), critical partitions, triples (lambda, j, t), collisions in the control.
Usage: python math_wang_check.py 24     (about 30 seconds; Python 3, no other package)
"""
import sys


def partitions(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r


def erdos_gallai(d):
    if sum(d) % 2:
        return False
    return all(sum(d[:k]) <= k * (k - 1) + sum(min(x, k) for x in d[k:]) for k in range(1, len(d) + 1))


def slacks(d):
    side = sum(1 for i, x in enumerate(d, 1) if x >= i)
    s, out = 0, []
    for i in range(1, side + 1):
        s += sum(1 for x in d if x >= i) - d[i - 1] - 1
        out.append(s)
    return out


def images(d):
    for j in range(1, len(slacks(d))):
        for t in range(1, (d[j - 1] - d[j]) // 2 + 1):
            yield j, d[:j - 1] + (d[j - 1] - 2 * t,) + d[j:] + (1,) * (2 * t)


def check(n):
    """Return (A(n), critical, triples (lambda, j, t)); AssertionError if a step fails."""
    allp = list(partitions(2 * n))
    graph = {d for d in allp if erdos_gallai(d)}
    prev = {d for d in partitions(2 * n - 2) if erdos_gallai(d)}
    assert graph == {d for d in allp if min(slacks(d)) >= 0}
    crit, seen, pairs = 0, set(), 0
    for d in graph:
        few = d.count(1) < 2
        if not few and d[:-2] in prev:
            continue
        crit += 1
        s = slacks(d)
        assert few or len(s) < 2 or min(s) in (0, 1), d
        for j, mu in images(d):
            assert mu in graph and (few, j, mu) not in seen, (d, j, mu)
            seen.add((few, j, mu))
            pairs += 1
    assert crit == len(graph) - len(prev)
    return len(graph), crit, pairs


def control(n):
    """Collisions of phi when the partition need not be critical: must be > 0."""
    seen, bad = set(), 0
    for d in partitions(2 * n):
        if erdos_gallai(d):
            for key in images(d):
                bad += key in seen
                seen.add(key)
    return bad


if __name__ == "__main__":
    for n in range(2, int(sys.argv[1]) + 1):
        print(n, *check(n), "control", control(n), flush=True)
