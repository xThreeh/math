def parts(m, top):  # partitions of m into parts <= top, largest first
    if m == 0:
        yield []
    for p in range(min(m, top), 0, -1):
        for rest in parts(m - p, p):
            yield [p] + rest
def realizable(d):  # by a graph with loops: arXiv:1303.2145v1, Theorem 1
    return all(sum(d[:j]) <= j*(j+1) + sum(min(x, j) for x in d[j:]) for j in range(1, len(d)+1))
def connected(d):  # by a connected one, if realizable(d)
    return len(d) <= sum(d)//2 + 1 and d != [2, 2]
def a(n):
    return sum(connected(d) and realizable(d) for d in parts(2*n, 2*n))
