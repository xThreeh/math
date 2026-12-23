def parts(m, top):  # partitions of m into parts <= top, largest first
    if m == 0:
        yield []
    for p in range(min(m, top), 0, -1):
        for rest in parts(m - p, p):
            yield [p] + rest
def a(n):
    if n == 0:
        return 1
    c = 0
    for d in parts(2*n, 2*n):
        L = len(d)
        if 2 <= L <= n + 1 and all(sum(d[:k]) <= k*(k-1) + sum(min(x, k) for x in d[k:]) for k in range(1, L+1)):
            c += 1
    return c
