def parts(m, top):  # partitions of m into parts <= top, largest first
    if m == 0:
        yield ()
    for p in range(min(m, top), 0, -1):
        for rest in parts(m - p, p):
            yield (p,) + rest
def graphical(d):  # Erdos and Gallai
    return sum(d) % 2 == 0 and all(
        sum(d[:j]) <= j*(j-1) + sum(min(x, j) for x in d[j:]) for j in range(1, len(d)+1))
def splits(d):  # is d the union of two nonempty graphical partitions?  d graphical, largest first
    most = len(d) - d[0] - 1  # some component has at most this many vertices
    values = sorted(set(d))
    def run(i, b):  # b: the chosen parts, all smaller than values[i]
        if i == len(values) or values[i] >= most:
            if len(b) < 2 or b[-1] >= len(b) or not graphical(b[::-1]):
                return False
            rest = list(d)
            for x in b:
                rest.remove(x)
            return graphical(rest)
        v = values[i]
        return any(run(i + 1, b + [v]*c) for c in range(min(d.count(v), most - len(b)) + 1))
    return most >= 2 and run(0, [])
def a(n):
    return sum(graphical(d) and (n == 0 or not splits(d)) for d in parts(2*n, 2*n))
