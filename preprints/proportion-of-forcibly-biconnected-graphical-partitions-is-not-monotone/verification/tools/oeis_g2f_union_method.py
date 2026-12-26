"""g2f(2n), forcibly biconnected graphical partitions of 2n, by a constructive method: no split search.

A graphical partition with at least three parts has a realization that is not 2-connected iff it has a
disconnected realization or a realization with a cut vertex. The first set is D(n) = { p + q : p in Conn(i),
q in Graph(n-i) } (as in tools/oeis_f_union_method.py). A cut vertex v glues two connected graphs at one
vertex: so the second set is Cut(n) = { X + Y + (a+b) : X+(a) in Conn(i), Y+(b) in Conn(n-i) }, built by
taking one part a out of a connected-graphical partition and one part b out of another and merging them.
Then g2f(n) = |{p in Graph(n) with >= 3 parts}| - |D(n) | Cut(n)|.
Conn(m): graphical partitions with k parts and sum 2m have a connected realization iff m >= k - 1 (A320921).

    python tools/oeis_g2f_union_method.py 32

With --connected it counts the forcibly connected partitions of one n, g1f(2n) = |Graph(n)| - |D(n)|, and prints
n, |Graph(n)|, g1f(2n). Some component has at most n/2 edges, so i <= n/2 is enough there.

    python tools/oeis_g2f_union_method.py --connected 32
"""
import sys


def parts(n, top):
    if n == 0:
        yield ()
        return
    for p in range(min(n, top), 0, -1):
        for r in parts(n - p, p):
            yield (p,) + r


def graphical(d):
    s = 0
    for k in range(1, len(d) + 1):
        s += d[k - 1]
        if s > k * (k - 1) + sum(min(x, k) for x in d[k:]):
            return False
    return True


def connected(n):
    graph = {m: [p for p in parts(2 * m, 2 * m) if graphical(p)] for m in range(1, n + 1)}
    split = {tuple(sorted(p + q, reverse=True)) for i in range(1, n // 2 + 1)
             for p in graph[i] if i >= len(p) - 1 for q in graph[n - i]}
    g1f = len(graph[n]) - len(split)
    print(n, len(graph[n]), g1f, flush=True)
    return g1f


def main(N):
    G, C, R = {0: {()}}, {}, {}
    for m in range(1, N + 1):
        G[m] = {p for p in parts(2 * m, 2 * m) if graphical(p)}
        C[m] = {p for p in G[m] if m >= len(p) - 1}
        R[m] = set()  # rooted: (rest, a) with one copy of a removed
        for p in C[m]:
            for a in set(p):
                i = p.index(a)
                R[m].add((p[:i] + p[i + 1:], a))
    out = []
    for n in range(1, N + 1):
        bad = set()
        for i in range(1, n):
            for p in C[i]:
                for q in G[n - i]:
                    bad.add(tuple(sorted(p + q, reverse=True)))
        for i in range(1, n // 2 + 1):
            for x, a in R[i]:
                for y, b in R[n - i]:
                    bad.add(tuple(sorted(x + y + (a + b,), reverse=True)))
        good = {p for p in G[n] if len(p) >= 3} - bad
        out.append(len(good))
        print(n, len(G[n]), out[-1], flush=True)
    print(out)
    return out


if __name__ == "__main__":
    connected(int(sys.argv[2])) if sys.argv[1] == "--connected" else main(int(sys.argv[1]))
