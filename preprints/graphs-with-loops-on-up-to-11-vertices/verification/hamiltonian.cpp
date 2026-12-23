// Labelled simple graphs on n vertices with a Hamiltonian cycle.
//
// Let z be the last vertex, S its set of neighbours and G the graph on the other n-1 vertices. There is a Hamiltonian
// cycle exactly when S contains both ends of some Hamiltonian path of G. The graphs G are grown one vertex at a time and
// grouped into classes of isomorphic graphs; for each class, the sets S are counted.
//
// g++ -O3 -march=native -fopenmp hamiltonian.cpp -o hamiltonian && ./hamiltonian 11
#include "classes.h"
#include <cstdlib>

int independent(const uint16_t *h, int m) {
  if (!m) return 1;
  int v = __builtin_ctz(m), r = m & (m - 1);
  return h[v] & r ? independent(h, r) + independent(h, r & ~h[v]) : 2 * independent(h, r);
}

int good_sets(const Graph &g) {
  int m = g.n, full = (1 << m) - 1;
  uint16_t ends[16] = {0}, reach[1 << 12];
  for (int s = 0; s < m; s++) {  // paths from s: reach[X] is the set of last vertices of the paths on X
    for (int x = 0; x <= full; x++) {
      if (!(x >> s & 1)) { reach[x] = 0; continue; }
      if (x == 1 << s) { reach[x] = x; continue; }
      int r = 0;
      for (int t = x & ~(1 << s); t; t &= t - 1) { int v = __builtin_ctz(t); if (reach[x ^ 1 << v] & g.adj[v]) r |= 1 << v; }
      reach[x] = r;
    }
    ends[s] = reach[full] & ~(1 << s);
  }
  return (1 << m) - independent(ends, full);
}

int main(int argc, char **argv) {
  int top = argc > 1 ? atoi(argv[1]) : 9;
  Classes *cur = new Classes(1); cur->add(graph_of(0, 1), 1);
  for (int n = 2; n <= top; n++) {
    Sum t; cur->each([&](const Graph &g, u128 w) { t.add(w * good_sets(g)); });
    printf("%d %s   (%zu entries on %d vertices)\n", n, text(t.total()).c_str(), cur->size(), n - 1); fflush(stdout);
    if (n == top) break;
    Classes *next = new Classes(n);
    cur->each([&](const Graph &g, u128 w) {
      for (int s = 0; s < 1 << g.n; s++) {
        Graph h = g; h.n++; h.adj[g.n] = s; for (int t = s; t; t &= t - 1) h.adj[__builtin_ctz(t)] |= 1 << g.n;
        next->add(h, w);
      }
    });
    delete cur; cur = next;
  }
}
