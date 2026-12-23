// Labelled graphs on n vertices with exactly one triangle.
//
// Let xyz be the triangle, K the graph on the other n-3 vertices, and X, Y, Z the neighbours of x, y, z in K. There is
// no other triangle exactly when K has no triangle and X, Y, Z are independent and pairwise disjoint sets of K. So the
// number is C(n,3) times the sum, over the labelled triangle-free graphs K on n-3 vertices, of the number of triples
// (X, Y, Z). The graphs K are grown one vertex at a time and grouped into classes of isomorphic graphs.
//
// g++ -O3 -march=native -fopenmp one_triangle.cpp -o one_triangle && ./one_triangle 16
#include "classes.h"
#include <cstdlib>

u128 triples(const Graph &g) {
  int full = (1 << g.n) - 1;
  static thread_local std::vector<uint32_t> ind, two;
  ind.assign(full + 1, 1); two.assign(full + 1, 1);
  u128 total = 0;
  for (int a = 1; a <= full; a++) {
    int v = __builtin_ctz(a), rest = a & (a - 1);
    ind[a] = ind[rest] + ind[rest & ~g.adj[v]];  // independent subsets of a
    int side[2] = {1 << v, 0}, seen = 1 << v; bool ok = true;  // component of v in a, in two colours
    for (int s = 0, front = 1 << v; front; s ^= 1) {
      int next = 0; for (int t = front; t; t &= t - 1) next |= g.adj[__builtin_ctz(t)];
      next &= a; if (next & side[s]) { ok = false; break; }
      front = next & ~seen; seen |= front; side[s ^ 1] |= front;
    }
    two[a] = ok ? 2 * two[a & ~seen] : 0;  // pairs of disjoint independent sets with union a
  }
  for (int a = 0; a <= full; a++) total += (u128)two[a] * ind[full & ~a];
  return total;
}

int main(int argc, char **argv) {
  int top = argc > 1 ? atoi(argv[1]) : 13;
  Classes *cur = new Classes(0); Graph empty = graph_of(0, 0); cur->add(empty, 1);
  for (int n = 3; n <= top; n++) {
    Sum t; cur->each([&](const Graph &g, u128 w) { t.add(w * triples(g)); });
    printf("%d %s   (%zu entries on %d vertices)\n", n, text(t.total() * (n * (n - 1) * (n - 2) / 6)).c_str(), cur->size(), n - 3); fflush(stdout);
    if (n == top) break;
    Classes *next = new Classes(n - 2);
    cur->each([&](const Graph &g, u128 w) {
      for (int s = 0; s < 1 << g.n; s++) {
        bool ok = true; for (int t = s; t && ok; t &= t - 1) ok = !(g.adj[__builtin_ctz(t)] & s);
        if (!ok) continue;
        Graph h = g; h.n++; h.adj[g.n] = s; for (int t = s; t; t &= t - 1) h.adj[__builtin_ctz(t)] |= 1 << g.n;
        next->add(h, w);
      }
    });
    delete cur; cur = next;
  }
}
