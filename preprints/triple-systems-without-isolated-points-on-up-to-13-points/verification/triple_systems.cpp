// Partial triple systems on n labelled points: sets of triples in which no two triples share two points.
//
// Take the graph of the pairs that are still free, at first the complete graph. The triples through a point v match some
// of the neighbours of v in pairs that are free, so the systems are counted by removing v together with the pairs of a
// matching M among its neighbours, for every M. The graphs left are grouped into classes of isomorphic graphs.
// The second column counts the systems that cover every point, by inclusion and exclusion on the points left out.
//
// g++ -O3 -march=native -fopenmp triple_systems.cpp -o triple_systems && ./triple_systems 13
#include "classes.h"
#include <cstdlib>

void matchings(Graph &h, int left, Classes &out, u128 w) {  // left: neighbours of v not decided yet
  if (!left) { out.add(h, w); return; }
  int a = __builtin_ctz(left); left &= left - 1;
  matchings(h, left, out, w);
  for (int t = left & h.adj[a]; t; t &= t - 1) {
    int b = __builtin_ctz(t);
    h.adj[a] ^= 1 << b; h.adj[b] ^= 1 << a;
    matchings(h, left & ~(1 << b), out, w);
    h.adj[a] ^= 1 << b; h.adj[b] ^= 1 << a;
  }
}

int main(int argc, char **argv) {
  int top = argc > 1 ? atoi(argv[1]) : 11;
  std::vector<u128> all;
  for (int n = 0; n <= top; n++) {
    size_t most = 1;
    u128 systems = 1;
    if (n) {
      Graph k; k.n = n; for (int i = 0; i < 16; i++) k.adj[i] = i < n ? ((1 << n) - 1) & ~(1 << i) : 0;
      Classes *cur = new Classes(n); cur->add(k, 1);
      for (int m = n; m > 1; m--) {
        Classes *next = new Classes(m - 1);
        cur->each([&](const Graph &g, u128 w) {
          int v = 0; for (int i = 1; i < m; i++) if (__builtin_popcount(g.adj[i]) < __builtin_popcount(g.adj[v])) v = i;
          auto drop = [&](int s) { return (s & ((1 << v) - 1)) | (s >> (v + 1) << v); };
          Graph h; h.n = m - 1; for (int i = 0; i < 16; i++) h.adj[i] = 0;
          for (int i = 0; i < m; i++) if (i != v) h.adj[i - (i > v)] = drop(g.adj[i]);
          matchings(h, drop(g.adj[v]), *next, w);
        });
        delete cur; cur = next; most = std::max(most, cur->size());
      }
      Sum t; cur->each([&](const Graph &, u128 w) { t.add(w); }); systems = t.total(); delete cur;
    }
    all.push_back(systems);
    u128 cover = 0, c = 1;
    for (int k = n; k >= 0; k--) { if ((n - k) % 2) cover -= c * all[k]; else cover += c * all[k]; c = c * k / (n - k + 1); }
    printf("%d %s %s   (at most %zu entries)\n", n, text(systems).c_str(), text(cover).c_str(), most); fflush(stdout);
  }
}
