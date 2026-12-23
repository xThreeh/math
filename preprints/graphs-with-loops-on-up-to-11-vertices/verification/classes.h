// Labelled graphs on m vertices, grouped into classes of isomorphic graphs. Each class is kept once, with the number of
// labelled graphs in it. Two graphs share a key only if a renaming of the vertices takes one to the other; when the
// search for the key is cut short, one class may appear as several entries, which does not change any count.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <mutex>
#include <string>
#include <vector>
#include <omp.h>
typedef unsigned __int128 u128;

struct Graph { int n; uint16_t adj[16]; };

struct Key {
  const Graph &g; u128 best = 0; int leaves = 0;
  struct Cells { int k; uint16_t c[16]; };
  explicit Key(const Graph &h) : g(h) { Cells p; p.k = g.n > 0; p.c[0] = (1u << g.n) - 1; search(p); }
  void refine(Cells &p) {
    for (bool changed = true; changed;) {
      changed = false;
      for (int d = 0; d < p.k; d++) for (int c = 0; c < p.k; c++) {
        uint16_t cell = p.c[c], by, part[17]; int parts = 0;
        if (!(cell & (cell - 1))) continue;
        uint16_t group[17] = {0}; by = p.c[d];
        for (uint16_t t = cell; t; t &= t - 1) { int v = __builtin_ctz(t); group[__builtin_popcount(g.adj[v] & by)] |= 1u << v; }
        for (int i = 0; i <= g.n; i++) if (group[i]) part[parts++] = group[i];
        if (parts == 1) continue;
        for (int i = p.k - 1; i > c; i--) p.c[i + parts - 1] = p.c[i];
        for (int i = 0; i < parts; i++) p.c[c + i] = part[i];
        p.k += parts - 1; changed = true;
      }
    }
  }
  void search(Cells p) {
    refine(p);
    int c = -1;
    for (int i = 0; i < p.k; i++) if (p.c[i] & (p.c[i] - 1)) { c = i; break; }
    if (c < 0) {
      u128 key = 0;
      for (int i = 1; i < p.k; i++) for (int j = 0; j < i; j++) key = key << 1 | ((g.adj[__builtin_ctz(p.c[i])] & p.c[j]) != 0);
      if (!leaves++ || key < best) best = key;
      return;
    }
    uint16_t cell = p.c[c], tried = 0;
    for (uint16_t t = cell; t; t &= t - 1) {
      int v = __builtin_ctz(t); bool twin = false;
      for (uint16_t s = tried; s; s &= s - 1) { int u = __builtin_ctz(s); twin |= (g.adj[u] & ~(1u << v)) == (g.adj[v] & ~(1u << u)); }
      if (twin) continue;
      if (tried && leaves >= 300) return;
      tried |= 1u << v;
      Cells q = p;
      for (int i = p.k - 1; i > c; i--) q.c[i + 1] = p.c[i];
      q.c[c] = 1u << v; q.c[c + 1] = cell & ~(1u << v); q.k++;
      search(q);
    }
  }
};

inline Graph graph_of(u128 key, int n) {
  Graph g; g.n = n; for (int i = 0; i < 16; i++) g.adj[i] = 0;
  for (int i = n - 1; i > 0; i--) for (int j = i - 1; j >= 0; j--, key >>= 1) if (key & 1) { g.adj[i] |= 1u << j; g.adj[j] |= 1u << i; }
  return g;
}

class Classes {  // table from keys to numbers of labelled graphs, shared by all threads
  struct Slot { u128 key, count; };
  struct Shard { std::mutex m; std::vector<Slot> s; size_t used = 0; };
  std::vector<Shard> shards;
  static uint64_t hash(u128 k) {
    uint64_t h = (uint64_t)k * 0x9E3779B97F4A7C15ull ^ ((uint64_t)(k >> 64) + 0x632BE59BD9B4E019ull) * 0xD6E8FEB86659FD93ull;
    h ^= h >> 32; h *= 0xD6E8FEB86659FD93ull; return h ^ h >> 32;
  }
  static void put(std::vector<Slot> &s, u128 key, u128 count, size_t &used) {
    for (size_t i = (hash(key) >> 10) & (s.size() - 1);; i = (i + 1) & (s.size() - 1)) {
      if (!s[i].count) { s[i] = {key, count}; used++; return; }
      if (s[i].key == key) { s[i].count += count; return; }
    }
  }
public:
  int n;
  explicit Classes(int vertices) : shards(1024), n(vertices) {}
  void add(const Graph &g, u128 count) {
    u128 key = Key(g).best; Shard &h = shards[hash(key) & 1023];
    std::lock_guard<std::mutex> lock(h.m);
    if (h.s.empty()) h.s.assign(16, {0, 0});
    if (3 * (h.used + 1) > 2 * h.s.size()) {
      std::vector<Slot> t(2 * h.s.size(), {0, 0}); size_t used = 0;
      for (auto &x : h.s) if (x.count) put(t, x.key, x.count, used);
      h.s.swap(t);
    }
    put(h.s, key, count, h.used);
  }
  size_t size() const { size_t t = 0; for (auto &h : shards) t += h.used; return t; }
  template <class F> void each(F f) const {  // f(graph, count), in parallel
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < 1024; i++) for (auto &x : shards[i].s) if (x.count) f(graph_of(x.key, n), x.count);
  }
};

inline std::string text(u128 x) { std::string s; do s += char('0' + int(x % 10)); while (x /= 10); std::reverse(s.begin(), s.end()); return s; }

class Sum {  // one 128-bit total for each thread
  std::vector<u128> part;
public:
  Sum() : part(16 * omp_get_max_threads(), 0) {}
  void add(u128 x) { part[16 * omp_get_thread_num()] += x; }
  u128 total() const { u128 t = 0; for (u128 x : part) t += x; return t; }
};
