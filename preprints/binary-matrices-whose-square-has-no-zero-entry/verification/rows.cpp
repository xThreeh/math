// The number a(n) of n x n matrices with entries 0 and 1 whose square has no zero entry, for n = 2, ..., 7, by rows.
//
// It does not add a vertex, as one_vertex.cpp does. Let N_i be the set of the columns of the ones of row i. Entry (i,j)
// of the square is not zero if and only if some k in N_i has j in N_k. The program fixes the rows 0, ..., n-2 and counts
// the last rows N_z, z = n - 1, that satisfy three conditions:
//   for i < z with z not in N_i, the union of the N_k, k in N_i, is everything;
//   for i < z with z in N_i, N_z contains the columns missing from the union of the N_k, k in N_i, k < z;
//   for each column j, N_z contains some k < z with j in N_k, or it contains both z and j.
// Row 0 is taken up to a permutation of the vertices 1, ..., n-1, which preserves the property: only its loop and the
// number s of its other ones matter, with weight binomial(n-1, s). With the argument "all" the program runs every row 0.
// With "probe" it runs one case in 1009, to measure the time; its counts are then not the values.
//
// g++ -O3 -march=native -fopenmp -o rows rows.cpp && ./rows FROM TO [all | probe]
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <omp.h>
typedef unsigned __int128 family;  // one bit for each subset of the columns

static int count(family f) { return __builtin_popcountll(uint64_t(f)) + __builtin_popcountll(uint64_t(f >> 64)); }

int main(int argc, char** argv) {
    int from = atoi(argv[1]), to = atoi(argv[2]);
    bool all = argc > 3 && !strcmp(argv[3], "all"), probe = argc > 3 && !strcmp(argv[3], "probe");
    for (int n = from; n <= to; n++) {
        const int z = n - 1, sets = 1 << n, full = sets - 1;
        static family meets[128], contains[128], own[7];
        for (int s = 0; s < sets; s++) {
            meets[s] = contains[s] = 0;
            for (int t = 0; t < sets; t++) {
                if (s & t) meets[s] |= family(1) << t;
                if ((s & t) == s) contains[s] |= family(1) << t;
            }
        }
        for (int j = 0; j < n; j++) own[j] = contains[1 << z | 1 << j];
        uint64_t total = 0;
        double start = omp_get_wtime();
        for (int first = 0; first < sets; first++) {
            // representative of row 0: the vertices 1..s, with or without the loop
            int others = first >> 1, s = __builtin_popcount(others);
            uint64_t weight = 1;
            if (!all) {
                if (others != (1 << s) - 1) continue;
                for (int k = 0; k < s; k++) weight = weight * (z - k) / (k + 1);
            }
            const int mid = n >= 3 ? n - 3 : 0;  // rows 1..n-3 in the outer loop, row n-2 in the inner loop
            long outer = 1L << n * mid, step = probe ? 1009 : 1;
            uint64_t part = 0;
#pragma omp parallel for schedule(dynamic, 256) reduction(+ : part)
            for (long code = 0; code < outer; code += step) {
                int row[7], column[7] = {0}, reach[64];
                row[0] = first;
                for (int i = 1; i <= mid; i++) row[i] = code >> n * (i - 1) & full;
                const int known = n >= 3 ? n - 2 : 1, y = known;  // rows 0..known-1 are fixed here
                bool dead = false;
                reach[0] = 0;
                for (int i = 0; i < known; i++) {
                    if (!row[i]) dead = true;
                    for (int t = 0; t < 1 << i; t++) reach[t | 1 << i] = reach[t] | row[i];
                    for (int j = 0; j < n; j++) column[j] |= (row[i] >> j & 1) << i;
                }
                const int old = (1 << known) - 1;
                int need_y = 0;  // columns that row y must contain, when row z cannot supply them
                for (int i = 0; i < known; i++) {
                    int missing = full & ~reach[row[i] & old];
                    if (!missing || row[i] >> z & 1) continue;
                    if (n >= 3 && row[i] >> y & 1) need_y |= missing;
                    else dead = true;
                }
                if (dead) continue;
                if (n == 2) {
                    int need = row[0] >> z & 1 ? full & ~reach[row[0] & 1] : 0;
                    family good = contains[need];
                    for (int j = 0; j < n; j++) good &= meets[column[j]] | own[j];
                    part += count(good);
                    continue;
                }
                family with[7], without[7];
                for (int j = 0; j < n; j++) {
                    without[j] = meets[column[j]] | own[j];
                    with[j] = meets[column[j] | 1 << y] | own[j];
                }
                for (int last = 1; last < sets; last++) {
                    if ((last & need_y) != need_y) continue;
                    int need = 0;
                    for (int i = 0; i < known; i++)
                        if (row[i] >> z & 1) need |= full & ~(reach[row[i] & old] | (row[i] >> y & 1 ? last : 0));
                    int missing = full & ~(reach[last & old] | (last >> y & 1 ? last : 0));
                    if (last >> z & 1) need |= missing;
                    else if (missing) continue;
                    family good = contains[need];
                    for (int j = 0; j < n; j++) good &= last >> j & 1 ? with[j] : without[j];
                    part += count(good);
                }
            }
            total += weight * part;
            printf("  n=%d row0=%d weight=%llu count=%llu %.1fs\n", n, first, (unsigned long long)weight,
                   (unsigned long long)part, omp_get_wtime() - start);
            fflush(stdout);
        }
        printf("%d %llu\n", n, (unsigned long long)total);
        fflush(stdout);
    }
}
