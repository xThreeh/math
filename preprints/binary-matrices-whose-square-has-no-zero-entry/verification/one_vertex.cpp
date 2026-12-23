// The number a(n) of n x n matrices with entries 0 and 1 whose square has no zero entry, for n = 2, ..., 7.
//
// The program runs over all the matrices A of order m = n - 1 and counts the ways to add a last vertex z, which has the
// set c of vertices with an arc to z, the set r of vertices with an arc from z, and perhaps a loop. A family of subsets
// of the m vertices is one word of 64 bits, with one bit for each subset, so the conditions on c or on r are
// intersections of words.
//
// g++ -O3 -march=native -fopenmp -o one_vertex one_vertex.cpp && ./one_vertex 7
#include <cstdint>
#include <cstdio>
#include <cstdlib>
typedef uint64_t word;

int main(int argc, char** argv) {
    int top = argc > 1 ? atoi(argv[1]) : 6;
    for (int n = 2; n <= top && n <= 7; n++) {
        const int m = n - 1, sets = 1 << m, full = sets - 1;
        // meets[s]: the subsets that meet s. contains[s]: the subsets that contain s.
        word meets[64], contains[64];
        for (int s = 0; s < sets; s++) {
            meets[s] = contains[s] = 0;
            for (int t = 0; t < sets; t++) {
                if (s & t) meets[s] |= word(1) << t;
                if ((s & t) == s) contains[s] |= word(1) << t;
            }
        }
        const long outer = 1L << m * (m - 1);  // the first m - 1 rows of A
        word total = 0;
#pragma omp parallel for schedule(dynamic, 1024) reduction(+ : total)
        for (long code = 0; code < outer; code++) {
            int row[6], column[6] = {0}, reach[64];
            for (int i = 0; i < m - 1; i++) {
                row[i] = code >> i * m & full;
                for (int j = 0; j < m; j++) column[j] |= (row[i] >> j & 1) << i;
            }
            reach[0] = 0;
            for (int i = 0; i < m - 1; i++)
                for (int s = 0; s < 1 << i; s++) reach[s | 1 << i] = reach[s] | row[i];
            const int half = 1 << (m - 1);
            word c0 = ~word(0), c1 = ~word(0);
            for (int i = 0; i < m - 1; i++) {
                c0 &= meets[row[i]];
                c1 &= meets[row[i]] | contains[1 << i];
            }
            for (int last = 0; last < sets; last++) {
                row[m - 1] = last;
                // the rows i and the columns j of the zeros of A^2
                int rows = 0, columns = 0;
                for (int i = 0; i < m; i++) {
                    int s = row[i], zero = full & ~(reach[s & (half - 1)] | (s & half ? last : 0));
                    if (zero) rows |= 1 << i;
                    columns |= zero;
                }
                word C0 = contains[rows] & c0 & meets[last], R0 = contains[columns];
                word C1 = contains[rows] & c1 & (meets[last] | contains[half]), R1 = R0;
                for (int j = 0; j < m; j++) {
                    int s = column[j] | (last >> j & 1) << (m - 1);
                    R0 &= meets[s];
                    R1 &= meets[s] | contains[1 << j];
                }
                total += word(__builtin_popcountll(C1)) * __builtin_popcountll(R1);
                if (R0)
                    for (; C0; C0 &= C0 - 1) total += __builtin_popcountll(R0 & meets[__builtin_ctzll(C0)]);
            }
        }
        printf("%d %llu\n", n, (unsigned long long)total);
        fflush(stdout);
    }
}
