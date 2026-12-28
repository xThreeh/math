# Lean proofs

The proofs of the collection are one project in Lean 4 (v4.37.1) with Mathlib (v4.37.1). Each paper keeps its own proof
in its folder, in `preprints/<paper>/lean/`: the proof, the statements without proofs (`Challenge/`) and the settings of
Comparator (`comparator/`). The file [`lakefile.toml`](../lakefile.toml) at the root of the repository joins them in one
project, so that Mathlib is downloaded once for all of them. To check them all, install Lean and run at the root:

```sh
lake exe cache get
lake build
```

Each manuscript with a Lean proof has its own library. The tables of four papers on graphical partitions share
`PartitionLists`, and `LoopGraphs` and `ForcedSplits` also use theorems of `DegreesWithLoops` and
`ConnectedGraphicalPartitions`; no other library imports another.
`lake build` followed by the name of a library checks only that one.

The folder `Challenge/` of each paper has the statements of the theorems without their proofs, to be read against the
paper. [Comparator](comparator/README.md) checks that the libraries prove exactly those statements. This folder keeps
what the papers share: the library `PartitionLists`, the programs that GitHub runs and the
[formalization catalogue](formalization.yaml).

## [`DerangementPowers`](../preprints/perfect-powers-among-the-first-hundred-thousand-derangement-numbers/lean/DerangementPowers/)

Proof for [Sun's conjecture on perfect powers among the first hundred thousand derangement numbers](../preprints/perfect-powers-among-the-first-hundred-thousand-derangement-numbers/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`numDerangements n` is the number of derangements of `n` objects.

| Theorem | Statement |
|---|---|
| `derangement_powers` | For `3 ≤ n ≤ 100000`, if `numDerangements n = y ^ k` with `y ≥ 2` and `k ≥ 2`, then `n = 4` |
| `four` | `D(4) = 3^2` |
| `recurrence` | `D(n+1) = (n+1) D(n) + (-1)^(n+1)` |
| `prime_exponent` | A perfect power `N` is `y^q` with `q` prime, `y ≥ 2` and `2^q ≤ N` |
| `residue` | If `l` is prime, `q` divides `l - 1` and `l` does not divide `y^q`, then `(y^q)^((l-1)/q) ≡ 1` modulo `l` |
| `not_power` | If every prime `q` with `2^q ≤ N` has a prime `l` for which that congruence fails, `N` is not a perfect power |

`Sieve.lean` has the lemmas of the sieve. `Walk.lean` has the checker and the proof that it is right: the kernel walks
the recurrence `D(m+2) = (m+1)(D(m) + D(m+1))` modulo `bigM` (`Data.lean`) and checks, for each `n`, a prime that divides
`D(n)` exactly once, or the exact powers of several primes and power residues. `Block00.lean` to `Block19.lean` are the
twenty parts of the walk, with their certificates, `States.lean` the residues where they meet, `Walked.lean` puts them
together and `Main.lean` has the theorem of the paper. The whole build takes a few minutes; each part takes about twenty
seconds.

## [`DetlefsCongruences`](../preprints/three-congruences-of-detlefs/lean/DetlefsCongruences/)

Proof for [Composite solutions of three congruences of Detlefs for Franel numbers and binomial coefficients up to ten million](../preprints/three-congruences-of-detlefs/README.md).

The build prints the axioms of the final theorem, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`franel n` is the Franel number `∑ C(n, k) ^ 3`.

| Theorem | Statement |
|---|---|
| `detlefs_of_check` | If `checkAll 100 = true`, then no `n` with `2 ≤ n < 10^7` that is not prime satisfies `franel n ≡ 2`, `C(3n, n) ≡ 3` or `C(4n, n) ≡ 4` modulo `n^3` |
| `franel_reduce`, `choose_reduce` | `F(pm) ≡ F(m)` modulo a prime `p` |
| `franel_sieve`, `three_sieve`, `four_sieve` | A solution `n` satisfies `F(n / p) ≡ c` modulo every prime `p` that divides `n` |
| `franel_prime` | Every prime `p` satisfies `f(p) ≡ 2` modulo `p^3` |

`Program.lean` is the search, written in Lean without Mathlib: for each `n` below `10^7` that is not prime it looks for a
prime `p` dividing `n` with `F(n / p) ≢ c` modulo `p`, digit by digit, or else shows `F(n) ≢ c` modulo `p^(3v)`.
`Lucas.lean` has Lucas' theorem for the Franel numbers, `Walk.lean` the invariant of the walk modulo `p^(3v)`, and
`Check.lean` proves `detlefs_of_check`.

## The run of the program

The kernel of Lean does not evaluate `checkAll 100`. The folder `../search` compiles `Program.lean` to a native program and
runs it:

    cd ../search
    ./build.sh
    ./run.sh 8

`../search/output.txt` is the output of the run used in the paper: each of the 100 parts answered `true`. It was compiled
with Lean v4.37.1. So, beyond Lean, the theorem of the paper trusts the Lean compiler and the computer that ran it.

## [`ZetaTails`](../preprints/integer-part-of-the-reciprocal-tails/lean/ZetaTails/)

Proof for [Recurrences for the integer part of the reciprocal tails of ζ(4) and ζ(5)](../preprints/integer-part-of-the-reciprocal-tails/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`a n` is the integer part of the reciprocal of `tail n`, the sum of `1/h^4` over all `h > n`. `b n` and `tail5 n` are the same
with the exponent 5.

| Theorem | Statement |
|---|---|
| `tail_eq` | `tail n` is the sum of the whole series minus its first `n` terms |
| `closed_form` | `a n = 3n³ + (9n² + 7n)/2 + 1 + ⌊n/4⌋` for all `n ≥ 1` |
| `recurrence` | `a n = 3a(n-1) - 3a(n-2) + a(n-3) + a(n-4) - 3a(n-5) + 3a(n-6) - a(n-7)` for all `n ≥ 8` |
| `printed_fails` | With `-a(n-2)` in place of `-3a(n-2)`, the right-hand side is greater than `a n` for all `n ≥ 8` |
| `tail5_eq` | `tail5 n` is the sum of the whole series minus its first `n` terms |
| `closed_form5` | `b n = 4m⁴ - 8m³ + 9m² - 5m + ⌊(m+1)(m-2)/3⌋` with `m = n + 1`, for all `n ≥ 3` |
| `recurrence5` | `b n = 4b(n-1) - 6b(n-2) + 5b(n-3) - 5b(n-4) + 6b(n-5) - 4b(n-6) + b(n-7)` for all `n ≥ 10` |
| `ferreira5` | `b n = (2n+1)(n³ + (n+1)³) + c(n-1)` for all `n ≥ 2`, where `c` is the sequence A183861 |

`Basic.lean` has the definitions and the formula, `Main.lean` the recurrences, and `Five.lean` the exponent 5.

## [`Erdos677`](../preprints/blocks-of-four-consecutive-integers/lean/Erdos677/)

Proof for [Proof that two disjoint blocks of four consecutive integers have different least common multiples](../preprints/blocks-of-four-consecutive-integers/README.md).

The build prints the axioms of the final theorems, which are at most the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis, and the library does not use
Mathlib.

`lcm2 n` and `lcm4 n` are the least common multiples of the two and of the four integers that follow `n`. The library also
proves quadratic reciprocity for the Jacobi symbol, which the proof uses.

| Theorem | Statement |
|---|---|
| `erdos677_k4_iff` | For `n < m`, `lcm4 n = lcm4 m` exactly when `n = 1` and `m = 2` |
| `erdos677_k4_disjoint` | If `m ≥ n + 4`, then `lcm4 n ≠ lcm4 m` |
| `erdos677_k2` | If `n < m`, then `lcm2 n ≠ lcm2 m` |

## [`AttackingKings`](../preprints/kings-with-up-to-4-attacking-pairs/lean/AttackingKings/)

Proof for [Kings with up to 4 attacking pairs on boards up to 16×16](../preprints/kings-with-up-to-4-attacking-pairs/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`e n r j` is the number of placements on a board with `r + 1` rows and `n` columns with `j` attacking pairs of kings,
`f n r B j` counts those whose last row is `B`, and `atMost K n` is the number of placements on the `n × n` board with at
most `K` attacking pairs. `count n j` is a program that adds the squares one at a time in reading order and keeps the
occupation of the last `n + 1` squares, and `check` compares it with the table of the paper.

| Theorem | Statement |
|---|---|
| `first_row` | `f n 0 B j` is 1 if `B` has `j` pairs of consecutive columns, and 0 otherwise |
| `next_row` | `f n (r+1) B j` is the sum, over the rows `A`, of `f n r A` at `j` minus the pairs inside `B` and between `A` and `B` |
| `last_row` | `e n r j` is the sum of `f n r B j` over the rows `B` |
| `count_eq` | For `n ≥ 3` and `j ≤ 4`, `count n j = e n (n - 1) j` |
| `table_of_check` | If `check` is `true`, `atMost 2 n`, `atMost 3 n` and `atMost 4 n` are the values of the table for `10 ≤ n ≤ 16` |

- `Rows.lean`: the recurrence over the rows.
- `Program.lean`: the program. It has no proofs, and it is the program that runs.
- `Cells.lean`: the program counts the placements, and the table follows from `check`.
- `Main.lean`: runs the program for `n ≤ 16`.

The program is too long for the kernel of Lean, so it runs compiled: `lake build kings` and `.lake/build/bin/kings`.
On December 27, 2026 it printed `check = true` after 226 seconds on one computer; the output is
[`verification/lean-run.txt`](../preprints/kings-with-up-to-4-attacking-pairs/verification/lean-run.txt). The table
therefore rests on these theorems and also on the compiler of Lean and the computer that ran the program.

## [`RightTriangles`](../preprints/right-triangles-in-lattice-grids/lean/RightTriangles/)

Proof for [Recurrence for right triangles in lattice grids of fixed width](../preprints/right-triangles-in-lattice-grids/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`T k n` is the number of right triangles with vertices in the grid `{0..n} × {0..k}`. `obliques k` is the set of right
triangles in the rows `0..k` with no leg parallel to an axis, one for each class up to horizontal translation, `extent` is the
difference between the largest and the smallest abscissa, `D k` the number of these triangles and `E k` the sum of their extents.

| Theorem | Statement |
|---|---|
| `extent_le`, `four_of_largest_extent`, `two_of_largest_extent` | The extent is at most `k² + 1`. Exactly four triangles reach it for `k ≥ 2`, and two for `k = 1` |
| `D_eq`, `E_eq` | `D k` and `E k` as sums over the divisors of the products `i * j` |
| `T_formula` | `T k n` for all `k` and `n`, as a sum over divisors |
| `coefficients` | `T k n = k(k+1)n² + (k(k+1) + D k)n + D k - E k` for all `n ≥ k²` |
| `excess` | For `k ≥ 2`, `T k n` is greater than this polynomial by 4 at `n = k² - 1` |
| `recurrence` | For `k ≥ 2`, `T k n = 3 T k (n-1) - 3 T k (n-2) + T k (n-3)` for all `n > k² + 2` |
| `recurrence_fails` | For `k ≥ 2`, at `n = k² + 2` the right-hand side is greater than the left-hand side by 4 |
| `failures_three`, `failures_four` | For `k = 3` and `n > 8` the recurrence fails only at 10 and 11, and for `k = 4` and `n > 11` only at 13, 14, 17 and 18 |
| `table_correct` | The coefficients of the polynomial for `k = 1..20` |

`Basic.lean` and `Step.lean` have the definitions and the second difference of `T k`, `Oblique.lean`, `Axis.lean` and
`Full.lean` the triangles that touch both vertical sides of the grid, `Main.lean` the recurrence, `Extent.lean` and
`Count.lean` the triangles up to translation and their count with divisors, `Formula.lean` the coefficients, and
`Table.lean` the values.

## [`SquareWithoutZeros`](../preprints/binary-matrices-whose-square-has-no-zero-entry/lean/SquareWithoutZeros/)

Proof for [The number of 7×7 binary matrices whose square has no zero entry](../preprints/binary-matrices-whose-square-has-no-zero-entry/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`Good M` says that every ordered pair is joined by a walk of length two of `M`.

| Theorem | Statement |
|---|---|
| `square_ne_zero` | The square of a binary matrix has no zero entry if and only if its relation is `Good` |
| `good_extend` | The four conditions for a matrix with one more row and column |
| `card_extensions` | The number of extensions of a given matrix |
| `card_good` | The number for one more vertex, as a sum over all the matrices of the previous order |
| `symmetry` | The numbers of matrices fixed by the even permutations add up to a multiple of `n!/2` |
| `good_rows` | The three conditions on the rows |
| `card_rows` | The number as a sum over the choices of the first `n - 1` rows |
| `card_first_row` | The number of matrices with a given row depends only on the size of that row and on its loop |

The value for `n = 7` is a computation of the programs and is not part of this proof.

## [`HamiltonianLoops`](../preprints/graphs-with-loops-on-up-to-11-vertices/lean/HamiltonianLoops/)

Proof for [Hamiltonian and non-Hamiltonian labeled graphs with loops on up to 11 vertices](../preprints/graphs-with-loops-on-up-to-11-vertices/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`h(n)` is the number of Hamiltonian simple graphs on `n ≥ 2` labeled vertices.

| Theorem | Statement |
|---|---|
| `card_hamiltonian` | The Hamiltonian graphs with loops allowed are `2^n h(n)` |
| `card_simple` | There are `2^C(n,2)` simple graphs |
| `card_not_hamiltonian` | The graphs with loops allowed that are not Hamiltonian are `2^n (2^C(n,2) - h(n))` |
| `adding_a_vertex` | For `n ≥ 3`, `h(n)` is the sum of `2^(n-1) - i(E(G))` over the graphs `G` on `n - 1` vertices, where `i` counts the independent sets and `E(G)` joins the ends of the Hamiltonian paths of `G` |
| `table` | For `2 ≤ n ≤ 11`, if `h(n)` is the value `published n` of OEIS A326208, the numbers of Hamiltonian and non-Hamiltonian graphs with loops are `tableH n` and `tableN n`, the table of the paper |

The theorem `table` takes the values of `h(n)` published by Wiseman and Hüffner in A326208 as its hypothesis. The
evaluation of `adding_a_vertex` for `n ≤ 11`, which confirms them, is a computation of the programs and is not part of
this proof. The row `n = 1` of the table follows the convention of the OEIS and is not part of it either.

## [`PartialTripleSystems`](../preprints/triple-systems-without-isolated-points-on-up-to-13-points/lean/PartialTripleSystems/)

Proof for [Partial triple systems without isolated points on up to 13 points](../preprints/triple-systems-without-isolated-points-on-up-to-13-points/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`s G` is the number of sets of triangles of `G` with no two sharing two points, `b` counts the partial triple systems on
a set of points, and `a` those that cover every point.

| Theorem | Statement |
|---|---|
| `system_top` | For the complete graph, the sets counted by `s` are the partial triple systems |
| `removal` | `s G` is the sum, over the matchings `M` among the neighbours of a vertex `v`, of `s` for `G` without `v` and without `M` |
| `binomial` | `b(n)` is the sum of `C(n, k) a(k)` |

The inverse formula, the grouping of isomorphic graphs and the table of values are not part of this proof.

## [`HamiltonianPaths`](../preprints/digraphs-without-a-hamiltonian-path-on-up-to-7-vertices/lean/HamiltonianPaths/)

Proof for [Labeled digraphs without a Hamiltonian path on up to 7 vertices](../preprints/digraphs-without-a-hamiltonian-path-on-up-to-7-vertices/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`E D X` and `S D X` are the last and the first vertices of the Hamiltonian paths of the digraph `D` on the set `X`.

| Theorem | Statement |
|---|---|
| `no_path_iff` | The condition for a digraph with one more vertex to have no Hamiltonian path |
| `card_avoid` | The number of sets that avoid a given set of vertices is a power of 2 |
| `card_no_path` | The digraphs without a Hamiltonian path are `2^(n(n-1))` minus those that have one |
| `values` | For `2 ≤ n ≤ 7`, if the digraphs with a Hamiltonian path are `published n`, the values of OEIS A326217, those without one are `table n`, the table of the paper |

The theorem `values` takes the values published by Wiseman and Dobbelaere in A326217 as its hypothesis. The count by
subsets that adds one vertex at a time, which confirms them, is a computation of the programs and is not part of this
proof. The row `n = 1` of the table follows the convention of the OEIS and is not part of it either.

## [`OneTriangle`](../preprints/graphs-with-exactly-one-triangle-on-up-to-14-vertices/lean/OneTriangle/)

Proof for [Labeled graphs with exactly one triangle on up to 14 vertices](../preprints/graphs-with-exactly-one-triangle-on-up-to-14-vertices/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`a m` counts the labeled graphs with `m` triangles, and `c m` those of them without isolated vertices.

| Theorem | Statement |
|---|---|
| `binomial` | `a m` for `n` vertices is the sum of `C(n, k)` times `c m` for `k` vertices, for every `m` |
| `outside` | For `n ≥ 3`, `a 1` is `C(n, 3)` times the sum, over the graphs `K` without triangles on `n - 3` vertices, of the ordered triples of pairwise disjoint independent sets of `K` |

| `values` | For `n ≤ 14`, if `c 1` for `k ≤ n` vertices is the value `published k` of OEIS A372171, `a 1` for `n` vertices is `table n`, the table of the paper |

The paper is the case `m = 1`. The theorem `values` takes the values of `c 1` published by Wiseman and Jovovic in
A372171 as its hypothesis. The evaluation of `outside` for `n ≤ 14`, which confirms them, is a computation of the
programs and is not part of this proof.

## [`HamiltonSquares`](../preprints/multiplication-theorem-for-squares-of-hamilton-cycles/lean/HamiltonSquares/)

Proof for [A multiplication theorem for squares of Hamilton cycles](../preprints/multiplication-theorem-for-squares-of-hamilton-cycles/README.md).

The build uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. Each single order is
checked in the kernel, one row of neighbours at a time. On Linux with 12 threads the whole build takes about three minutes
once Mathlib is there. `lake build HamiltonSquares.Results` checks the first two theorems alone.

| Theorem of the paper | In Lean |
|---|---|
| 1, multiplication by 13, 17 and 29 | `sqDec_mul13`, `sqDec_mul17`, `sqDec_mul29` |
| 2, families `m q` | `sqDec_9_mul`, `sqDec_13_mul`, `sqDec_17_mul`, `sqDec_21_mul`, `sqDec_25_mul`, `sqDec_29_mul`, `sqDec_37_mul` |
| 3, single orders | `sqDec_73` to `sqDec_253`, one in each file `Order<n>.lean`, from the cycles in `Cycles<n>.lean` |

The proof does not cover the primes solved by Parczyk, Rathke and Szabó, which the paper cites, nor the count of solved
orders up to 2000.

## [`BanLinial`](../preprints/failure-of-the-ban-linial-conjecture-on-q-internal-partitions/lean/BanLinial/)

Proof for [Failure of the Ban–Linial conjecture on q-internal partitions of regular graphs in all even degrees and in degrees 4 to 34](../preprints/failure-of-the-ban-linial-conjecture-on-q-internal-partitions/README.md).

The build prints the axioms of the final theorems, which are at most the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis, and the library does not use
Mathlib.

`G.Internal d s p` says that the vertices with `p` and those without it are an `s`-partition of the `d`-regular graph `G`:
both classes are non-empty, each vertex of the first has at least `s` neighbors in it, and each vertex of the second has
at least `d - s` neighbors in the second. Each theorem gives, for every `N`, a connected `d`-regular graph with at least
`N` vertices and no such partition.

| Theorem | Statement |
|---|---|
| `no_internal_partition` | `d + 1 = t (2k + 1)`, with `s < t k` or `d - s < t k` |
| `multiples_of_four` | `d + 1 = t m` with `m` one of 8, 12, 16, 20, 24, 28 and 32, and `s` or `d - s` below `t (m/2 - 1)` |
| `even_degree` | `d = 2k` and `s ≠ k` |
| `degree_one_mod_four` | `d = 4k + 1`, with `s ≠ 2k` and `s ≠ 2k + 1` |
| `small_degrees` | `d ≤ 34` and `0 < s < d`, for every `s` that is not one of the integers nearest to `d/2` |
| `five_twelfths` | `d ≥ 10`, with `s` or `d - s` below `5 (d + 1)/12` |
| `four_ninths` | `d ≥ 16`, with `s` or `d - s` below `4 (d + 1)/9` |

The finite computation for each `m` is evaluated by the kernel. For `m = 24` the search keeps few large numbers, so that
the library is checked with less memory than the arc-window version. For `m = 28` and `m = 32` (`d = 27, 31`), the proof
uses weighted cycle powers of period `2k + 1` (`W = 15, 17`), whose bitmasks fit in 4 KB and 16 KB. The values of `s`
nearest to `d/2` are not covered.

## [`Kneser94`](../preprints/pebbling-number-of-the-kneser-graph/lean/Kneser94/)

Proof for [Proof that the pebbling number of the Kneser graph K(9,4) is at most 131](../preprints/pebbling-number-of-the-kneser-graph/README.md).

The build prints the axioms of the final theorems, which are at most the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis, and the library does not use
Mathlib.

A vertex is a number below 512 whose binary digits mark the four elements of the set. `Solvable r C` says that some
sequence of moves brings a pebble from the configuration `C` to the vertex `r`, and `size C` is the number of pebbles.

| Theorem | Statement |
|---|---|
| `pebbling_le_131` | If `size C ≥ 131`, then `Solvable r C`, for every vertex `r` |
| `number_of_vertices` | The graph has 126 vertices |

The lower bound 126 of the paper is not in Lean.

## [`EighteenLines`](../preprints/eighteen-lines-at-angles-of-at-least-60-degrees/lean/EighteenLines/)

Proof for [Proof that among eighteen lines at angles of at least 60 degrees in five dimensions one projects on a given plane above one third](../preprints/eighteen-lines-at-angles-of-at-least-60-degrees/README.md).

The two theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement of the paper | In Lean |
|---|---|
| Theorem 1 | `eighteen_lines_plane` |
| Proposition 2 | `constant_le` |

- `Scalar.lean`: the inequality for the eighteen squared lengths.
- `Energy.lean`: the lift to dimension 14 and the lower bound for the energy.
- `Main.lean`: the three vectors of the plane, the upper bound and Theorem 1.
- `Example.lean`: the example, taken from the root system D5.

## [`DegreesWithLoops`](../preprints/degree-sequences-of-graphs-with-loops-n-up-to-36/lean/DegreesWithLoops/)

Proof for [Partitions of 2*n* that are not degree sequences of graphs with loops, *n* ≤ 36](../preprints/degree-sequences-of-graphs-with-loops-n-up-to-36/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

The graphs have at most one loop at each vertex, and a loop adds 2 to the degree.

| Theorem | Statement |
|---|---|
| `move_loop` | A loop can be moved to a vertex of the same or larger degree without changing any degree |
| `loops_first` | If the degrees do not increase, the loops can be placed on the first `j` vertices, for some `j` |
| `cairns_mendan` | The theorem of Cairns and Mendan: a partition of an even number into `m` parts is the degree sequence of such a graph if and only if, for `1 ≤ j ≤ m`, the first `j` parts add up to at most `j(j+1)` plus the sum of `min(λ_i, j)` over the other parts |
| `values` | If `check 37` returns `true`, the number of partitions of `2n` that are not degree sequences of such graphs is the value of the table, for `0 ≤ n ≤ 36` |

The table is proved in `Values.lean` from a program written in Lean, in `Table.lean`. Lean proves that if the program
`check 37` returns `true`, the values of the table are right (`0 ≤ n ≤ 36`). The program is too long for the kernel of Lean, so
it was compiled and run with `lake exe partition_values check loops 37`: it returned `true` in 312 seconds on
December 27, 2026. The values therefore rest on these theorems and also on the compiler of Lean and the computer that
ran the program. The counts themselves are made by `PartitionLists`.

## [`ConnectedGraphicalPartitions`](../preprints/connected-graphical-partitions-of-2n-for-n-up-to-36/lean/ConnectedGraphicalPartitions/)

Proof for [Connected graphical partitions of 2*n* for *n* ≤ 36](../preprints/connected-graphical-partitions-of-2n-for-n-up-to-36/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

| Theorem | Statement |
|---|---|
| `connGraphical_iff` | For `n ≥ 1`, a graphical partition of `2n` is connected graphical if and only if it has at most `n + 1` parts |
| `graphical_iff_erdosGallai` | The theorem of Erdős and Gallai: a partition of an even number is graphical if and only if its parts satisfy the inequalities |
| `connGraphical_iff_erdosGallai` | For `n ≥ 1`, a partition of `2n` is connected graphical if and only if it has at most `n + 1` parts and satisfies the inequalities |
| `card_connGraphical` | The number of connected graphical partitions of `2n` is the number of partitions with these two properties |
| `values` | If `check 36` returns `true`, the number of connected graphical partitions of `2n` is the value of the table, for `1 ≤ n ≤ 36` |

`Criterion.lean` has the definitions and the first theorem, `Diagrams.lean` and `ErdosGallai.lean` the theorem of
Erdős and Gallai for Young diagrams, and `Inequalities.lean` the others.

The table is proved in `Values.lean` from a program written in Lean, in `Table.lean`. Lean proves that if the program
`check 36` returns `true`, the values of the table are right (`1 ≤ n ≤ 36`). The program is too long for the kernel of Lean, so
it was compiled and run with `lake exe partition_values check connected 36`: it returned `true` in 243 seconds on
December 27, 2026. The values therefore rest on these theorems and also on the compiler of Lean and the computer that
ran the program. The counts themselves are made by `PartitionLists`.

## [`GraphicalPartitionsFormula`](../preprints/connected-graphical-partitions-and-68-corrected-values/lean/GraphicalPartitionsFormula/)

Proof for [A formula for connected graphical partitions and 68 corrected values of the number of graphical partitions](../preprints/connected-graphical-partitions-and-68-corrected-values/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

| Theorem | Statement |
|---|---|
| `proportion` | The proportion of the graphical partitions of `2n` that are not connected graphical is `O(n^(3/2) exp(-(2 - √2) π √(n/3)))` |
| `card_graphical` | For `n ≥ 1`, the graphical partitions of `2n` are the connected graphical ones and `p(0) + ... + p(n-2)` more (A000569, A320921, A000070) |
| `connGraphical_iff` | For `n ≥ 1`, a graphical partition of `2n` is connected graphical if and only if it has at most `n + 1` parts |
| `exists_forest` | Positive integers with sum `2n`, at least `n + 1` of them, are the degrees of a forest |
| `card_many_parts` | The partitions of `2n` with at least `n + 2` parts are `p(0) + ... + p(n-2)` |
| `values` | If `check i` returns `true` for the 29 moduli, the number of graphical partitions of `2n` is the value of the table, for `1 ≤ n ≤ 860` |

`Basic.lean` has the count of partitions and `Connected.lean` the definitions and the part about graphs.
`Proportion.lean` proves the bound for the proportion of exceptions. Instead of the formula of Hardy and Ramanujan it
uses two elementary bounds proved here: the partitions of the numbers up to `n` are at most `2 √α exp(π √(2n/3))`, with
`α = π/√(6n)`, and the graphical partitions of `2n` are at least `c exp(π √(4n/3)) / (2n)^(7/4)`. The second one counts
the partitions without parts equal to 1, by the inequality of Erdős and Richmond, whose proof with the Erdős–Gallai
criterion is in `ErdosGallai.lean`.

The table of the number of graphical partitions of `2n`, `n ≤ 860`, with the 68 corrected values, is proved in
`Values.lean` from the recurrence of Kohnert. `Rows.lean` writes the theorem of Erdős and Gallai, in the form of
Nash-Williams, with the list of the parts; `Durfee.lean` and `Decompose.lean` cut a partition at its Durfee square into
two lists of columns, and `Pairs.lean` counts these pairs by removing the first column of both. The program, in
`Kohnert.lean` and `Table.lean`, computes the counts modulo each of 29 primes below `2^61`, and `Checker.lean` proves
what it computes. Lean proves that if `check i` returns `true` for `i < 29`, the values of the table are right
(`1 ≤ n ≤ 860`): the counts agree modulo the product of the primes, which is larger than `2^1720`, and the counts and
the values are smaller than `2^1720`. The program is too long for the kernel of Lean, so it was compiled and run with
`lake exe graphical_values K` for `K = 0, ..., 28`: each check took between 354 and 519 seconds and at most 589 MB of memory, 3.6 hours in all. The values therefore rest on these theorems and also on the
compiler of Lean and the computer that ran the program.

## [`LoopGraphs`](../preprints/connected-graphs-with-loops-for-n-up-to-36/lean/LoopGraphs/)

Proof for [Partitions of 2*n* that are degree sequences of connected graphs with loops, for *n* ≤ 36](../preprints/connected-graphs-with-loops-for-n-up-to-36/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

| Theorem | Statement |
|---|---|
| `connLoopGraphical_iff` | For `n ≥ 1`, a loop-graphical partition of `2n` is connected loop-graphical if and only if it has at most `n + 1` parts and is not `2 + 2` |
| `card_loopGraphical` | For `n ≥ 3`, the loop-graphical partitions of `2n` are the connected loop-graphical ones and `p(0) + ... + p(n-2)` more |
| `values` | If `check 36` returns `true`, the number of connected loop-graphical partitions of `2n` is the value of the table, for `1 ≤ n ≤ 36` |

`Loops.lean` has the definitions and the proofs for graphs with loops. `Basic.lean` and `Connected.lean` have
the count of partitions and the theorem for simple graphs that they use. `Values.lean` shows that the graphs with
loops of this library and those of `DegreesWithLoops` give the same partitions, and uses the theorem of Cairns and
Mendan proved there.

The table is proved in `Values.lean` from a program written in Lean, in `Table.lean`. Lean proves that if the program
`check 36` returns `true`, the values of the table are right (`1 ≤ n ≤ 36`). The program is too long for the kernel of Lean, so
it was compiled and run with `lake exe partition_values check connected-loops 36`: it returned `true` in 293 seconds on
December 27, 2026. The values therefore rest on these theorems and also on the compiler of Lean and the computer that
ran the program. The counts themselves are made by `PartitionLists`.

## [`ForcedSplits`](../preprints/forcibly-connected-partitions-of-2n-for-n-up-to-40/lean/ForcedSplits/)

Proof for [Forcibly connected partitions of 2*n* for *n* ≤ 40](../preprints/forcibly-connected-partitions-of-2n-for-n-up-to-40/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

| Theorem | Statement |
|---|---|
| `forciblyConnected_iff` | A nonempty list of degrees is not the union of two nonempty graphical ones if and only if every graph with those degrees is connected |
| `exists_small_split` | A list of `k` positive degrees that is not forcibly connected and contains `m` is the union of two nonempty graphical lists, one of them with at least 2 and at most `k - m - 1` elements |
| `forciblyConnected_of_card_le` | Positive degrees with an element `m` and at most `m + 2` elements are forcibly connected |
| `values` | If `check 40` returns `true`, the number of forcibly connected graphical partitions of `2n` is the value of the table, for `1 ≤ n ≤ 40` |

In these statements a list with no graph counts as forcibly connected, so for a graphical partition they are
those of the paper, with its largest part as `m`. `Values.lean` uses the theorem of Erdős and Gallai proved in
`ConnectedGraphicalPartitions`.

The table is proved in `Values.lean` from a program written in Lean, in `Table.lean`. Lean proves that if the program
`check 40` returns `true`, the values of the table are right (`1 ≤ n ≤ 40`). The program is too long for the kernel of Lean, so
it was compiled and run with `lake exe partition_values check forced 40`: it returned `true` in 5191 seconds on
December 27, 2026. The values therefore rest on these theorems and also on the compiler of Lean and the computer that
ran the program. The counts themselves are made by `PartitionLists`. The values of `g(n)` and their ratio are not part of
this proof.

## [`ForciblyConnected`](../preprints/almost-no-graphical-partition-is-forcibly-connected/lean/ForciblyConnected/)

Proof for [Almost no graphical partition is forcibly connected](../preprints/almost-no-graphical-partition-is-forcibly-connected/README.md).

The build prints the statements of the final theorems and the axioms they rest on, which are the
three standard ones of Lean (`propext`, `Classical.choice`, `Quot.sound`).

| File | Content |
|---|---|
| `Combinatorics.lean` | Definitions, first inequality, critical partitions, the injections, the weight bound |
| `Boltzmann.lean` | Counting partitions with small gaps and with a small Durfee square |
| `Estimates.lean` | Bounds for the products that appear in the count |
| `SuccessiveRanks.lean` | Partitions of `N` with a nonnegative successive rank inject into the partitions of `N - 1` |
| `ErdosGallai.lean` | The Nash-Williams form of the Erdős–Gallai theorem, and `A(n) ≥ p(2n) - p(2n-1)` |
| `PartitionCounting.lean` | The recurrence for `p(N)`, and `p(2n) ≤ (2n+2) A(n)` |
| `PartitionGrowth.lean` | A lower bound for `p(N)`, by the elementary method of Erdős |
| `Main.lean` | The theorem, `F(n)/A(n) → 0` and `A(n-1)/A(n) → 1` |
| `Axioms.lean` | Prints the final statements and their axioms |

No published theorem is taken as a hypothesis. The Nash-Williams form of the Erdős–Gallai theorem
(Rousseau and Ali 1995) and the inequality `A(n) ≥ p(2n) - p(2n-1)` (Erdős and Richmond 1993) are proved here.
The note also quotes the Hardy–Ramanujan formula and the estimate for `p(N) - p(N-1)`. The Lean proof
does not need them: it uses a weaker lower bound, `p(N) ≥ c · exp(π√(2N/3)) / N³⁰`, which it proves and
which is enough because a power of `N` only changes the constant of the theorem.

The first inequality, `F(n) + A(n-1) ≤ A(n)` for `n ≥ 2` (`F_add_le`), needs no estimate.
Section 4 of the note uses the asymptotic value of `∏ 1/(1 - x^k)`. The Lean proof uses instead
the bound `∏ 1/(1 - x^k) ≤ exp(π²/(6α))`, which is enough.

## [`ForcedFormula`](../preprints/exact-formula-for-the-number-of-forcibly-connected-graphical-partitions/lean/ForcedFormula/)

Proof for [An exact formula for the number of forcibly connected graphical partitions](../preprints/exact-formula-for-the-number-of-forcibly-connected-graphical-partitions/README.md).

The build prints the axioms of the final theorem, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

For the partitions of `2n`, `A n` counts the graphical ones, `F n` the forcibly connected ones, and `N n` the graphical
ones with at most one part equal to 1 that are not forcibly connected.

| Theorem | Statement |
|---|---|
| `F_formula` | `F n + A (n - 1) + N n = A n` for every `n ≥ 2` |
| `remove_leaves` | A graph that is not connected and has no isolated vertex can lose two leaves while every other vertex keeps its degree |

The values of `A`, `F` and `N` are computed by programs and are not part of this proof.

## [`ForciblyConnectedOrder`](../preprints/proportion-of-forcibly-connected-graphical-partitions-is-of-order/lean/ForciblyConnectedOrder/)

Proof for [The proportion of forcibly connected graphical partitions is of order 1/√*n*](../preprints/proportion-of-forcibly-connected-graphical-partitions-is-of-order/README.md).

The build uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. No published theorem is taken as a hypothesis.

| Statement of the paper | In Lean |
|---|---|
| Theorem 1, the upper bound for `n >= 2` | `fraction_le` in `UpperBound.lean` |
| Theorem 1, both bounds for large `n` | `exact_order` in `LowerBound.lean` |
| Corollary 2 | `falls_eventually` in `LowerBound.lean` |
| Theorem 3 | `card_parts_eq`, `conjecture_three_end` in `ConjectureThree.lean` |
| Theorem 4 | `largest_stable`, `conjecture_seven_end` in `ConjectureSeven.lean` |

The proof in Lean of the large scales (`LargeScale.lean`) and of the bound for rare partitions differs in detail from the
one in the paper. The list of the ten common values of Theorem 4 is a computation, outside the proof.

## [`ForciblyBiconnected`](../preprints/proportion-of-forcibly-biconnected-graphical-partitions-is-not-monotone/lean/ForciblyBiconnected/)

Proof for [The proportion of forcibly biconnected graphical partitions is not monotone](../preprints/proportion-of-forcibly-biconnected-graphical-partitions-is-not-monotone/README.md).

The build uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement of the paper | In Lean |
|---|---|
| Theorem 1, the four counts | `F_eight`, `F2_eight`, `F_nine`, `F2_nine` in `Values.lean` |
| Theorem 1, the proportion rises | `ratio_up`, `not_antitone` |
| The split criterion | `Splitting.lean` |
| The program that counts, and its correctness | `Counting.lean` |

The counts for the other values of `n` and the third program are outside the proof.

## [`LensShearTen`](../preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/lean/LensShearTen/)

Proof for [An isothermal elliptical galaxy with shear can have ten bright images](../preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/README.md).

`LensShearTen/Main.lean` proves that the equation `ζ = arcsin (k / conj ζ) + ω + α conj ζ`, with
`k = 2.028`, `α = -0.132` and `ω = 0.927 i`, has at least ten solutions with the principal arcsine
(`ten_bright_images`), all outside an ellipse with foci `±k` and axes in ratio `40 : 1`, and that
the bound of eight in Conjecture 4.1 (ii) of Khavinson and Lundberg (arXiv:0908.3310) therefore
fails (`not_at_most_eight`).

It does not cover the astrophysical model that leads to the equation, nor an upper bound for the
number of images.

Build it with Lean 4.37.1 and Mathlib 4.37.1 by `lake build`. The two theorems use only the axioms
`propext`, `Classical.choice` and `Quot.sound`. `leanchecker` accepts the file, and three altered
copies are rejected: a wrong center, a wrong shear and a count of eleven.

The [blueprint](../preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/lean/LensShearTen/BLUEPRINT.md) connects each step of this proof with the paper.

## [`LensShearBound`](../preprints/galaxy-with-shear-has-at-most-56-bright-images/lean/LensShearBound/)

Proof for [An isothermal elliptical galaxy with shear has at most 56 bright images](../preprints/galaxy-with-shear-has-at-most-56-bright-images/README.md).

`LensShearBound/Main.lean` proves that for every real `k > 0`, every complex shear `|α| < 1` and
every source `ω`, the equation `ζ = arcsin (k / conj ζ) + ω + α conj ζ` with the principal arcsine
has at most 56 solutions `ζ ≠ 0` (`encard_bright_le`). Khavinson and Lundberg (arXiv:0908.3310)
obtained a bound without shear and none with shear.

- `Count.lean`: zeros of a function between zeros of its derivative, and the polynomial of degree 24.
- `Branch.lean`: the two solutions of `|g'| = 1` for each angle.
- `Path.lean`: the level lines on which the solutions lie.
- `Crit.lean`: at most 54 critical points on a level line, and the choice of the direction.
- `Exit.lean`: at most two solutions without a critical point after them, and the bound of 56 in the
  strip `|Re u| < π / 2`.

The condition `ζ ≠ 0` is needed because Lean defines `k / 0` as `0`. The arcsine is taken in the open
strip. The values left out, with `k / conj ζ` real and of modulus at least 1, have `ζ` on the segment
between the foci, inside the galaxy. The proof does not cover the astrophysical model that leads to the
equation, the case `|α| ≥ 1`, or whether 56 is attained.

Build it with Lean 4.37.1 and Mathlib 4.37.1 by `lake build`. The theorem uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`. The package at Zenodo has the same proof for Lean 4.33.1:
there `leanchecker` accepts the six files, and six altered copies are rejected.

## [`A013927`](../preprints/reversing-40-piles/lean/A013927/)

Proof for [Reversing 40 piles in Winkler's sorting problem takes 1054 moves](../preprints/reversing-40-piles/README.md).

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis, and the library does not use
Mathlib.

A state is the list of the piles, each with its two cards. `ReachesGoal n seq` says that the moves `seq` are legal and
reverse the order of `n` piles.

| Theorem | Statement |
|---|---|
| `winkler_lower_bound` | If `n ≥ 2` and `ReachesGoal n seq`, then `2 * n * n ≤ 3 * seq.length + n` |
| `exact_a_40` | 40 piles need exactly 1054 moves |
| `exact_a_24` | 24 piles need exactly 376 moves |
| `exact_a_26` | 26 piles need exactly 442 moves |

Vaid published the values for 24 and 26 piles before.

## [`KimberlingHardCount`](../preprints/how-many-numbers-can-be-left-out/lean/KimberlingHardCount/)

Proof for [How many numbers can be left out of Kimberling's Hard Count](../preprints/how-many-numbers-can-be-left-out/README.md).

The build uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement of the paper | In Lean |
|---|---|
| Lemma 1 | `count_le` in `Passing.lean` |
| Theorem 2, and the remark on density | `card_missing_le`, `card_never_le`, `never_sparse` in `Missing.lean` |
| Theorem 3 | `card_le_of_noPass_from` in `Passing.lean` |
| Corollaries 4 and 5 | `passes_for_ever`, `one_new_of_noPass` in `Passing.lean` |
| Theorem 6 | `odd_never_written` in `OddStart.lean`, `never_written` in `EvenStart.lean` |

`run_from_one_exists`, `run_exists` and `wave_run_exists` show that the runs exist, so the statements are not empty.
The figures for 3000 steps are a computation, outside the proof.

## [`EntanglementAssistedCodes`](../preprints/entanglement-assisted-qubit-codes/lean/EntanglementAssistedCodes/)

Proof for [42 entanglement-assisted qubit codes that raise the known minimum distance](../preprints/entanglement-assisted-qubit-codes/README.md).

The file of [[30,8,14;18]] takes most of the time, more than half an hour. The build uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | In each file |
|---|---|
| The 2r operators commute on the n + c qubits | `commute` |
| They are independent | `independent` |
| The group needs c pairs | `ebits` |
| Every error on fewer than d qubits is detected | `distance` |
| Some error on d qubits is not detected | `distance_attained` |

`Basic.lean` has the operators, as pairs of bit masks, and the search that all the files use. The passage from these
operators to a quantum code is the theorem of Brun, Devetak and Hsieh (Science 314, 2006) and is not proved here. The
comparison with the known codes is not part of the proof.

## [`Rule30Period`](../preprints/an-eventual-period-of-the-center-column-of-rule-30/lean/Rule30Period/)

Proof for [An eventual period of the center column of Rule 30 needs T + P > 262144](../preprints/an-eventual-period-of-the-center-column-of-rule-30/README.md).

The proof uses only the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`). No published theorem is
taken as a hypothesis, and the library does not use Mathlib.

`cell t p` is the color of the cell at position `p` after `t` steps of Rule 30 from one black cell, and `center t` is `cell t 0`.

| Theorem | Statement |
|---|---|
| `transient_add_period_gt` | If `P > 0` and `center (t + P) = center t` for every `t ≥ T`, then `262144 < T + P` |

- `good_step`, `loop_spec`, `inv_succ`: the computation of the column on rows packed as natural numbers is right.
- `add_pieces`: compiled code writes the row at the beginning of each of the 129 pieces, and the kernel of Lean checks each
  piece, so the proof does not depend on that code.
- `occ_zero`: the block of 40 cells at 262144 does not occur earlier.

## [`IgnatowskyN1`](../preprints/dimension-n-1-with-a-proof-in-lean/lean/IgnatowskyN1/)

Proof for [Ignatowsky's theorem in dimension *n*+1 with a proof in Lean](../preprints/dimension-n-1-with-a-proof-in-lean/README.md).

The build uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement of the paper | In Lean |
|---|---|
| Hypotheses (H1) to (H7) | the structure `Family` in `Basic.lean` |
| The boost, equation (1) | `boost` in `Basic.lean` |
| Theorem 1 | `ignatowsky_nonneg` in `Sign.lean` |
| The invariant quadratic form | `boost_quadratic` in `Basic.lean` |
| The hypotheses are consistent | `galilei_family` in `Basic.lean` |

## [`ZeilbergerUnfairBet`](../preprints/constant-words-give-the-most-unfair-bets/lean/ZeilbergerUnfairBet/)

Proof for [Proof that constant words give the most unfair bets in Litt's game](../preprints/constant-words-give-the-most-unfair-bets/README.md).

`Basic.lean` has the inequalities between integers and does not use Mathlib. The folder `Fixed` has the theorems on the bets
for each length, the folder `Threshold` has the theorem on the number of letters, and the folder `Exact` has its exact value
and the best bets before it. The three use Mathlib.

The build prints the axioms of the final theorems, which are the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

Words are functions `Fin l → Fin q`. `corr q l U V` is `C(U,V)` of the paper, `cMax q l` is `M`, `denomInt q l A B` is
`D(A,B)`, `dFull q l` is `D_0`, and `blockCorr q l` is `K`.

| Theorem | Statement |
|---|---|
| `zeilberger_most_unfair_bet` | `D(A,B) > 0` and `q^l (C(B,B) - C(A,A))^2 ≤ M^2 D(A,B)` if `C(B,B) > C(A,A)` |
| `zeilberger_most_unfair_bet_eq_iff` | Equality holds exactly for `B = c…c` and `A = c…cd` or `dc…c` |
| `zeilberger_full_alphabet_bound` | `D_0 (C(B,B) - C(A,A))^2 ≤ M^2 D(A,B)` if every letter is used and `l ≥ q` |
| `full_alphabet_extremal_attains` | A pair that attains the previous bound |
| `zeilberger_full_alphabet_eq_iff` | All the pairs that attain it |
| `zeilberger_full_alphabet_q_minus_one` | The bound and the equality for `l = q - 1` |
| `very_large_alphabet_fair` | `C(A,A) = C(B,B) = 0` if every letter is used and `q ≥ 2l` |
| `large_alphabet_bound` | `(q^l + K) (C(B,B) - C(A,A))^2 ≤ K^2 D(A,B)` if every letter is used and `l + 2 ≤ q < 2l` |
| `large_alphabet_eq_iff` | Equality holds exactly when `B` repeats a block of `q - l` different letters and `A` has the other `l` letters, once each |

### The bets

`Fixed/All.lean` and `Fixed/Full.lean` go from these numbers to the probabilities of winning, for every length `l ≥ 2` and
every alphabet of `q ≥ 2` letters. The definitions are in the table of the next section.

| Theorem | Statement |
|---|---|
| `asymptotic` | The formula of Janson, Nica and Segert for two different words of the same length: `√n · bias n A B` tends to `(C(B,B) - C(A,A)) / (2 √(π D(A,B)))` |
| `ekhad_zeilberger` | The conjecture: from some `n` on, the most unfair pairs are `c…c` against `dc…c` or `c…cd`, in any order, and no other |
| `full_alphabet` | The same with the pairs that use every letter, if `q ≤ l` |
| `full_alphabet_succ` | The same if `q = l + 1` |
| `full_alphabet_large` | The same if `l + 2 ≤ q < 2l` |
| `full_alphabet_fair` | If `q ≥ 2l`, all those bets are fair for every `n` |

### The number of letters

`Threshold/Main.lean` ends with `litt_threshold`, for every `q ≥ 2`. The equation `J q x = J q ((1 + 1 / q) x)` has exactly
one positive solution, the first time `n0 q l` from which the conjectured bets are always the most unfair ones exists for
every large `l`, and `n0 q l / q ^ l` tends to that solution.

| Definition | Meaning |
|---|---|
| `occ A w` | The number of occurrences of `A` in the word `w` |
| `bias n A B` | The probability that `A` occurs more times than `B` minus the probability that `B` does, by counting the words of length `n` |
| `MostUnfair n A B` | No other pair of different words has a larger `|bias|` |
| `LittPair A B` | `B = c…c` and `A` is `dc…c` or `c…cd` |
| `settled q l n` | From `n` on, the most unfair pairs are these ones, in any order, and no other |
| `n0 q l` | The least such `n` |
| `J q` | The integral of the paper |

### The exact threshold

`Exact/Main.lean` ends with these theorems, for every `q ≥ 2`. Except the first one, they hold for every large `l`.

| Theorem | Statement |
|---|---|
| `crossings` | For each `j` the equation `J q (En q j * x) = J q (En q (j + 1) * x)` has exactly one positive solution, and these solutions decrease to a positive limit |
| `exact_threshold` | `n0 q l` is `place q 0 x l` rounded up, with an error before the rounding that tends to zero |
| `exact_threshold_all` | The same for the bets that use the whole alphabet, with `place q (q - 2) x l` |
| `between_crossings` | Between two consecutive places the most unfair bets are the ones of one class, and no other |
| `before_crossings` | For `n` between two positive multiples of `q ^ l` below all the crossings, the most unfair bets are the ones with the fewest overlaps, and no other |

| Definition | Meaning |
|---|---|
| `En q j` | `1 + 1/q + … + 1/q^j` |
| `IsCrossing q j x` | `x` is the solution number `j` |
| `place q j x l` | `x q^l + coefA q j x * l + coefB q j x` |
| `coefA`, `coefB` | The constants `a_j` and `b_j` of the paper, with their integrals |
| `Class j A B` | `B = c…c` and `A`, read in one of the two directions, is `c…c` followed by `j + 1` letters, the first and the last of them different from `c` |
| `FreePair A B` | `B = c…c` and `A` has no overlap with itself and as few as possible with `B` |
| `settledAll q l n`, `nAll q l` | As `settled` and `n0`, for the bets that use the whole alphabet |

The decimals of the solutions and of the constants are not part of the proof.

## [`ConvexPentagons`](../preprints/points-in-general-position-determine-at-least-182-convex-pentagons/lean/ConvexPentagons/)

Proof for [Seventeen points in general position determine at least 182 convex pentagons](../preprints/points-in-general-position-determine-at-least-182-convex-pentagons/README.md).

The paper proves its theorem with a computer search. Here the search is a program written in Lean, and Lean proves what
follows if the program finds nothing. The theorems have one hypothesis: every part of the search, `part 181 17 k m i`
for `i < m`, returns `true`. They use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| If every part returns `true` | In Lean |
|---|---|
| 17 points in general position have at least 182 convex pentagons | `seventeen` |
| 18 points in general position have at least 252 convex pentagons | `eighteen` |
| The minimum with 17 points is 182 | `value_seventeen` |
| The minimum with 18 points is 252 | `value_eighteen` |
| 19 points in general position have at least 342 convex pentagons | `nineteen` |

- `Program.lean`: the search. It has no proofs, and it is the program that runs.
- `Geometry.lean`: points in the plane, their orientations, and convex pentagons in terms of them.
- `Final.lean`: the search misses no set of points.
- `Values.lean`: the sets that attain 182 and 252, and the bounds for 18 and 19 points.
- `Main.lean`: runs the parts of the search.

The search is too long for the kernel of Lean, so its result is not part of this proof. It is being run as a compiled
program in 40876 parts. On December 26, 2026, 9285 parts had returned `true` and none had returned `false`. The parts
that are missing are not proved in any way by this library. Once all of them are finished, the result will rest on
these theorems and also on the compiler of Lean and the computers that ran the program.

To run parts `0` to `9` with 4 threads:

```sh
lake exe pentagons 181 17 8 40876 0 10 4
```

The program first builds the configurations with 11 points, which takes some minutes, and then prints one line for each
part. A small case that ends at once is `lake exe pentagons 0 9 3 4 0 4 2`: no set of 9 points has 0 convex
pentagons, and the four parts return `true`. With `1` in place of `0` they return `false`, because there are 9 points with
only one.

## [`IsingLeafMonotonicity`](../preprints/stronger-pendant-edge-slows-the-glauber-dynamics/lean/IsingLeafMonotonicity/)

Proof for [A stronger pendant edge slows the Glauber dynamics of the Ising model](../preprints/stronger-pendant-edge-slows-the-glauber-dynamics/README.md).

The two theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Theorem of the paper | In Lean |
|---|---|
| Theorem 1, a pendant edge of any finite graph | `spectralGap_antitone_leaf` |
| Corollary 2, every edge of a star | `spectralGap_star_antitone` |

- `Algebra.lean`: the identity of Lemma 5 and the sign of the derivative.
- `Basic.lean`: the Gibbs distribution, the Dirichlet form, and the change of the test function with the coupling.
- `Gap.lean`: the spectral gap as a minimum, an increasing function that attains it, and the two theorems.

The proof does not cover the numerical example of the introduction. The gap in Lean is the minimum of formula (1) of the
paper, and its equality with the least positive eigenvalue of the generator is not part of the library.

## [`FixFree9`](../preprints/fix-free-codes-of-length-at-most-9/lean/FixFree9/)

Proof for [The 3/4 conjecture holds for fix-free codes of length at most 9](../preprints/fix-free-codes-of-length-at-most-9/README.md).

The build prints the axioms of the final theorems, which are at most the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No published theorem is taken as a hypothesis.

`FixFree.IsFixFree C` says that the words of `C` are different and that none is a prefix or a suffix of another.

| Theorem | Statement |
|---|---|
| `threeQuarters_nine` | Every list of lengths from 1 to 9 with sum of `2^(-l)` at most 3/4 is the list of the lengths of a fix-free code |

- `Basic.lean`: the definition, and the reduction to the 5893790 cases with sum exactly 3/4.
- `Check.lean`, `Sound.lean`: the check of a group of cases and the proof that it is enough.
- `Words.lean`, `Main.lean`: the words as lists of letters, and the proof that the 692 groups cover every case.
- `Starts.lean`, `Part00.lean` to `Part47.lean`, `Exceptions.lean`: the words of the codes. A separate program wrote them, and the
  kernel of Lean checks them with `decide +kernel`, so the proof does not depend on that program.

## `PartitionLists`

The programs that count partitions, and their proofs, for `ConnectedGraphicalPartitions`, `DegreesWithLoops`,
`LoopGraphs` and `ForcedSplits`.

| Theorem | Statement |
|---|---|
| `mem_gen`, `nodup_gen` | `gen m t` lists each partition of `m` with parts at most `t` once, largest part first |
| `cnt_eq` | The program `cnt` counts the members of `gen` that a test accepts, without keeping them |
| `card_filter` | The number of partitions of `N` with a property is `count Q N` for a test `Q` of that property on lists |
| `ineqs_iff` | The test `ineqs c` checks the inequalities of Erdős and Gallai (`c = 0`) or of Cairns and Mendan (`c = 2`) |

`Program.lean` has the programs and no proofs, and imports nothing; `Main.lean` runs them:
`lake exe partition_values check NAME K` runs `check K` of the table `NAME` (`connected`, `loops`, `connected-loops`,
`forced`), and `lake exe partition_values count NAME N` prints the counts up to `N`.
