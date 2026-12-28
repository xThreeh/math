# Mathematics manuscript collection

**35 manuscripts in 12 subjects.**

## Number theory

### 001. [Sun's conjecture on perfect powers among the first hundred thousand derangement numbers](preprints/perfect-powers-among-the-first-hundred-thousand-derangement-numbers/perfect-powers-among-the-first-hundred-thousand-derangement-numbers.pdf)

The fourth derangement number, $9$, is the only perfect power in the range, by two methods.

*Verification of a conjecture in a finite range.* Whole theorem in Lean 4. [Details and verification](preprints/perfect-powers-among-the-first-hundred-thousand-derangement-numbers/README.md)

### 002. [Composite solutions of three congruences of Detlefs for Franel numbers and binomial coefficients up to ten million](preprints/three-congruences-of-detlefs/three-congruences-of-detlefs.pdf)

The converses conjectured by Detlefs have no counterexample below $10^7$.

*Verification of three conjectures in a finite range.* Whole theorem in Lean 4, with a verified program. [Details and verification](preprints/three-congruences-of-detlefs/README.md)

### 003. [Recurrences for the integer part of the reciprocal tails of ζ(4) and ζ(5)](preprints/integer-part-of-the-reciprocal-tails/integer-part-of-the-reciprocal-tails.pdf)

The published recurrence fails for every $n\ge 8$. The right one differs in one coefficient and follows from a closed form of Sahu. For $\zeta(5)$, the recurrence stated without proof in the OEIS and a conjecture of Ferreira hold.

*Correction of a published recurrence.* Whole theorem in Lean 4. [Details and verification](preprints/integer-part-of-the-reciprocal-tails/README.md)

### 004. [Proof that two disjoint blocks of four consecutive integers have different least common multiples](preprints/blocks-of-four-consecutive-integers/blocks-of-four-consecutive-integers.pdf)

The only equality is $\mathrm{lcm}(2,3,4,5)=\mathrm{lcm}(3,4,5,6)$, whose blocks overlap. The equation behind it was solved by Ponnudurai in 1975, and this proof is short and elementary.

*Case of a problem of Erdős.* Whole theorem in Lean 4. [Details and verification](preprints/blocks-of-four-consecutive-integers/README.md)

## Enumeration on lattices and matrices

### 005. [Kings with up to 4 attacking pairs on boards up to 16×16](preprints/kings-with-up-to-4-attacking-pairs/kings-with-up-to-4-attacking-pairs.pdf)

The values for $10\le n\le 16$ of three sequences, by two transfer-matrix programs.

*New terms of three sequences.* Part in Lean 4. [Details and verification](preprints/kings-with-up-to-4-attacking-pairs/README.md)

### 006. [Recurrence for right triangles in lattice grids of fixed width](preprints/right-triangles-in-lattice-grids/right-triangles-in-lattice-grids.pdf)

The recurrences hold from $n=12$ and $n=19$, and not from the published indices.

*Correction of two published ranges.* Part in Lean 4. [Details and verification](preprints/right-triangles-in-lattice-grids/README.md)

### 007. [The number of 7×7 binary matrices whose square has no zero entry](preprints/binary-matrices-whose-square-has-no-zero-entry/binary-matrices-whose-square-has-no-zero-entry.pdf)

The number is $32\thinspace 246\thinspace 907\thinspace 334\thinspace 993$, by two methods. It was known up to $6\times 6$.

*New term of a sequence.* Part in Lean 4. [Details and verification](preprints/binary-matrices-whose-square-has-no-zero-entry/README.md)

## Graphs and hypergraphs

### 008. [Hamiltonian and non-Hamiltonian labeled graphs with loops on up to 11 vertices](preprints/graphs-with-loops-on-up-to-11-vertices/graphs-with-loops-on-up-to-11-vertices.pdf)

Both numbers follow from the number of Hamiltonian simple graphs.

*New terms of two sequences.* Part in Lean 4. [Details and verification](preprints/graphs-with-loops-on-up-to-11-vertices/README.md)

### 009. [Partial triple systems without isolated points on up to 13 points](preprints/triple-systems-without-isolated-points-on-up-to-13-points/triple-systems-without-isolated-points-on-up-to-13-points.pdf)

The values for $10\le n\le 13$, by two programs that remove the points in different orders.

*New terms of a sequence.* Part in Lean 4. [Details and verification](preprints/triple-systems-without-isolated-points-on-up-to-13-points/README.md)

### 010. [Labeled digraphs without a Hamiltonian path on up to 7 vertices](preprints/digraphs-without-a-hamiltonian-path-on-up-to-7-vertices/digraphs-without-a-hamiltonian-path-on-up-to-7-vertices.pdf)

The values for $5\le n\le 7$, by complementation and by adding one vertex at a time.

*New terms of a sequence.* Part in Lean 4. [Details and verification](preprints/digraphs-without-a-hamiltonian-path-on-up-to-7-vertices/README.md)

### 011. [Labeled graphs with exactly one triangle on up to 14 vertices](preprints/graphs-with-exactly-one-triangle-on-up-to-14-vertices/graphs-with-exactly-one-triangle-on-up-to-14-vertices.pdf)

The values for $11\le n\le 14$, from the graphs without isolated vertices.

*New terms of a sequence.* Part in Lean 4. [Details and verification](preprints/graphs-with-exactly-one-triangle-on-up-to-14-vertices/README.md)

### 012. [A multiplication theorem for squares of Hamilton cycles](preprints/multiplication-theorem-for-squares-of-hamilton-cycles/multiplication-theorem-for-squares-of-hamilton-cycles.pdf)

A partition for $K_n$ with $n\ge 9$ gives one for $K_{13n}$, and for $K_{17n}$ and $K_{29n}$ if $17$ and $29$ do not divide $n$. There are also seven infinite families and sixteen single orders.

*Infinitely many cases of a conjecture.* Whole theorem in Lean 4. [Details and verification](preprints/multiplication-theorem-for-squares-of-hamilton-cycles/README.md)

### 013. [Failure of the Ban–Linial conjecture on q-internal partitions of regular graphs in all even degrees and in degrees 4 to 34](preprints/failure-of-the-ban-linial-conjecture-on-q-internal-partitions/failure-of-the-ban-linial-conjecture-on-q-internal-partitions.pdf)

Ban and Linial conjectured in 2016 that every large $d$-regular graph has a $q$-internal partition when $qd$ is an integer. It is false for every even $d$ with $q\ne 1/2$, and for $4\le d\le 34$ unless $qd$ is one of the integers nearest to $d/2$. The case $d=7$, $q=2/7$ was an open question.

*Counterexample to a conjecture.* Whole theorem in Lean 4. [Details and verification](preprints/failure-of-the-ban-linial-conjecture-on-q-internal-partitions/README.md)

### 014. [Proof that the pebbling number of the Kneser graph K(9,4) is at most 131](preprints/pebbling-number-of-the-kneser-graph/pebbling-number-of-the-kneser-graph.pdf)

Hurlbert conjectured that the number is $126$, the number of vertices. The bound known before was $132$.

*Improved bound.* Whole theorem in Lean 4. [Details and verification](preprints/pebbling-number-of-the-kneser-graph/README.md)

## Discrete geometry

### 015. [Seventeen points in general position determine at least 182 convex pentagons](preprints/points-in-general-position-determine-at-least-182-convex-pentagons/points-in-general-position-determine-at-least-182-convex-pentagons.pdf)

The minimum is $182$ for $17$ points and $252$ for $18$ points, as Subercaseaux, Mackey, Heule and Martins conjectured in 2024. They proved it for $n\le 16$.

*Proof by computer search of two cases of a conjecture.* Computation, with the reduction to the search in Lean 4. [Details and verification](preprints/points-in-general-position-determine-at-least-182-convex-pentagons/README.md)

### 016. [Proof that among eighteen lines at angles of at least 60 degrees in five dimensions one projects on a given plane above one third](preprints/eighteen-lines-at-angles-of-at-least-60-degrees/eighteen-lines-at-angles-of-at-least-60-degrees.pdf)

The squared length of the projection is greater than $2500/7499$, and an example shows that the constant cannot exceed $85/178$.

*Theorem.* Whole theorem in Lean 4. [Details and verification](preprints/eighteen-lines-at-angles-of-at-least-60-degrees/README.md)

## Degree sequences

### 017. [Partitions of 2*n* that are not degree sequences of graphs with loops, *n* ≤ 36](preprints/degree-sequences-of-graphs-with-loops-n-up-to-36/degree-sequences-of-graphs-with-loops-n-up-to-36.pdf)

The values for $26\le n\le 36$, by two methods.

*New terms of a sequence.* Whole theorem in Lean 4, with a verified program. [Details and verification](preprints/degree-sequences-of-graphs-with-loops-n-up-to-36/README.md)

### 018. [Connected graphical partitions of 2*n* for *n* ≤ 36](preprints/connected-graphical-partitions-of-2n-for-n-up-to-36/connected-graphical-partitions-of-2n-for-n-up-to-36.pdf)

The values for $9\le n\le 36$, published in the OEIS.

*New terms of a sequence.* Whole theorem in Lean 4, with a verified program. [Details and verification](preprints/connected-graphical-partitions-of-2n-for-n-up-to-36/README.md)

### 019. [A formula for connected graphical partitions and 68 corrected values of the number of graphical partitions](preprints/connected-graphical-partitions-and-68-corrected-values/connected-graphical-partitions-and-68-corrected-values.pdf)

All but $p(0)+p(1)+\dots+p(n-2)$ of the graphical partitions of $2n$ are connected graphical. The formula gives the values for $n\le 860$, and $68$ published values of a related table are corrected.

*Formula, new terms and correction of a table.* Whole theorem in Lean 4, with a verified program. [Details and verification](preprints/connected-graphical-partitions-and-68-corrected-values/README.md)

### 020. [Partitions of 2*n* that are degree sequences of connected graphs with loops, for *n* ≤ 36](preprints/connected-graphs-with-loops-for-n-up-to-36/connected-graphs-with-loops-for-n-up-to-36.pdf)

A partition of $2n$ with $k$ parts that is the degree sequence of a graph with loops is that of a connected one if and only if $k\le n+1$ and it is not $2+2$. The formula gives the values for $n\le 36$. The theorem is also verified in Lean 4.

*Theorem, formula and new sequence.* Whole theorem in Lean 4, with a verified program. [Details and verification](preprints/connected-graphs-with-loops-for-n-up-to-36/README.md)

### 021. [Forcibly connected partitions of 2*n* for *n* ≤ 40](preprints/forcibly-connected-partitions-of-2n-for-n-up-to-40/forcibly-connected-partitions-of-2n-for-n-up-to-40.pdf)

The values for $n\le 40$, by two methods. The proportion among graphical partitions decreases from $n=5$ to $n=40$.

*New sequence.* Whole theorem in Lean 4, with a verified program. [Details and verification](preprints/forcibly-connected-partitions-of-2n-for-n-up-to-40/README.md)

### 022. [Almost no graphical partition is forcibly connected](preprints/almost-no-graphical-partition-is-forcibly-connected/almost-no-graphical-partition-is-forcibly-connected.pdf)

The proportion of forcibly connected partitions among the graphical partitions of $2n$ is $O(\log n/\sqrt n)$, so it tends to $0$, as Wang conjectured in 2018. The theorem is also verified in Lean 4, with no published result as a hypothesis.

*Proof of a conjecture.* Whole theorem in Lean 4. [Details and verification](preprints/almost-no-graphical-partition-is-forcibly-connected/README.md)

### 023. [An exact formula for the number of forcibly connected graphical partitions](preprints/exact-formula-for-the-number-of-forcibly-connected-graphical-partitions/exact-formula-for-the-number-of-forcibly-connected-graphical-partitions.pdf)

$F(n)=A(n)-A(n-1)-N(n)$ for $n\ge 2$, where $A(n)$ counts the graphical partitions of $2n$ and $N(n)$ a small part of them.

*Formula and new terms.* Whole theorem in Lean 4. [Details and verification](preprints/exact-formula-for-the-number-of-forcibly-connected-graphical-partitions/README.md)

### 024. [The proportion of forcibly connected graphical partitions is of order 1/√*n*](preprints/proportion-of-forcibly-connected-graphical-partitions-is-of-order/proportion-of-forcibly-connected-graphical-partitions-is-of-order.pdf)

The proportion of forcibly connected partitions among the graphical partitions of $2n$ is of exact order $1/\sqrt n$.

*Theorem.* Whole theorem in Lean 4. [Details and verification](preprints/proportion-of-forcibly-connected-graphical-partitions-is-of-order/README.md)

### 025. [The proportion of forcibly biconnected graphical partitions is not monotone](preprints/proportion-of-forcibly-biconnected-graphical-partitions-is-not-monotone/proportion-of-forcibly-biconnected-graphical-partitions-is-not-monotone.pdf)

Wang conjectured in 2019 that the proportion of forcibly biconnected partitions among the forcibly connected ones decreases for $n\ge 5$. It does not.

*Counterexample to a conjecture.* Whole theorem in Lean 4. [Details and verification](preprints/proportion-of-forcibly-biconnected-graphical-partitions-is-not-monotone/README.md)

## Gravitational lensing

### 026. [An isothermal elliptical galaxy with shear can have ten bright images](preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images.pdf)

Khavinson and Lundberg conjectured in 2010 that there are at most eight. The example has ten, so the conjecture is false.

*Counterexample to a conjecture.* Whole theorem in Lean 4. [Details and verification](preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/README.md)

### 027. [An isothermal elliptical galaxy with shear has at most 56 bright images](preprints/galaxy-with-shear-has-at-most-56-bright-images/galaxy-with-shear-has-at-most-56-bright-images.pdf)

The bound holds for every position of the source and every shear of modulus less than $1$. An example with ten is known.

*Upper bound.* Whole theorem in Lean 4. [Details and verification](preprints/galaxy-with-shear-has-at-most-56-bright-images/README.md)

## Integer sequences

### 028. [Reversing 40 piles in Winkler's sorting problem takes 1054 moves](preprints/reversing-40-piles/reversing-40-piles.pdf)

The value is equal to the lower bound. It was the smallest open case after the results of Vaid.

*New term of a sequence.* Whole theorem in Lean 4. [Details and verification](preprints/reversing-40-piles/README.md)

### 029. [How many numbers can be left out of Kimberling's Hard Count](preprints/how-many-numbers-can-be-left-out/how-many-numbers-can-be-left-out.pdf)

After $t$ steps at most $t$ positive integers below the largest count are unwritten.

*Partial answer to an open question.* Whole theorem in Lean 4. [Details and verification](preprints/how-many-numbers-can-be-left-out/README.md)

## Quantum codes

### 030. [42 entanglement-assisted qubit codes that raise the known minimum distance](preprints/entanglement-assisted-qubit-codes/entanglement-assisted-qubit-codes.pdf)

There are $42$ codes, of lengths from $9$ to $30$ qubits, with a larger minimum distance than the known ones.

*New codes.* Whole theorem in Lean 4. [Details and verification](preprints/entanglement-assisted-qubit-codes/README.md)

## Cellular automata

### 031. [An eventual period of the center column of Rule 30 needs T + P > 262144](preprints/an-eventual-period-of-the-center-column-of-rule-30/an-eventual-period-of-the-center-column-of-rule-30.pdf)

The first Rule $30$ prize problem asks for a proof that the center column is not eventually periodic. The bound proved before was $T+P\ge 16\thinspace 359$.

*Improved bound.* Whole theorem in Lean 4. [Details and verification](preprints/an-eventual-period-of-the-center-column-of-rule-30/README.md)

## Mathematical physics

### 032. [Ignatowsky's theorem in dimension *n*+1 with a proof in Lean](preprints/dimension-n-1-with-a-proof-in-lean/dimension-n-1-with-a-proof-in-lean.pdf)

The principle of relativity leads to the Lorentz transformations in a space of any dimension, from seven hypotheses.

*Theorem with a proof in Lean.* Whole theorem in Lean 4. [Details and verification](preprints/dimension-n-1-with-a-proof-in-lean/README.md)

## Probability

### 033. [Proof that constant words give the most unfair bets in Litt's game](preprints/constant-words-give-the-most-unfair-bets/constant-words-give-the-most-unfair-bets.pdf)

Ekhad and Zeilberger conjectured which bet is the most unfair in Litt's game. The conjecture is true for every length and every alphabet, and the number of letters that it needs grows like an explicit constant times $q^\ell$.

*Proof of a conjecture.* Whole theorem in Lean 4. [Details and verification](preprints/constant-words-give-the-most-unfair-bets/README.md)

### 034. [A stronger pendant edge slows the Glauber dynamics of the Ising model](preprints/stronger-pendant-edge-slows-the-glauber-dynamics/stronger-pendant-edge-slows-the-glauber-dynamics.pdf)

The spectral gap does not increase with the coupling of a pendant edge whose leaf has no field. This answers a question of Peres for those edges.

*Case of an open question.* Whole theorem in Lean 4. [Details and verification](preprints/stronger-pendant-edge-slows-the-glauber-dynamics/README.md)

## Coding theory

### 035. [The 3/4 conjecture holds for fix-free codes of length at most 9](preprints/fix-free-codes-of-length-at-most-9/fix-free-codes-of-length-at-most-9.pdf)

Ahlswede, Balkenhol and Khachatrian conjectured in 1996 that a fix-free code exists when the sum of $2^{-\ell}$ over its lengths $\ell$ is at most $3/4$. It was known for lengths up to $8$, and is open from $10$ on.

*Case of a conjecture.* Whole theorem in Lean 4. [Details and verification](preprints/fix-free-codes-of-length-at-most-9/README.md)
