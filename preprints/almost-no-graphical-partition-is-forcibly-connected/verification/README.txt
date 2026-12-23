Almost no graphical partition is forcibly connected
Program and Lean proof for the section "Computer checks"

math_wang_check.py   Exhaustive check of the combinatorial steps. Needs Python 3 only.
                     Run: python math_wang_check.py 24     (about 30 seconds)
                     Prints, for each n, the number of graphical partitions of 2n, the critical ones,
                     the triples (lambda, j, t) of Lemma 2, and the collisions when the partition
                     is not required to be critical (negative control).
lean/                Proof of Theorem 1 in Lean 4 with Mathlib. See lean/README.md.
README.txt           This file.

The values of A(n) used for n = 50 to 860 are those of OEIS A000569.
