# Math

Maths by Franco Ceballos Rastello, with Lean, Comparator and Mathlib to check the results.

## Navigating the collection

The catalogue has 34 manuscripts in eleven subjects, all published at Zenodo with their own DOI.

- Start with the [overview](overview.pdf) for a description of each result.
- Use the [manuscript map](CONTENTS.md) to find individual papers and their supporting materials.
- The [`preprints/`](preprints/) directory has one folder for each manuscript, with everything about it:

  ```
  preprints/<manuscript>/
      <manuscript>.pdf, README.md, source/, verification/
      lean/<Library>/     the proof in Lean
      lean/Challenge/     the statement of its theorems, without the proof
      lean/comparator/    the settings with which Comparator checks that the proof proves that statement
  ```

  The file [`lakefile.toml`](lakefile.toml) at the root joins all the proofs in one Lean project, so that Mathlib is downloaded once: `lake build` checks them all, and `lake build <Library>` only one.
- Updates to the repository are described in the [history](history.md).
- The [Lean library](lean/README.md) and the [formalization catalogue](lean/formalization.yaml) describe the formal proofs and the papers that they belong to. See the [Comparator instructions](lean/comparator/README.md) to repeat the check.

### Selected results

If you only have a few minutes, these are the nine that I would read first:

| Manuscript | Subject |
|:---:|---|
| [013](preprints/failure-of-the-ban-linial-conjecture-on-q-internal-partitions/README.md) | [The Ban–Linial conjecture on internal partitions is false](preprints/failure-of-the-ban-linial-conjecture-on-q-internal-partitions/failure-of-the-ban-linial-conjecture-on-q-internal-partitions.pdf) |
| [022](preprints/almost-no-graphical-partition-is-forcibly-connected/README.md) | [Proof of Wang's conjecture on forcibly connected partitions](preprints/almost-no-graphical-partition-is-forcibly-connected/almost-no-graphical-partition-is-forcibly-connected.pdf) |
| [026](preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/README.md) | [A gravitational lens with ten bright images, against the conjecture of eight](preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images.pdf) |
| [032](preprints/constant-words-give-the-most-unfair-bets/README.md) | [Proof of the conjecture on the most unfair bet in Litt's game](preprints/constant-words-give-the-most-unfair-bets/constant-words-give-the-most-unfair-bets.pdf) |
| [012](preprints/multiplication-theorem-for-squares-of-hamilton-cycles/README.md) | [Squares of Hamilton cycles: infinitely many new cases](preprints/multiplication-theorem-for-squares-of-hamilton-cycles/multiplication-theorem-for-squares-of-hamilton-cycles.pdf) |
| [030](preprints/entanglement-assisted-qubit-codes/README.md) | [42 quantum codes better than the known ones](preprints/entanglement-assisted-qubit-codes/entanglement-assisted-qubit-codes.pdf) |
| [034](preprints/fix-free-codes-of-length-at-most-9/README.md) | [The 3/4 conjecture for fix-free codes of length at most 9](preprints/fix-free-codes-of-length-at-most-9/fix-free-codes-of-length-at-most-9.pdf) |
| [015](preprints/points-in-general-position-determine-at-least-182-convex-pentagons/README.md) | [The least number of convex pentagons for 17 and 18 points](preprints/points-in-general-position-determine-at-least-182-convex-pentagons/points-in-general-position-determine-at-least-182-convex-pentagons.pdf) |
| [033](preprints/stronger-pendant-edge-slows-the-glauber-dynamics/README.md) | [Pendant edges in the Glauber dynamics of the Ising model](preprints/stronger-pendant-edge-slows-the-glauber-dynamics/stronger-pendant-edge-slows-the-glauber-dynamics.pdf) |

## How the results are checked

Most of these results began with a question that somebody left open and a program to look at small cases. I use AI tools along the way, for the code, the searches, the proofs and the writing, and that is one more reason to have everything checked by something that does not take my word for it. Each manuscript directory states how to reproduce its numbers.

The [Lean page](lean/README.md) states which theorems are checked and which published results they assume.

I say that a whole theorem is proved only when Lean proves the main theorem of the paper from the standard definitions. Comparator then has to accept that proof and reject an altered copy of the statement.

## Versions and citations

I keep the public history of this collection.

Corrections are recorded as new versions, and the earlier versions remain accessible.

To cite a manuscript, use the BibTeX block in its directory.
