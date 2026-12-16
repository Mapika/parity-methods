# Parity Methods

**[Overview](overview.pdf)** · [Manuscripts](CONTENTS.md) · [Figures](docs/figures.pdf) · [Reproduction](docs/reproduction.md) · [BibTeX](citations.bib)

How much can a single variable affect a counting problem? When can we sample a distribution efficiently even though a circuit needs exponentially many gates to approximate it? The papers below approach both questions using parity functions.

## New working drafts · 16 December 2026

**[Counting and perfect sampling by randomized deletion](preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf)**

How can a random cutoff with infinite mean give an efficient counting algorithm? The deletion procedure often finishes well before the cutoff. One draw estimates a logarithm with at most $(m+2)^2$ branch decisions in expectation for $m$ remaining columns. Independent draws give a relative approximation to a complex count. The method also gives perfect samples of spins with real activities and of kernel words with nonnegative activities.

The test is local. Require $|z_j|<1$. In each nonempty check, leave out its smallest activity by modulus. The sum of $\arctan|z_j|$ over the others must be at most $\pi/4$. The randomized algorithm allows equality and has no fixed bound on row or column weights.

[Section 9](preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf#page=15) gives the exact worst log remainder for one column given a bound on its absolute series mass and its first possible degree. A repetition code attains the bound. The [two-bit example](docs/counting.md#when-the-last-length-loses) shows why the maximizing length matters.

**[Fractional covers and packings for Boolean partition functions](preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/main.pdf)**

Local bounds sharpen the deterministic log estimate. The same eight coefficients for 163,850 variables give an error bound of $3.07\times10^{-9}$. The randomized deletion paper gives a further deterministic refinement to $2.64\times10^{-9}$ after choosing the scale. The [comparison table](benchmarks/deletion/README.md#reusing-the-archived-coefficients) keeps the input and order fixed.

### Try it with Python 3.12

```sh
python3 src/deletion/certify.py examples/parity.json
python3 src/deletion/count.py examples/complex.json --plan
python3 src/deletion/randomized.py words examples/saturated.json --count 3
```

These examples need only the standard library. See the [counting guide](docs/counting.md), [sampling guide](docs/randomized.md) and [Lean proof map](lean/README.md).

## Two main papers from version 1.0

**[Counting by deletion with unrestricted column degrees](preprints/Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/main.pdf)**

For a binary check matrix with at most $r\ge 2$ nonzero entries per row, the sharp uniform zero-free radius is

$$R_r=\tan\!\left(\frac{\pi}{4(r-1)}\right).$$

A variable can occur in every row. At fixed width and fixed slack inside the disk, the logarithmic coefficients give a deterministic polynomial-time approximation scheme.

[![A binary check matrix, convergence of its first zeros, column-dependent comparison radii, and sensitivity of the log error bound to activity scaling.](docs/counting.png)](docs/figures.pdf)

In the original paper’s largest [asymmetric test](benchmarks/deletion/README.md), one column occurs in 19,889 checks. Eight coefficients certify the logarithm to within $2.59\times 10^{-8}$ for 163,850 variables. The fourth panel shows how quickly that guarantee weakens as the activities grow.

**[Fast parity sampling and the limits of structured distributional approximation](preprints/Fast-parity-sampling-and-the-limits-of-structured-distributional-approximation-December-14-2026/main.pdf)**

A backward rank calculation gives a worst-case mixing bound and a perfect sampler. On a bounded-degree family, exact sampling takes a linear expected number of local substitutions. Approximating the same laws to any fixed total variation error below one requires exponentially many gates in positive mixtures of signed or squared structured circuits. Each component may choose its own variable tree.

## Further reading

| Manuscript | Purpose |
|---|---|
| [A sharp degree-independent radius for Boolean partition functions](preprints/A-sharp-degree-independent-radius-for-Boolean-partition-functions-December-14-2026/main.pdf) | Three-page exposition of the deletion proof and the sharp constant $\pi/4$. |
| [Time-ordered Pauli queries and anticommuting interactions](preprints/Time-ordered-Pauli-queries-and-anticommuting-interactions-December-14-2026/main.pdf) | Noncommuting insertions, a zero-free region and bounded unbiased moment estimates. |
| [Slow local dynamics in recoverable coordinates](preprints/Slow-local-dynamics-in-recoverable-coordinates-December-14-2026/main.pdf) | A family where recovering a parity basis makes efficient sampling possible. |
| [Verification and priority for the theory papers](preprints/Verification-and-priority-for-the-theory-papers-December-14-2026/main.pdf) | Prior work, boundary cases, checks on the proofs and limitations of the experiments. |

## Reproduce the results

With Python 3.12, GNU Make, a C++17 compiler and GMP development headers installed, run

```sh
python -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
make test
make theory-replay
```

With elan installed, run `make lean-cache` and then `make lean-replay` for the formal proofs. The [reproduction guide](docs/reproduction.md) explains the checks, numerical tolerances and how to rebuild each PDF.

## Research notes

Mark Marosi’s [version 1.0](https://github.com/Mapika/parity-methods/tree/867ece0c8a81a1950482ee498e32567153e4ccfb) dates from 14 December 2026. The two later drafts use the project byline Parity Methods. AI tools assisted with mathematical development, proof checks, literature searches, code and writing. These manuscripts have not been independently peer reviewed.

[Lean](lean/README.md) checks the sharp radii, packing and remainder estimates, and the first two moments of the ideal counting procedure, among other results. The bit costs, full sampling procedures and implementations have separate arguments and tests. The [technical supplement](preprints/Verification-and-priority-for-the-theory-papers-December-14-2026/main.pdf) covers the original edition. Formal proofs do not establish priority.

Cite the relevant paper using [citations.bib](citations.bib). The short note and counting paper present overlapping results. See [reuse terms](LICENSE.md) for the collection.
