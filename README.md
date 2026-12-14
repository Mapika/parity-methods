# Parity Methods

**[Overview](overview.pdf)** · [Manuscripts](CONTENTS.md) · [Figures](docs/figures.pdf) · [Reproduction](docs/reproduction.md) · [BibTeX](citations.bib)

How much can a single variable affect a counting problem? When can we sample a distribution efficiently even though a circuit needs exponentially many gates to approximate it? The papers below approach both questions using parity functions.

## Two main papers

**[Counting by deletion with unrestricted column degrees](preprints/Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/main.pdf)**

For a binary check matrix with at most $r\ge 2$ nonzero entries per row, the sharp uniform zero-free radius is

$$R_r=\tan\!\left(\frac{\pi}{4(r-1)}\right).$$

A variable can occur in every row. At fixed width and fixed slack inside the disk, the logarithmic coefficients give a deterministic polynomial-time approximation scheme.

[![A binary check matrix, convergence of its first zeros, column-dependent comparison radii, and sensitivity of the log error bound to activity scaling.](docs/counting.png)](docs/figures.pdf)

On the largest [asymmetric test](benchmarks/deletion/README.md), one column occurs in 19,889 checks. Eight coefficients certify the logarithm to within $2.59\times 10^{-8}$ for 163,850 variables. The fourth panel shows how quickly that guarantee weakens as the activities grow.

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

The [reproduction guide](docs/reproduction.md) explains the exact checks, numerical tolerances and how to rebuild each PDF.

## Research notes

Version 1.0 · Mark Marosi · 14 December 2026

These are research preprints. AI tools assisted with mathematical development, proof checks, literature searches, code and writing. The proofs have not been formally verified or peer reviewed. The [technical supplement](preprints/Verification-and-priority-for-the-theory-papers-December-14-2026/main.pdf) explains which claims depend on prior results and where priority remains open.

Cite the relevant paper using [citations.bib](citations.bib). The short note and counting paper present overlapping results. See [reuse terms](LICENSE.md) for the collection.
