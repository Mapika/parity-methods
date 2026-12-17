# Parity Methods

**Author** · Mark Marosi

**[Overview](overview.pdf)** · [Manuscripts](CONTENTS.md) · [Figures](docs/figures.pdf) · [Reproduction](docs/reproduction.md) · [BibTeX](citations.bib)

How much can a single variable affect a counting problem? When can we sample a distribution efficiently even though a circuit needs exponentially many gates to approximate it? The papers below study these questions and the limits of local correction over finite alphabets and arbitrary fields.

## Working drafts · 17 December 2026

**[Two-query local decoding and correction over arbitrary alphabets](preprints/Two-query-local-decoding-and-correction-over-arbitrary-alphabets-December-17-2026/main.pdf)**

If two adaptive reads recover a requested symbol after a fixed fraction of errors, with a fixed advantage over guessing, **the number of message symbols is at most logarithmic in the block length**. The bound is uniform in the common alphabet size. For correction of the stored symbols themselves, a constant plurality gap suffices even if recovery can fail on a clean word.

[![Walks 101 and 110 end at the same address. Recording a marked step distinguishes them.](docs/twoquery.png)](preprints/Two-query-local-decoding-and-correction-over-arbitrary-alphabets-December-17-2026/main.pdf#page=10)

The proof treats nonlinear codes. A walk in the graph of correct answers can be described by a few endpoints and the decisions where two short paths could meet. In exact two-server private retrieval with one symbol per reply, each server needs at least $k-2$ bits of fixed query width for $k$ independent uniform records.

[Recover a walk](docs/twoquery.md) · [Proof guide](preprints/Two-query-local-decoding-and-correction-over-arbitrary-alphabets-December-17-2026/README.md) · [Lean](lean/README.md#two-query-local-decoding-and-correction-over-arbitrary-alphabets) · [Finite checks](benchmarks/twoquery/README.md)

**[Extremal ranks of line spreads and quadratic local correction](preprints/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026/main.pdf)**

With 64 binary positions, 16 disjoint repair triples for **one** target already force a limit of 13 bits for a linear code of quadratic functions containing all affine functions. At equality, 18 triples determine the missing three in the same span. A 17-triple example admits no such completion.

[![Rank nine and the exceptional 15-line section](docs/spreads.png)](preprints/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026/main.pdf#page=2)

The same matrix bounds quadratic code dimension from above and the binary incidence rank of a family of affine designs from below. The underlying inequality works for fractional packings of projective lines over every finite field.

[Reconstruct the triples](docs/spreads.md) · [Proof guide](preprints/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026/README.md) · [Lean](lean/README.md#extremal-ranks-of-line-spreads-and-quadratic-local-correction) · [Finite checks](benchmarks/spreads/README.md)

**[Local correction at every query count](preprints/Local-correction-at-every-query-count-December-17-2026/main.pdf)**

With three adaptive binary queries, **two-thirds success against 7.3% adversarial changes forces superpolynomial length**. For four queries over any fixed alphabet, sufficiently accurate smooth local correction gives at most $n^{4/9+o(1)}$ bits in $n$ symbols. Both results allow nonlinear codes.

[![Exponents at three through nine queries and binary success thresholds under adversarial substitutions.](docs/uniform.png)](preprints/Local-correction-at-every-query-count-December-17-2026/main.pdf#page=4)

The proof joins two repairs at a shared address and tracks which other addresses can occur together. The same estimate gives bounds for linear codes over finite fields at any success above guessing.

[Threshold calculator](docs/uniform.md) · [Proof guide](preprints/Local-correction-at-every-query-count-December-17-2026/README.md) · [Lean](lean/README.md#local-correction-at-every-query-count) · [Experiments](benchmarks/uniform/README.md)

**[Odd-query local correction over arbitrary alphabets](preprints/Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/main.pdf)**

With three adaptive queries, **75% success forces superpolynomial length over every fixed finite alphabet**. The result allows nonlinear codes and a fixed positive fraction of adversarial substitutions. With seven or more odd queries the bound also applies at two-thirds success.

[![Odd-query success thresholds and upper bounds on binary linear rate.](docs/odd.png)](preprints/Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/main.pdf#page=3)

For linear codes over finite fields the proof works at any success above guessing. [Lean](lean/FourierInference/TupleTheorem.lean) checks the finite covering and dimension bounds. Another argument covers **every field** when smooth linear repairs use a bounded number of distinct coefficients. Their magnitudes can grow without limit. At three queries in characteristic zero the dimension is at most $O(\log n\,\log\log n)$.

[Finite calculator](docs/odd.md) · [Proof guide](preprints/Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/README.md) · [Reproducible examples](benchmarks/odd/README.md)

**[Superpolynomial lower bounds for nonlinear three-query local correction](preprints/Superpolynomial-lower-bounds-for-nonlinear-three-query-local-correction-December-17-2026/main.pdf)**

Can three reads recover a bit of a corrupted codeword, even when the code is nonlinear? If this works for every target with at least **75% success** under a fixed fraction of adversarial errors, the [length must be at least $k^{\Omega(\log k)}$](preprints/Superpolynomial-lower-bounds-for-nonlinear-three-query-local-correction-December-17-2026/main.pdf#page=1) for $k$ stored bits. The proof allows adaptive queries. At inverse-logarithmic clean error, [smooth nonadaptive decoders](preprints/Superpolynomial-lower-bounds-for-nonlinear-three-query-local-correction-December-17-2026/main.pdf#page=2) store at most $O(\log^2 n)$ bits, a sharp order.

[![A cubic correction preserves the target sign after direct substitution fails.](docs/testing.png)](preprints/Superpolynomial-lower-bounds-for-nonlinear-three-query-local-correction-December-17-2026/main.pdf#page=4)

[Lean](lean/FourierInference/ResidualIteration.lean) checks the cubic error bound at every depth. The [tree checker](docs/testing.md) verifies finite examples in exact fractions. The full size bound has a written proof. Ordinary correction with only $2/3$ success remains open here.

**[Three-query linear local correction over finite fields](preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf)**

If three queries can correct one symbol despite a constant fraction of errors, how many symbols of a clean word suffice for *any* linear function of the message? For a linear code of length $n$ over any fixed finite field, [the answer is at most logarithmic](preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf#page=2). Its dimension is at most of order $\log^2 n$. Both orders are attained. The proof addresses the [finite-field covering question of Alrabiah and Guruswami](https://arxiv.org/pdf/2404.05864#page=4).

[![Information gained by adding a point in two affine examples with the same length.](docs/entropy.png)](preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf#page=12)

[Lean](lean/FourierInference/ColumnTheorem.lean) checks the finite bounds from the adaptive correction hypothesis. The [calculator](docs/entropy.md) finds shortest expressions in the affine and projective examples. For the lines of four-dimensional affine space over the four-element field, [six points](preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf#page=9) disprove a [published radius of four](https://www.mathnet.ru/eng/pdm481). An [independent enumeration](benchmarks/entropy/incidence.py) checks all 2,097,152 cosets.

## Working drafts · 16 December 2026

**[Doubly transitive binary codes of dual distance four](preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf)**

Which binary linear codes treat every pair of coordinates alike and have a shortest parity check of size four? The [classification](preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf#page=6) covers every length and gives a proposed solution to [Hawtin and Praeger’s Problem 5.5.24](https://arxiv.org/pdf/2407.09803#page=31) by duality. It yields a sharp limit of $D^2/4+D/2+1$ information bits, where $D=\log_2 m$ for length $m$. Equality identifies the affine point–line construction over the four-element field. The same list [classifies vectorial bent functions with doubly transitive codes](preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf#page=22).

[![Attainable limiting repair densities and normalized dimensions.](docs/repair.png)](preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf#page=3)

For one missing bit, how many disjoint sets of other bits can each recover it? Five helpers per set always suffice to reach the maximum. Two 64-bit codes have dimension 10 and three shortest checks through each pair. With three helpers the codes admit 9 and 18 disjoint repairs respectively. With five helpers they admit 15 and 19. The [calculator](docs/repair.md) lists the possibilities at a given length. [Lean](lean/FourierInference/RepairExact.lean) checks the exact maximum for the full lift over the eight-element field in every dimension.

**[A sharp complexity transition for binary weight enumerators](preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf)**

Fix the largest check width $r\ge3$ and evaluate a binary code at a common imaginary activity $it$. The sharp radius $R_r=\tan(\pi/(4(r-1)))$ is also a threshold for relative approximation. The new draft gives a reduction above that radius. For every fixed polynomial-time computable $t>R_r$ except $t=1$, the sign is PP-hard and constant-factor magnitude is #P-hard under Turing reductions. The hard examples are even codes with nonzero values, planar incidence and at most three checks per bit. At one, a quadratic sum gives the exact answer.

[![Algorithmic regimes by width and the first tree zero approaching the critical radius.](docs/transition.png)](preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf#page=2)

A second construction encodes an exact SAT count in the distance to the nearest complex zero of one graph. The [787-bit example](docs/transition.md#fixed-graph-varying-activity) checks all 16,777,216 codewords and isolates the nearest pair with integer arithmetic. This result uses high precision. [Coarser estimates](preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf#page=31) of the nearest distance are tractable within a constant times $1/m$ of the threshold.

At width three, a [second transition](preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf#page=25) occurs at $R_3+C/m$ for graphs with sublinear cycle rank. Randomized relative approximation works below the leading constant $C_*\approx0.516297$. Above it, the interval contains hard instances. For forests with arbitrary column degrees, the [exact radius calculator](docs/transition.md#the-optimal-radius-on-forests) needs just the bit budget and row width. The [commuting-circuit application](preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf#page=31) concerns multiplicative error for one specified return probability.

**[Counting and perfect sampling by randomized deletion](preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf)**

How can a random cutoff with infinite mean give an efficient counting algorithm? The deletion procedure often finishes well before the cutoff. One draw estimates a logarithm with at most $(m+2)^2$ branch decisions in expectation for $m$ remaining columns. Independent draws give a relative approximation to a complex count. The method also gives perfect samples of spins with real activities and of kernel words with nonnegative activities.

The test is local. Require $|z_j|<1$. In each nonempty check, leave out its smallest activity by modulus. The sum of $\arctan|z_j|$ over the others must be at most $\pi/4$. The randomized algorithm allows equality and has no fixed bound on row or column weights.

[Section 9](preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf#page=15) gives the exact worst log remainder for one column given a bound on its absolute series mass and its first possible degree. A repetition code attains the bound. The [two-bit example](docs/counting.md#when-the-last-length-loses) shows why the maximizing length matters.

**[Fractional covers and packings for Boolean partition functions](preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/main.pdf)**

Local bounds sharpen the deterministic log estimate. The same eight coefficients for 163,850 variables give an error bound of $3.07\times10^{-9}$. The randomized deletion paper gives a further deterministic refinement to $2.64\times10^{-9}$ after choosing the scale. The [comparison table](benchmarks/deletion/README.md#reusing-the-archived-coefficients) keeps the input and order fixed.

### Try it with Python 3.12

```sh
python3 -m src.repair.spectrum -g 3 -d 2 -j 7 --index 5
python3 src/transition/window.py examples/gap.json --depth 2 --threshold 1
python3 benchmarks/transition/nearest.py
python3 src/deletion/certify.py examples/parity.json
python3 src/deletion/count.py examples/complex.json --plan
python3 src/deletion/randomized.py words examples/saturated.json --count 3
```

These examples need only the standard library. See the [transition guide](docs/transition.md), [counting guide](docs/counting.md), [sampling guide](docs/randomized.md) and [Lean proof map](lean/README.md).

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

[Version 1.0](https://github.com/Mapika/parity-methods/tree/867ece0c8a81a1950482ee498e32567153e4ccfb) dates from 14 December 2026. AI tools assisted with mathematical development, proof checks, literature searches, code and writing. These manuscripts have not been independently peer reviewed.

[Lean](lean/README.md) checks the sharp radii, packing and remainder estimates, the first two moments of the ideal counting procedure, tree amplification, the scalar circuit reductions, exact availability for the full lift over eight elements and the finite covering and size bounds for odd-query linear correction. It also checks the adaptive-tree error recursion, the two-query walk description and the separation argument for exact pairs. The complete complexity proofs and the nearest-zero argument are in the manuscript. The bit costs, full sampling procedures and implementations have separate arguments and tests. The [technical supplement](preprints/Verification-and-priority-for-the-theory-papers-December-14-2026/main.pdf) covers the original edition. Formal proofs do not establish priority.

Cite the relevant paper using [citations.bib](citations.bib). The short note and counting paper present overlapping results. See [reuse terms](LICENSE.md) for the collection.
