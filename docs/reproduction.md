# Reproducing Parity Methods

[Manuscripts](../CONTENTS.md) · [Counting benchmark](../benchmarks/deletion/README.md) · [Companion tables](../data/reference) · [Figures](figures.pdf)

Run commands from the repository root on Linux. Use CPython 3.12 with assertions enabled, GNU Make, a C++17 compiler and the GMP C++ development libraries. The archived runs used GCC 14.2. The Makefile limits BLAS and OpenMP to one thread. Use the [pinned packages](../requirements.txt) to reproduce the plots and floating-point checks.

```sh
python -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
make test
```

The checks use stored data and locally generated instances. They need no network access after installation. The numerical checks write under `build/`. Lean keeps dependencies and compiled modules in `lean/.lake/`.

## Two-query local decoding and correction over arbitrary alphabets

The [walk decoder and retrieval example](twoquery.md) use the Python standard library. The [finite checks](../benchmarks/twoquery/README.md) include all three-address binary tree simulations, every walk in the figure, adaptive walks with unused reply values, density updates and collisions of suffixes in private retrieval.

```sh
python3 -m src.twoquery.walk examples/marked-walk.json
python3 -m src.twoquery.private 8
make twoquery-test twoquery-replay
```

The [plot script](../src/twoquery/plot.py) enumerates the bit strings and verifies reconstruction. See the [Lean proof map](../lean/README.md#two-query-local-decoding-and-correction-over-arbitrary-alphabets) for exactly which arguments are formalized.

## Extremal ranks of line spreads and quadratic local correction

The [calculator and reconstruction examples](spreads.md) and [finite checks](../benchmarks/spreads/README.md) require only the Python standard library. The replay verifies the exceptional binary configurations in six dimensions and five examples over odd prime fields.

```sh
python3 -m src.spreads.bounds 2 3
python3 -m src.spreads.recover examples/repairs-18.json
python3 -m src.spreads.recover examples/repairs-17.json
make spreads-test spreads-replay
```

The [proof map](../lean/README.md#extremal-ranks-of-line-spreads-and-quadratic-local-correction) identifies the statements verified by Lean. The [plot script](../src/spreads/plot.py) computes every plotted count exactly.

## Local correction at every query count

The [threshold calculator](uniform.md) and [finite checks](../benchmarks/uniform/README.md) use the Python standard library. The replay verifies the decimal endpoints, all role counts through 64 queries, nonuniform sampling, matrix interpolation and binary and ternary attacks.

```sh
python3 -m src.uniform.bounds 3 --radius 0.073
python3 -m src.uniform.bounds 4 --radius 3/25 --success 2/3
make uniform-test uniform-replay
```

The [formal proof map](../lean/README.md#local-correction-at-every-query-count) lists the assumptions and conclusions checked by Lean. The [plot script](../src/uniform/plot.py) evaluates the sufficient conditions by rational arithmetic.

## Odd-query correction

The [finite calculator](odd.md) uses the standard library. The [examples](../benchmarks/odd/README.md) check the witnesses with rational arithmetic and compare the predictions on small trees, urns and grids.

```sh
python3 -m src.odd.bounds 1000000 2 5 100000
make odd-test odd-replay
```

See the [formal proof map](../lean/README.md#odd-query-correction) for the finite-field covering and volume inequalities and the part of the nonlinear proof verified in Lean.

## Nonlinear local correction

See the [decoder guide](testing.md) for the input format, exact fractions and the meaning of the abort probabilities.

```sh
python3 -m src.testing.decoder examples/three-query.json --depth 4
make testing-test testing-replay
```

The [replay](../benchmarks/testing/README.md) enumerates 16,430 trees and checks the matrix identities on small examples. The [Lean proof map](../lean/README.md#nonlinear-three-query-correction) gives the formal scope.

## Local correction over finite fields

The [syndrome guide](entropy.md) explains the field representation, shortest expressions and the exact rank calculations. Use Python 3.10 or later with assertions enabled.

```sh
python3 -m src.entropy.express affine 4 '[[0,1],[1,0]]' --parity 0
python3 -m src.entropy.rank_walk -g 2 -d 4 --weights
make entropy-test entropy-replay
```

The [finite checks](../benchmarks/entropy/README.md) include all cosets for the 256-point affine example. The [Lean proof](../lean/README.md#three-query-correction-over-finite-fields) starts with adaptive local correction and gives the two explicit inequalities from the paper.

## Binary code repairs

Run these from the root using the Python standard library.

```sh
python3 -m src.repair.catalog length 64
python3 -m src.repair.spectrum -g 3 -d 2 -j 7 --index 5
make repair-test
make repair-replay
```

The [repair guide](repair.md) explains the classification tables, field representation and inverse queries. `make repair-test` also checks the [small lengths](../benchmarks/repair/dimension.py) and [exceptional constructions](../benchmarks/repair/finite.py). The [replay](../benchmarks/repair/README.md) checks each repair and every position of 20 finite families against the [reference counts and digests](../benchmarks/repair/reference/packings.json). The arbitrary-dimensional [Lean proof](../lean/FourierInference/RepairExact.lean) treats the full lift over eight elements.

## Counting, sampling and Lean

These small examples use only the standard library. The [deterministic guide](counting.md) and [randomized guide](randomized.md) give the input conventions and guarantee for each command.

```sh
python3 src/deletion/certify.py examples/boundary.json --epsilon 1/8
python3 src/deletion/count.py examples/complex.json --plan
python3 src/deletion/randomized.py spins examples/tetrahedron.json --count 3
python3 src/deletion/exponential.py spins examples/interactions.json --count 3
```

The [Lean project](../lean/README.md) uses elan and a separate pinned mathlib installation. Initial setup needs network access and several GB of space.

```sh
make lean-cache
make lean-example
make lean-replay
```

`make lean-replay` defaults to two Lean threads to avoid excessive memory use. `make lean-test` builds the library and audits its axiom dependencies. `make lean-example` also generates and checks a statement of the exact count and log enclosure for a small input. `make lean-replay` performs the audit and rechecks the compiled declarations in Lean’s kernel. The [main counting theorem](../lean/FourierInference/Counting.lean) treats the mathematical estimator. The implementations, cost analysis and complete sampling procedures have separate tests or written proofs.

## Exact checks

`make test` and `make theory-test` run the same checks.

| Target or file | Comparison |
|---|---|
| `make deletion-test` | 90 irregular signed binary systems and seven small asymmetric instances against enumeration, 96 additional integer or cyclic checks and 60 tests of geometric weights. |
| `make certificate-test` | Small signed inputs and boundary cases, seven reversible row changes, the order-12 classification of family C and eight comparisons at fixed order. |
| `make twoquery-test` | [Decision trees, marked walks and private retrieval](twoquery.md). |
| `make spreads-test` | [Exterior ranks, binary triples and reconstruction](spreads.md). |
| `make uniform-test` | [Success thresholds](uniform.md), slot counts and adaptive corruption patterns. |
| `make odd-test` | [Integer certificates](odd.md), shift estimates, ternary trees and the two-word converse. |
| `make testing-test` | Exact decision trees, signed cubic recursions, matrix tests and invalid inputs. |
| `make entropy-test` | Signed posterior identities, bit tests and shortest expressions for two families of codes. |
| `make repair-test` | Dimension and orbit tables, affine line packings, the exceptional search and witnesses outside the line cases. |
| `make transition-test` | [Both compilers](transition.md), 278 truth tables, the paired-wire costs, exact signed examples and 16 certified tree brackets. |
| `make sampling-test` | Rational branching, interpolation, spin and word probabilities, exponential rules, urn identities, exact references and seeded diagnostics. |
| [finite_checks.py](../src/finite_checks.py) | A compact-group example on $S_3\times S_3$, 1,458 pinned Walsh norms and all 7,776 five-step schedules in the two-bit fair-coin example. |
| [constant_checks.py](../src/constant_checks.py) | Rational enclosures for the Pauli branching estimates, expansion probability and sparse and dense mixing bounds. |

## Full-size and numerical replays

`make theory-replay` runs the following eleven replays and their supporting checks. Run them separately to measure elapsed time without competition from another target.

**`make twoquery-replay`** checks recovery on recorded walks and all bit strings in the figure, along with budget updates and suffix collisions.

**`make spreads-replay`** verifies both binary equality examples after up to three deletions, the saturated 17-line example and five field constructions.

**`make uniform-replay`** compares the [arithmetic checks](../benchmarks/uniform/witnesses.json) including the two-block counterexample and repeated interpolation nodes.

**`make odd-replay`** verifies [seven finite certificates](../benchmarks/odd/witnesses.json), pool moments, adaptive trees and the two grid samplers.

**`make testing-replay`** checks all trees on a three-address menu, the three exact examples and seeded complex matrix diagnostics.

**`make entropy-replay`** enumerates every coset of the 256-point incidence code and checks the entropy bound through field dimension 64.

**`make repair-replay`** checks the number and validity of all repairs against the [archived digests](../benchmarks/repair/reference/packings.json).

**`make deletion-replay`** rebuilds the seven inputs using their seeds. The [replay script](../benchmarks/deletion/replay.py) checks their hashes and incidence structure, calls the [active-row recursion](../src/deletion/active.cpp) and compares all eight integer coefficients and the exact rational truncation intervals with the [archive](../benchmarks/deletion/reference). The timing table goes to standard output. The original measurements include a separate comparison with the [inverse recursion](../src/deletion/inverse.cpp). Use `make deletion-measure` to regenerate those measurements in `build/deletion/output/`. The [benchmark guide](../benchmarks/deletion/README.md) describes the input format, timing conventions and limits of each certificate.

**`make certificate-replay`** runs the GMP recursion on family C and the smallest two rewritten systems. The [affine calculation](../benchmarks/deletion/affine.py) independently classifies the words of weight at most twelve.

**`make transition-replay`** The [nearest-zero check](../benchmarks/transition/nearest.py) enumerates a 24-dimensional binary kernel. The [fixed-activity replay](../benchmarks/transition/replay.py) checks nine full expansions and reads every check of the 30,508,477-bit planar example. See the [transition guide](transition.md) for the numerical and formal scope.

**`make sampling-replay`** repeats [wide binary checks](../benchmarks/deletion/reference/boundary.json) and [dense exponential interactions](../benchmarks/deletion/reference/fields.json). The fixed seed checks implementation behaviour. Probability guarantees require independent bits.

**`make companion-test`** executes six programs in `build/companions/` and [compares](../src/compare_companions.py) eleven reference tables. It skips runtime columns. The tolerances are $10^{-8}$ relative and $10^{-10}$ absolute. These are numerical regression checks. Mathematical exactness of the samplers assumes ideal arithmetic and exact random draws.

| Program | Output or check |
|---|---|
| [rankmix.py](../src/rankmix.py) | Exhausts 20,736 length-four schedules. Computes transition matrices and mixing estimates in `rank.csv`. |
| [sample.py](../src/sample.py) | Compares two samplers with an enumerated six-bit law. Run `make demo` for this check alone. |
| [recover.py](../src/recover.py) and [sparse.py](../src/sparse.py) | Record basis reconstruction in `gl_recovery.csv` and `sparse_recovery.csv`. The sparse simulations reach $N=1024$. The stated sparse mixing theorem begins at $N=4{,}000{,}000$. |
| [qtests.py](../src/qtests.py) | Rebuilds `quantum_dense.csv`, `quantum_mc.csv`, `quantum_ordered.csv` and `quantum_zeros.csv`. |
| [stress.py](../src/stress.py) | Rebuilds `twist.csv`, `uniform_zeros.csv`, `bias.csv` and `bias_limit.csv`. |

## Papers and figures

Install TeX Live with pdfLaTeX, Latin Modern, AMS fonts, microtype, mathtools, booktabs, caption, hyperref, fancyhdr and preview. Use Liberation Sans for the plots. The [new figures](../src/print_style.py) use 180 mm artwork with embedded type and are scaled to the text width. They need Liberation Sans, Arial, Nimbus Sans or Helvetica. The [original figures](../src/figure_style.py) use 6.5-inch artwork. Fonts and TeX versions can change the layout and PDF bytes.

```sh
make papers gallery
make figures
```

- `make papers` compiles all sixteen manuscripts and [overview](../overview.tex) twice. Rebuilt PDFs go to `build/papers/`. Each paper also builds independently with two pdfLaTeX passes from its own `build/` directory.
- `make gallery` extracts the sixteen figure inputs and their captions from the checked-in papers. Output goes to `build/figures/gallery.pdf`.
- `make figures` regenerates the [sharpness data](../data/reference/sharp.csv) and produces a vector PDF, editable SVG and 400 dpi PNG for each figure. The [threshold script](../src/threshold.py) computes explicit zeros. The [transition figures](../src/transition/plot.py) pair the 16 tree brackets with [optimal forest radii](../src/transition/forest.py) at the same bit budgets. The intervals use directed rounding. Their widths are at most twice $10^{-18}$. Both series show midpoint excess over $R_3$ and the comparison uses the exponents proved in the paper. The [code figures](../src/repair/plot.py) show the limiting spectrum and the finite eight-ray construction. The [entropy curves](../src/entropy/plot.py) use the exact rank transitions. The [odd-query plots](../src/odd/plot.py) use rational estimates of the success threshold, the urn comparison and integer linear bounds. Other [plots](../src/figs.py) use the reference tables and seeded constructions.
- `make sync-figures` explicitly replaces the sixteen PDF inputs in the source directories. To typeset the new artwork, run `make papers gallery` afterward.

The counting sensitivity plot uses the analytical tail bound $m(sq)^9/(9(1-sq))$ with multiplier $1\le s\le16$. The pairs $(m,q)$ are $(163850,0.048)$ and $(49161,0.060)$. The bias plot truncates after 80 nonconstant Taylor coefficients. The recovery plots time basis recognition. Error bars for the quantum estimates represent one estimated standard error.
