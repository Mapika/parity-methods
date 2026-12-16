# Counting by deletion

[Original paper](../../preprints/Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/main.pdf) · [C++ solvers](../../src/deletion) · [Archived runs](reference) · [Reproduction guide](../../docs/reproduction.md)

For a custom system, start with the [JSON counting command](../../docs/counting.md). The [randomized guide](../../docs/randomized.md) covers complex activities, perfect samples and real exponential interactions. The [Lean proof map](../../lean/README.md) links the mathematical claims to formal statements.

## Original order-eight measurements

The two original families use a cycle with additional edges. In A, private variables and pairs of almost identical columns give weight-three words. In B, every vertex contributes a triple, every column has degree at least two and the nine high-degree columns are well separated in the largest case.

| Family | Row width | Largest variable count | Maximum column degree | Certified absolute error in $\log W$ |
|---|---:|---:|---:|---:|
| A | 5 | 163,850 | 19,889 | $2.59\times10^{-8}$ |
| B | 6 | 49,161 | 5,591 | $5.86\times10^{-8}$ |

The weights are distinct and lie between 0.0065 and 0.0095. For the matrices supplied to the solver, even the smallest weight exceeds the Barvinok–Regts comparison radius. The new proof radius is much larger than these weights. Multiplying the weights by sixteen makes the degree-eight error bound on the largest A instance exceed 7,294.

## The effect of changing rows

[comparison.py](comparison.py) reconstructs each original input and verifies its hash. It groups rows by their set of columns of degree above 64 and takes adjacent differences over the binary field within groups. It then verifies that prefix sums restore every row. This preserves the kernel and every activity. All seven instances now fall inside the earlier comparison disk. The largest A instance changes from width 5 and maximum column degree 19,889 to width 6 and maximum degree 20.

The [comparison table](reference/comparison.csv) records both hashes, width and degree, the order needed to meet the original tolerance under the transformed comparison formula, and exact rational error bounds. The packing bounds use the **original rows**, original coefficients and original scaling parameter. They report the coefficient bound of [Theorem 5 in the packing paper](../../preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/main.pdf#page=4). Use `--bound delayed` for the refinement using vanishing terms in Theorem 7. The last column of the table below rounds the new bound upwards.

| Family | Variables | Order | Scaling parameter | Packed log error |
|---|---:|---:|---:|---:|
| A | 163,850 | 8 | 0.048 | $3.07\times10^{-9}$ |
| B | 49,161 | 8 | 0.060 | $5.25\times10^{-9}$ |
| C | 6,647 | 12 | 0.187 | $3.88\times10^{-8}$ |

## Family C

[affine.py](affine.py) uses seed 16122026. Each incidence between a point and a nonvertical line over the field of order 17 gives a row with one private bit and two bits from each endpoint's triple. The 4,913 rows have width five. The 6,647 activities are distinct and lie between 0.035 and 0.037. For any equivalent binary check matrix on the same variables, $r\sqrt c\ge6\sqrt5$, so even the smallest activity is outside the earlier comparison region. [Sections 7 and 8](../../preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/main.pdf#page=7) prove this claim and a growing family of separations. The [formal proof](../../lean/FourierInference/Affine.lean) covers the finite radius comparison for every choice of omitted bits. The two sufficient radii are compared without auxiliary variables.

At order 12 the [certificate](reference/affine-12.json) gives $0.0270017089383716\le\log W\le0.0270017863447300$. The independent calculation uses constant vertex triples and single selected vertex bits of degree 11 with their forced private bits. These exhaust the words of weight at most twelve. No recursive solver is used for this check.

```sh
make certificate-test
make certificate-replay
python3 benchmarks/deletion/affine.py --input | python3 src/deletion/certify.py - --q 0.187 --epsilon 1e-7 --bound delayed
```

The test target compares the CLI with exact signed enumeration, recomputes [comparison.csv](reference/comparison.csv), and checks the independent affine calculation. The replay target also checks the unchanged GMP engine on family C and the smallest rewritten A and B matrices. Use `--report` with either benchmark script to print regenerated reference data without overwriting the archive.

## Reusing the archived coefficients

[bounds.py](bounds.py) computes the error bounds of [Theorem 5 in the randomized paper](../../preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf#page=4). The Taylor coefficients and target activities stay fixed. The second comparison also lets the planner choose the scale $q$. All error bounds below are for $\log W$ and rounded upwards. [bounds.csv](reference/bounds.csv) includes all eight systems as exact fractions.

| Family | Variables | Order | Sharp at original $q$ | Chosen $q$ | Sharp at chosen $q$ |
|---|---:|---:|---:|---:|---:|
| A | 163,850 | 8 | $2.92\times10^{-9}$ | 0.047213 | $2.64\times10^{-9}$ |
| B | 49,161 | 8 | $4.93\times10^{-9}$ | 0.058841 | $4.41\times10^{-9}$ |
| C | 6,647 | 12 | $3.15\times10^{-8}$ | 0.185556 | $2.91\times10^{-8}$ |

The [certificate tests](test_certify.py) compare the optimized repetition-length search with all candidate lengths using 90-digit logarithms. They cover 576 combinations of peak, scale, order and delay, including both sides of each [threshold](../../lean/FourierInference/ThresholdValues.lean). The [equal-pair check](../../docs/counting.md#when-the-last-length-loses) has an independent Lean proof of its numerical interval.

## Wide checks and high-order interactions

[boundary.py](boundary.py) constructs signed examples that attain equality on every row. On the dense input with 96 rows and 4,561 columns, every nonempty equivalent check on the same variables has width at least 96. Grouping by the number of negative spins and correcting the triangle weights gives an exact value. Its log rounds to $-1.733815$. For the simplex family we sum over all 512 sign assignments. The [record](reference/boundary.json) includes directed enclosures and the seeded estimates.

[fields.py](fields.py) puts one interaction on the complement of each spin for even $n$. The parities form a binary basis. At common magnitude $J=0.785398/(n-1)$ this gives $Z=\cosh(J)^n$. On 256 spins the rational proposal bounds give at most 206,336 expected substitutions per full sample. The [eight seeded samples](reference/fields.json) averaged 201,106. The log reference is a decimal approximation. Substitution counts exclude the cost of arithmetic and set operations.

```sh
make sampling-test
make sampling-replay
python3 benchmarks/deletion/boundary.py --input dense --size 96 | \
  python3 src/deletion/randomized.py log - --trials 100000 --seed 16122026
python3 benchmarks/deletion/fields.py --input 256 | \
  python3 src/deletion/exponential.py spins - --plan
```

The replay uses seed 16122026 for diagnostics. A fixed seed gives reproducibility. The probability guarantees in the paper assume independent fair bits.

## Running the checks

Run all commands from the [repository root](../../README.md) with assertions enabled. Python 3.12.16 and GCC 14.2.0 on Linux were used for the archived benchmark with GMP integers and optimization level three. Instances are synthetic. Each run uses one C++ thread. The recorded elapsed times are individual observations, with no speedup claim. The auxiliary numerical checks use the pinned Python dependencies in the repository root.

## Counting

* `make theory-test` covers 90 irregular signed binary systems on both C++ recursions, four small family A and three family B systems against nullspace enumeration, 96 additional integer and cyclic coefficient checks, 60 capped and uncapped geometric-weight tests, exact finite group and rank tests, and rational bounds on the proof constants.
* `make deletion-replay` reconstructs each order-eight instance from its seed. `make deletion-measure` performs the first-run measurement protocol and the additional inverse-recursion runs. The direct small tests determine a nullspace basis by elimination, enumerate its words and use the identity `W D = t W'` to recover the derivative coefficients without either deletion recursion.
* For A, `makecase.py` uses seed `781+N`. For B, `cubic.py` uses `599001+N`. Sampling without replacement gives distinct activity numerators. The two sides of the incidence graph are the only initial colors. Distinct stabilized colors rule out permutations preserving these two sides. They give no guarantee against every algebraic simplification.
* The C++ programs accept binary checks with at least one incident variable per row and at least one occurrence of every column. Remove empty rows and factor out zero columns first. These small-width benchmark kernels accept nonempty rows through width 15 in `active`. The common validated range for the benchmark is width at most six. Input weights fit signed machine integers. All series coefficients are GMP integers. Use `alphabet.py` for the general small integer and cyclic tests and `box.py` for geometric activities. The general complex-rational approximation algorithm and bit bounds are given in the paper.

To run the smaller width-five instance directly, use

```sh
make build/deletion/active
python3 benchmarks/deletion/makecase.py 1024 5 8 | build/deletion/active
```

The input starts with the number of checks, number of columns and order. The next line is the vector of weights. Each remaining line is a row width and its distinct zero-based column indices. The programs return the integers `D[d] = d [t^d] log W(t a)` on standard output and visit diagnostics on standard error. Multiply activity numerators by 10 to the power −8 for the reported examples.

[asymmetric.csv](reference/asymmetric.csv) and [cubic.csv](reference/cubic.csv) contain original runs. JSON files store exact integer coefficients and rational truncation sums and radii. The displayed decimal estimate is truncated for storage. The lower and upper endpoints are rounded outwards from the exact fractions. The comparison radius in the CSV is for display. The strict comparison uses squared integer inequalities. The SHA-256 hash covers the full input including the requested order.

[replay.csv](reference/replay.csv) measures a separate invocation of each case. Its pipeline clock includes generation, structural checks, hashing, solver execution and rational verification. It excludes Python startup and writing the result CSV. The single-process C++ timer and subprocess wall time use different boundaries. Linux peak RSS in a subprocess can include memory inherited from the launcher before exec. The largest inherited high-water mark persists in some of the rows. No memory comparison is based on those entries.

## Mathematical checks

Run `make companion-test` to regenerate the companion measurements. Run `make theory-replay` for all four targets, including family C and the seeded sampling runs.

[constant_checks.py](../../src/constant_checks.py) uses rational upper and lower bounds for logarithms, exponentials and the small tangent estimates. [finite_checks.py](../../src/finite_checks.py) checks the compact-group analogue by enumeration on the product of two copies of the permutation group on three objects. It also checks the three-state pin choices for each neighbor of each spin in the six-site example and enumerates fresh coins on every tested two-bit schedule.

[rankmix.py](../../src/rankmix.py) compares all 20,736 length-four three-bit schedules in its alphabet against a forward calculation. It also runs small heat-bath matrix checks. [stress.py](../../src/stress.py) tests roots, biased rows and Pauli insertions. [qtests.py](../../src/qtests.py) performs dense and stochastic Pauli tests. [recover.py](../../src/recover.py), [sparse.py](../../src/sparse.py) and [sample.py](../../src/sample.py) verify basis recovery and exercise sampling.

The original six companion programs use floating point and seeded pseudorandom numbers. Their exact sampling claims assume ideal arithmetic. The new [deletion samplers](../../docs/randomized.md) use rational arithmetic. The floating-point replay comparison tolerates relative error 1e-8 or absolute error 1e-10, excluding timing columns. The benchmark coefficient and rational certificate checks use exact equality. Numerical coincidences alone cannot prove mixing or zero-freeness.
