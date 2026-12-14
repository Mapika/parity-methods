# Counting by deletion

[Paper](../../preprints/Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/main.pdf) · [C++ solvers](../../src/deletion) · [Archived runs](reference) · [Reproduction guide](../../docs/reproduction.md)

Both families use a cycle with additional edges. In A, private variables and pairs of almost identical columns give weight-three words. In B, every vertex contributes a triple, every column has degree at least two and the nine high-degree columns are well separated in the largest case.

| Family | Row width | Largest variable count | Maximum column degree | Certified absolute error in $\log W$ |
|---|---:|---:|---:|---:|
| A | 5 | 163,850 | 19,889 | $2.59\times10^{-8}$ |
| B | 6 | 49,161 | 5,591 | $5.86\times10^{-8}$ |

The weights are distinct and lie between 0.0065 and 0.0095. On each instance even the smallest weight exceeds the Barvinok–Regts comparison radius. The new proof radius is much larger than these weights. Multiplying the weights by sixteen makes the degree-eight error bound on the largest A instance exceed 7,294.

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

Run `make companion-test` to regenerate the companion measurements. Run `make theory-replay` for both the counting and companion replays.

[constant_checks.py](../../src/constant_checks.py) uses rational upper and lower bounds for logarithms, exponentials and the small tangent estimates. [finite_checks.py](../../src/finite_checks.py) checks the compact-group analogue by enumeration on the product of two copies of the permutation group on three objects. It also checks the three-state pin choices for each neighbor of each spin in the six-site example and enumerates fresh coins on every tested two-bit schedule.

[rankmix.py](../../src/rankmix.py) compares all 20,736 length-four three-bit schedules in its alphabet against a forward calculation. It also runs small heat-bath matrix checks. [stress.py](../../src/stress.py) tests roots, biased rows and Pauli insertions. [qtests.py](../../src/qtests.py) performs dense and stochastic Pauli tests. [recover.py](../../src/recover.py), [sparse.py](../../src/sparse.py) and [sample.py](../../src/sample.py) verify basis recovery and exercise sampling.

Mathematical exactness of sampling is an ideal-arithmetic claim. The companion implementations use floating point and seeded pseudorandom numbers. The floating-point replay comparison tolerates relative error 1e-8 or absolute error 1e-10, excluding timing columns. The benchmark coefficient and rational certificate checks use exact equality. Numerical coincidences alone cannot prove mixing or zero-freeness.
