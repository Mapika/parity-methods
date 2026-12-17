# Checks for three-query correction

[Paper](../../preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf) · [Examples and input conventions](../../docs/entropy.md) · [Lean proof](../../lean/FourierInference/ColumnTheorem.lean)

From the repository root, run `make entropy-test` for the first two programs and `make entropy-replay` for the last two. They use Python 3.10 or later and the standard library. Run without `-O`. The proofs in Lean have their own [build and replay](../../lean/README.md).

| Program | What it compares |
|---|---|
| [test_entropy.py](test_entropy.py) | Eight tests include finite-field operations, invalid inputs, shortest expressions versus brute-force search, reverse transition counts and the six-point example. |
| [transfer.py](transfer.py) | Exact fractions verify 6,750 conditional probability identities, including 4,232 nonzero corrections for unequal signed loads. Another 3,808 pairs of hidden subsets and noise values test the bit argument with noise uniform on a radius-one Hamming ball. |
| [incidence.py](incidence.py) | Reduces the binary incidence vectors of all 5,440 lines in four dimensions over the four-element field. Enumerates coset weights using the reduced point columns. |
| [replay.py](replay.py) | For $Q=4$ and $1\le d\le64$, bounds total excess by $5/12$ bit with integer comparisons and checks the [saved digests](reference/affine.json). |

## What is enumerated

The small-instance search builds the additive group of syndromes and adds every available column, with every nonzero scalar in the projective case. It compares all 17,672 affine and 2,017 projective syndrome distances in the twelve test cases. The matrix solver returns actual expressions. Each term is checked in the field of the example.

For $Q=4$ and $d=1,2,3$, explicit sums at each step are grouped by their number of representations. The tests compare these multiplicities, the entropy and the second moment with the rank calculation. For larger parameters, detailed balance checks the transition counts in both directions.

The dimension-four [incidence replay](incidence.py) is independent of the moment formula. Each coset corresponds to a bit in a set of size $2^{21}$. One breadth-first step takes the union of the current set with its translates by each of 256 point columns. Translating by XOR swaps the two halves of the blocks for each set bit of the translating column. The difference in cardinalities between successive steps gives the exact histogram.

## The finite entropy bound

The [replay](replay.py) uses the rank transition counts to obtain the rational numbers $\tau_j$ in the paper. It rounds $1+\tau_j$ upward to a multiple of $2^{-64}$ through step $d+5$. The remaining product is at most $(1-3\tau_{d+6}/2)^{-1}$ by geometric decay and the exponential series. An integer twelfth-power comparison gives the bound without evaluating a logarithm. The program checks the sign of the denominator before use.

To inspect the expected JSON without changing the saved record, run

```sh
python3 benchmarks/entropy/replay.py --print
```

The digest checks reproducibility of the integer paths. The arithmetic comparison establishes the finite inequality. Neither step extrapolates the sharper bound beyond dimension 64.
