# Finite checks for line spreads

[Paper](../../preprints/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026/main.pdf) · [Examples and calculator](../../docs/spreads.md) · [Formal proof map](../../lean/README.md#extremal-ranks-of-line-spreads-and-quadratic-local-correction)

Use CPython 3.12 from the repository root with assertions enabled. The tests and replay use the standard library.

```sh
make spreads-test spreads-replay
python3 -m src.spreads.recover examples/repairs-18.json
python3 -m src.spreads.recover examples/repairs-17.json
```

The [unit tests](test_spreads.py) exercise the exact thresholds, binary exterior products, ranks, kernels, hyperplane distributions, invalid inputs and completion examples.

The [replay](replay.py) forms minors directly, takes the binary closure by set addition, and checks the following finite statements.

- All 651 lines of the binary six-space are tested for membership in each of the field, sheared and 17-line spans. The three sections have exactly 21, 21 and 17 lines.
- The six alternating equations cut out the transformed shear. The four rows of the transverse pairing table follow by checking the 100 possible pairs.
- Direct incidence matrices of the two affine line designs have rank 51, giving 13 information bits. The two affine hyperplane designs have rank 16. The replay counts every pair of points in both constructions.
- The 65,536 ambient functional evaluations across both spreads recover the two histograms after accounting for the 64 extensions of each functional on the rank-nine span.
- Every deletion of zero to three lines from either full example preserves its span. The replay checks 3,124 subsets. A separate four-dimensional section of the sheared example meets 15 lines whose exterior products have rank eight.
- For $(q,d)=(3,2),(3,3),(3,4),(5,3),(7,3)$ the script constructs the field example and checks the sizes, disjointness and ranks of the full family and a rank-$d^2-1$ section over the prime field.

These are checks of concrete examples. The uniform upper bounds and classification require proofs. The [plot script](../../src/spreads/plot.py) uses the project plotting dependencies and takes no random samples.
