# [Fractional covers and packings for Boolean partition functions](main.pdf)

**Project byline** · Parity Methods

**Date** · December 16, 2026

**Status** · AI-assisted working draft, without peer review. Lean checks the analytic results, the incidence bounds and the finite affine radius comparison. The probabilistic construction, word classification and implementations have separate arguments and tests.

## Results

A fractional cover improves the cosine lower bound, and a fractional packing bounds a Walsh query by a product of tangents. The log remainder for a binary weight enumerator uses a sum of per-column bounds. A second packing identifies which coefficients must vanish. This gives a [64-bit example](../../lean/FourierInference/Repetition.lean) with a proved order-zero error below $4\times 10^{-39}$. The repetition code attains the coefficient bound. A separate construction tests how much the older sparsity comparison can improve under equivalent checks.

The paper builds on [Counting by deletion](../Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/main.pdf). The analytic estimate in Lemma 6 is a form of Wiener's coefficient inequality. No priority claim is implied by the formal verification.

## Verification

Run the following from the [repository root](../../README.md) with the [reproduction environment](../../docs/reproduction.md).

- `make lean-cache lean-test` fetches dependencies, builds the [Lean project](../../lean/README.md) and checks axiom dependencies. `make lean-replay` also replays declarations in the kernel.
- `make lean-example` checks the [small signed input](../../examples/parity.json) independently, including its exact value and the printed log interval.
- `make certificate-test` checks the [counting tool](../../docs/counting.md), the [seven comparison rows](../../benchmarks/deletion/reference/comparison.csv) and the [family C certificate](../../benchmarks/deletion/reference/affine-12.json).
- `make certificate-replay` also runs GMP deletion on family C and two rewritten systems. `make theory-replay` adds the original seven counting runs, the companion tables and the randomized replays.

The [randomized deletion paper](../Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf) sharpens the remainder and treats the boundary. The counting command now defaults to that bound. Use `--bound delayed` for Theorem 7 of this paper.

## Citation

```bibtex
@misc{ParityMethods2026Fractional,
  author = {{Parity Methods}},
  title = {{Fractional covers and packings for Boolean partition functions}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 16, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/main.pdf}
}
```

## Build

The [LaTeX source](build/main.tex) and its inputs are self-contained. Run pdfLaTeX twice in the source directory, or run `make papers` from the root. Rebuilt copies go under the root's `build/papers/` directory.
