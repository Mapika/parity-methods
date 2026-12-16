# [Counting and perfect sampling by randomized deletion](main.pdf)

**Project byline** · Parity Methods

**Date** · December 16, 2026

**Status** · AI-assisted working draft. No independent peer review or priority claim.

## What changes at the boundary

The [earlier counting paper](../Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/main.pdf) gives a deterministic polynomial-time approximation for fixed row width and fixed slack. This paper gives a randomized relative approximation with no such restrictions. All activity moduli must be below one. In each nonempty check, omit the smallest modulus. The sum of the arctangents of the others must be at most $\pi/4$. Equality is allowed.

A random path through the deletion identity estimates one term of the logarithmic derivative. The cutoff has infinite mean, yet the path uses at most $(m+2)^2$ branch decisions in expectation for $m$ remaining columns. An independent Poisson product gives an unbiased estimate of the count with relative variance at most one. For real activities, exact conditional probabilities yield perfect spin samples. Nonnegative activities also give perfect kernel-word samples.

The paper extends the [packing bounds](../Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/main.pdf) to absolute Taylor coefficients. It gives a sharp deterministic remainder, a rational interpolation procedure for complex inputs and a direct sampler for real exponential interactions. The latter uses the cubic cancellation of [Fast parity sampling, Section 3](../Fast-parity-sampling-and-the-limits-of-structured-distributional-approximation-December-14-2026/main.pdf) without building a table of Walsh coefficients.

## Which code gives the largest error?

[Section 9](main.pdf#page=15) gives the exact worst log remainder for one column when its absolute series mass and first possible degree are bounded. A repetition code attains the maximum. Its length can change with the scale. The last candidate suffices at every order up to a mass of about 0.7968 at the boundary, or about 0.7671 uniformly over all scales. [Lean checks both thresholds](../../lean/FourierInference/ThresholdValues.lean). The [two-bit example](../../examples/equal-pair.json) tests what happens above them.

## Try it

From the repository root with Python 3.12, run

```sh
python3 src/deletion/certify.py examples/equal-pair.json --q 1 --epsilon .851
python3 src/deletion/count.py examples/complex.json --plan
python3 src/deletion/randomized.py words examples/saturated.json --count 3
python3 src/deletion/exponential.py spins examples/interactions.json --count 3
```

For a hand calculation of the probabilities in [Section 4.3](main.pdf#page=7), use [boundary.json](../../examples/boundary.json). Run `make lean-example INPUT=examples/boundary.json CERTIFY_FLAGS="--epsilon 1/8"` after the Lean cache step to check the exact value and the deterministic log interval.

The [guide](../../docs/randomized.md) describes the input, the independent-bit assumption and the limits of seeded tests.

## Verification

- `make lean-cache` followed by `make lean-replay` builds and rechecks the [formal results](../../lean/README.md). [Counting.lean](../../lean/FourierInference/Counting.lean) connects the original matrix to the first and second moments of the ideal product estimator. The bit-cost analysis, rational interpolation procedure, complete sampling algorithms and code are outside that theorem.
- `make sampling-test` checks finite identities and small inputs. `make sampling-replay` repeats the seeded runs on [wide checks](../../benchmarks/deletion/reference/boundary.json) and [dense exponential interactions](../../benchmarks/deletion/reference/fields.json).
- `make certificate-test` checks the [deterministic command](../../docs/counting.md) and [error comparisons](../../benchmarks/deletion/reference/bounds.csv) at fixed order.
- `make papers` compiles the [source](build/main.tex) twice. See the [reproduction guide](../../docs/reproduction.md) for dependencies.

## Citation

```bibtex
@misc{ParityMethods2026RandomizedDeletion,
  author = {{Parity Methods}},
  title = {{Counting and perfect sampling by randomized deletion}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 16, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf}
}
```
