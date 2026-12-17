# Superpolynomial lower bounds for nonlinear three-query local correction

**Author** · Mark Marosi

**Working draft** · December 17, 2026 · AI-assisted · No independent human peer review

[Read the paper](main.pdf) · [LaTeX source](build/main.tex) · [Exact checker](../../docs/testing.md) · [Lean proof map](../../lean/README.md#nonlinear-three-query-correction)

## How far does a cubic correction reach?

Suppose a binary code stores $k$ bits. After any fixed positive fraction of its symbols has been corrupted, an algorithm can still recover any one bit of the original **codeword** with probability at least $3/4$ by reading three positions. [Theorem 1](main.pdf#page=1) gives a length lower bound of $k^{\Omega(\log k)}$. The code can be nonlinear and the queries adaptive. The constant depends on the tolerated corruption fraction. The theorem leaves the general $2/3$-success case open.

The same lower bound holds for a smooth corrector at clean error $1/4$. For each clean word and target the probability of reading any given address must be at most $1/(\delta n)$ for a fixed $\delta>0$. The error can vary with both the target and the clean word. [Kothari and Manohar](https://arxiv.org/pdf/2404.06513v2#page=17) describe the obstacle this poses for iterating a correction rule.

[![Direct substitution loses the target sign, while the cubic rule preserves it.](../../docs/testing.png)](main.pdf#page=4)

[The key identity](main.pdf#page=3) subtracts a cubic in the current errors. The next error stays below a fixed ceiling at every depth. A telescoping expansion passes just one of the three factors to the previous level. The proof uses a list of complex phases and splits a matrix test among candidate positions.

## Near-perfect smooth correction

[Theorem 2](main.pdf#page=2) assumes clean error $O(1/\log n)$. The upper bound on the number of bits is $O(\log^2 n)$ for nonadaptive decoders with arbitrary Boolean outputs, and $O(\log^3 n/(\log\log n)^2)$ for adaptive decoders. Quadratic evaluations attain the first order when $\delta\le1/3$. [Section 8](main.pdf#page=13) gives the smaller orders forced by larger $\delta$.

## Reproduce

Run at the repository root with Python 3.10 or later. The command-line checker uses only the standard library. The [matrix checks](../../benchmarks/testing/README.md) use NumPy.

```sh
python3 -m src.testing.decoder examples/three-query.json --depth 4
make testing-test testing-replay
```

The [Lean modules](../../lean/FourierInference/ResidualIteration.lean) check the cubic error invariant from the clean polynomial and mass hypotheses. Additional formal proofs cover the six-position example and scalar inequalities. The full matrix argument and asymptotic coding bounds have written proofs in the paper.

## Citation

```bibtex
@misc{Marosi2026NonlinearCorrection,
  author = {Marosi, Mark},
  title = {{Superpolynomial lower bounds for nonlinear three-query local correction}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 17, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Superpolynomial-lower-bounds-for-nonlinear-three-query-local-correction-December-17-2026/main.pdf}
}
```
