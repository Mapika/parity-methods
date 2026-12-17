# Odd-query local correction over arbitrary alphabets

**Author** · Mark Marosi

**Working draft** · December 17, 2026 · AI-assisted · No independent human peer review

[Read the paper](main.pdf) · [LaTeX source](build/main.tex) · [Finite bounds](../../docs/odd.md) · [Lean proof map](../../lean/README.md#odd-query-correction)

## One sampling argument, three kinds of codes

Suppose a decoder can recover any symbol of a codeword by reading $r=2h+1$ positions. Put $s=n^{1-1/h}$ for block length $n$. The first two results below use a fixed finite alphabet and a fixed positive fraction of adversarial substitutions.

| Setting | Hypothesis | Upper bound |
|---|---|---|
| [Arbitrary codes](main.pdf#page=2) | Adaptive recovery with error at most $\max_{0<a<1}(a-a^r)/(1+a)$ | $s\,2^{O(\sqrt{\log n})}$ bits |
| [Linear over a finite field](main.pdf#page=7) | Adaptive recovery with any success above guessing | Dual radius $O(s\log n)$ and dimension $O(s\log^2 n)$ |
| [Smooth linear identities over any field](main.pdf#page=10) | Bounded number of distinct coefficients, bounded marginal load | Dimension $O(s\log^2 n)$, improving to $O(s\log n\log\log n)$ in characteristic zero |

At three queries, $s=1$. The first bound applies at **75% success** over every fixed finite alphabet and gives superpolynomial length. The usual two-thirds success level falls within the theorem for odd $r\ge7$. The paper treats smooth correction separately and gives estimates for varying alphabet size and corruption fraction.

[![Success thresholds, limits on ordinary correction, and upper bounds on linear code rates.](../../docs/odd.png)](main.pdf#page=3)

The [insertion lemma](main.pdf#page=5) samples one position in each of several independent groups. A variance bound works even if one entry of the inserted tuple determines the rest. In a sum of columns the insertion preserves the sum after a change of target. In a nonlinear code the same calculation controls a test on matrices indexed by words.

The [characteristic-zero result](main.pdf#page=14) constrains the number of different coefficients used, while allowing each coefficient to be arbitrarily large. It applies to the recent constructions of [Dvir](https://arxiv.org/abs/2611.13281) and [Stade](https://arxiv.org/abs/2612.07561). General real three-query correction remains open, as does two-thirds success for arbitrary nonlinear three-query codes.

## Reproduce

From the repository root, using Python 3.10 or later and the standard library, run

```sh
python3 -m src.odd.bounds 1000000 2 5 100000
make odd-test odd-replay
```

The [finite checks](../../benchmarks/odd/README.md) include all the witnesses in the paper. [Lean](../../lean/FourierInference/TupleTheorem.lean) checks the finite-field covering and volume inequalities with the explicit general constants. The adaptive-tree error recursion also has a [formal proof](../../lean/FourierInference/TupleResidual.lean). The sharper calculator, infinite-field bounds and matrix argument have written proofs.

## Citation

```bibtex
@misc{Marosi2026OddQuery,
  author = {Marosi, Mark},
  title = {{Odd-query local correction over arbitrary alphabets}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 17, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/main.pdf}
}
```
