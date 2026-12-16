# Doubly transitive binary codes of dual distance four

**Author** · Mark Marosi

**Working draft** · December 16, 2026 · AI-assisted · No independent human peer review

[Read the paper](main.pdf) · [LaTeX source](build/main.tex) · [Repair calculator](../../docs/repair.md) · [Formal proof map](../../lean/README.md)

## One list, three applications

[Theorem 9](main.pdf#page=7) lists the binary linear codes with dual distance four whose automorphisms act transitively on unordered pairs of positions. It gives a test for equivalence up to permuting the coordinates. Every code in the list admits an action transitive on ordered pairs as well. Taking orthogonal complements gives a proposed answer to [Hawtin and Praeger’s Problem 5.5.24](https://arxiv.org/pdf/2407.09803#page=31). The proof uses the classification of finite doubly transitive groups.

1. **Dimension and local correction.** Write $D=\log_2 m$ for length $m$. [Theorem 1 and Corollary 2](main.pdf#page=2) give $k\le D^2/4+D/2+1$ at every length, with the same bound for three-query correction under the stated symmetry and error assumptions. Equality identifies the dual of the binary point–line code of affine space over the four-element field. The construction and its dimension are classical.
2. **Bent functions.** [Theorem 22 and Corollary 23](main.pdf#page=22) classify vectorial bent functions with doubly transitive codes up to extended affine equivalence and prove the growth and density assertions of [Ding, Munemasa and Tonchev’s Conjecture 17](https://arxiv.org/pdf/1808.08487#page=12). The qualitative density conclusion has a short independent proof that also covers ordinary transitivity.
3. **Disjoint recovery.** [Theorems 5 and 6](main.pdf#page=3) and [Section 10](main.pdf#page=27) give the maximum number of disjoint repairs at one bit for every code in the list. Allowing five helpers per set always achieves the unrestricted maximum. Its two smallest limiting densities are $9/35$ and $49/155$. [Theorem 3](main.pdf#page=3) gives all limits jointly with the information dimension and the three-helper count.

[![Attainable repair densities and limiting dimensions.](../../docs/repair.png)](main.pdf#page=3)

For lengths $m>28$, [Theorem 4](main.pdf#page=3) forces an affine line geometry when $m>(\lambda+1)^2$, except for one code at length 64. Here $\lambda$ counts weight-four dual checks through any given pair. The strict inequality is sharp at infinitely many lengths.

## Verification

Run the following at the repository root. The calculator and tests use the Python standard library.

```sh
python3 -m src.repair.catalog length 64
python3 -m src.repair.catalog bent 6 2
python3 -m src.repair.spectrum -g 5 -d 2 -j 17 --index 322
make repair-test
make repair-replay
```

The [finite checks](../../benchmarks/repair/README.md) include the exceptional trace-code search, the small-length tables and every repair and inverse query in 20 finite packings. The exact maximum for the full lift over the eight-element field is [proved in Lean](../../lean/FourierInference/RepairExact.lean) at every target in every dimension. The group arguments, other field degrees, asymptotic spectrum and Python implementations are outside the formal proof.

## Citation

```bibtex
@misc{Marosi2026Repair,
  author = {Marosi, Mark},
  title = {{Doubly transitive binary codes of dual distance four}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 16, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf}
}
```
