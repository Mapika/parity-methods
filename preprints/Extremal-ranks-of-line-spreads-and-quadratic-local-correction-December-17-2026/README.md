# Extremal ranks of line spreads and quadratic local correction

**Author** · Mark Marosi

**Working draft** · December 17, 2026 · AI-assisted · No independent human peer review

[Paper](main.pdf) · [LaTeX source](build/main.tex) · [Reconstruction guide](../../docs/spreads.md) · [Finite checks](../../benchmarks/spreads/README.md) · [Lean proofs](../../lean/README.md#extremal-ranks-of-line-spreads-and-quadratic-local-correction)

A projective line is spanned by a pair of vectors. Record the two-by-two minors of that pair in a row. How many pairwise disjoint lines can fit in a row space of dimension nine? Over the binary field the answer is 21. At rank eight the usual construction gives only 13. A quadratic change of coordinates gives 15, and no family in any binary dimension does better.

## Reading paths

| Question | Where to start |
|---|---|
| Which ranks are solved exactly? | [Theorems 1–4](main.pdf#page=2) |
| Why does a fractional packing of weight $t$ require rank at least $\log_{q^2}^2(1+(q^2-1)t)$? | [Cutting by a hyperplane](main.pdf#page=4) and [the squared logarithm](main.pdf#page=5) |
| What can attain equality? | [Square ranks](main.pdf#page=6) and [the binary shear](main.pdf#page=15) |
| What changes if we allow one more or one fewer dimension? | [Adjacent ranks](main.pdf#page=8) and [the exceptional section](main.pdf#page=12) |
| Can missing lines be recovered from the row space? | [Completion](main.pdf#page=14) and [why 17 is insufficient](main.pdf#page=18) |
| Why does one rank bound both a code dimension and an incidence rank? | [Quadratic functions and affine designs](main.pdf#page=18) |
| What does Lean verify? | [Verification and scope](main.pdf#page=20) |

The coding theorem uses a binary linear code of quadratic functions containing all affine functions. One coordinate with enough disjoint repairs suffices. The design theorem concerns the affine hyperplane designs constructed from projective line spreads. The general four-point design rank problem remains open.

Build from the repository root with `make build/papers/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026.pdf`.

## Citation

```bibtex
@misc{Marosi2026SpreadRanks,
  author = {Marosi, Mark},
  title = {{Extremal ranks of line spreads and quadratic local correction}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 17, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026/main.pdf}
}
```
