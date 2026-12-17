# Local correction at every query count

**Author** · Mark Marosi

**Working draft** · December 17, 2026 · AI-assisted · No independent human peer review

[Paper](main.pdf) · [LaTeX source](build/main.tex) · [Threshold calculator](../../docs/uniform.md) · [Experiments](../../benchmarks/uniform/README.md) · [Lean declarations](../../lean/README.md#local-correction-at-every-query-count)

A local corrector can use one repair to correct an address in another repair. For an even number of queries, the proof joins two repairs at a shared address and tracks how often several prescribed inputs appear together. The same probability estimate controls a sum of columns and an operator on functions of codewords.

## Reading paths

| Question | Sections |
|---|---|
| What does the query count say about the number of encoded bits? | [Results, examples and comparisons](main.pdf#page=1) |
| Why does a four-query repair give exponent $4/9$? | [Insertion and joining](main.pdf#page=5), [worked example](main.pdf#page=26) |
| How do linear codes give short expressions for all syndromes? | [Linear repairs and scale selection](main.pdf#page=8) |
| How can the argument tolerate nonlinear, adaptive decisions? | [Function tests and matrix powers](main.pdf#page=13), [path reduction](build/sections/11-paths.tex) and [survival](build/sections/13-survival.tex) |
| What if a fixed fraction of symbols may be changed adversarially? | [Even queries](main.pdf#page=29), [odd binary queries](main.pdf#page=33) |
| What is the scope of the numerical and formal checks? | [Thresholds, verification and scope](main.pdf#page=37) |

The [odd-query companion](../Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/main.pdf) gives the underlying odd-query bounds. The information estimate for arbitrary fixed alphabets at even query counts requires sufficiently small clean error or the explicit ordinary correction hypotheses. The paper leaves the general two-thirds case for three queries at small radii open.

Build from the repository root with `make build/papers/Local-correction-at-every-query-count-December-17-2026.pdf`.

## Citation

```bibtex
@misc{Marosi2026EveryQuery,
  author = {Marosi, Mark},
  title = {{Local correction at every query count}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 17, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Local-correction-at-every-query-count-December-17-2026/main.pdf}
}
```
