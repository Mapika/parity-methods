# Two-query local decoding and correction over arbitrary alphabets

**Author** · Mark Marosi

**Working draft** · December 17, 2026 · AI-assisted · No independent human peer review

[Paper](main.pdf) · [LaTeX source](build/main.tex) · [Walk example](../../docs/twoquery.md) · [Finite checks](../../benchmarks/twoquery/README.md) · [Lean proofs](../../lean/README.md#two-query-local-decoding-and-correction-over-arbitrary-alphabets)

A decoder reads two answers of one symbol each. Does it help to make every symbol a thousand bits long? For a fixed fraction of adversarial substitutions and fixed success advantage, the block length must grow exponentially in the number of message symbols, uniformly in the size of the common alphabet. This holds for arbitrary encoding functions and adaptive queries.

A corrector must instead recover symbols of the stored codeword. These symbols may be dependent. Here we require the correct answer to beat each wrong answer by a fixed probability gap. A success probability of two thirds suffices. The corrector can make mistakes even on a clean word.

## Reading paths

| Question | Where to start |
|---|---|
| Exactly which success and corruption guarantees are covered? | [Theorems 1–3](main.pdf#page=1) and [comparison with earlier results](main.pdf#page=2) |
| How can the second address depend on the first reply? | [The four default patterns](main.pdf#page=4) |
| What if different words have different correct edges? | [Matrix inequality](main.pdf#page=6) and [encoding paths](main.pdf#page=8) |
| Which extra bits distinguish paths that meet? | [Reconstruction](main.pdf#page=9) and [the four-address example](main.pdf#page=10) |
| How do we remove the dependence on the alphabet? | [End of the local decoding proof](main.pdf#page=10) |
| What changes when the target is itself a stored symbol? | [Revelation tree](main.pdf#page=11), [scale estimates](main.pdf#page=12) and [terminal words](main.pdf#page=14) |
| How much entropy does each server’s query need? | [Entropy of the query with noise](main.pdf#page=15) and [exact retrieval](main.pdf#page=19) |
| What is sharp for fixed exact pairs? | [Directed walks with an entropy budget](main.pdf#page=17) |
| What has a formal proof? | [Verification and scope](main.pdf#page=20) |

Theorem 1 addresses [Arunachalam and Doriguello, Section 1.5, item 1](https://arxiv.org/pdf/2109.02600v3#page=9). Theorem 2 addresses [Bhattacharyya, Gopi and Tal, Section 1.1](https://arxiv.org/pdf/1611.06980v2#page=3). The difference between guessing advantage and a plurality gap matters. The complete binary cube inside a ternary alphabet is a counterexample to the weaker condition for correction.

The retrieval results concern the distribution of client queries, even though a private query reveals no information about the requested index. In the exact common-alphabet model with $k\ge2$ records, each query has entropy at least $k-3+2^{2-k}$ bits, hence fixed width at least $k-2$. The results have no such implication when the replies can contain arbitrarily many symbols.

Build from the repository root with `make build/papers/Two-query-local-decoding-and-correction-over-arbitrary-alphabets-December-17-2026.pdf`.

## Citation

```bibtex
@misc{Marosi2026TwoQuery,
  author = {Marosi, Mark},
  title = {{Two-query local decoding and correction over arbitrary alphabets}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 17, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Two-query-local-decoding-and-correction-over-arbitrary-alphabets-December-17-2026/main.pdf}
}
```
