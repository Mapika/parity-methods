# Local correction at every query count

[Mark Marosi · working draft](../preprints/Local-correction-at-every-query-count-December-17-2026/main.pdf) · [Proof guide](../preprints/Local-correction-at-every-query-count-December-17-2026/README.md) · [Calculator](../src/uniform/bounds.py) · [Replays](../benchmarks/uniform/README.md)

A local corrector must recover **any requested codeword symbol**. It can therefore ask how an address in one repair could itself be repaired. The proof uses two repairs sharing a query to remove that query from both. At four queries this gives two lists of three addresses, after setting aside one address for the next step. The key estimate controls how often a given subset of either list can occur. Highly repeated tuples require a separate treatment.

![Information exponents at three through nine queries and sufficient binary success at three and five queries.](uniform.png)

## Two different guarantees

Let $n$ denote the number of symbols, $k$ the logarithm to base two of the number of codewords and $r\ge3$ a fixed query bound. All alphabets have fixed finite size. Later reads can depend on previous answers.

- **Smooth correction** requires high success on each clean word and a bound $1/(\delta n)$ on the probability of reading each address. Here $\delta>0$ is fixed.
- **Ordinary correction** requires success on every received word differing from the original in at most $\lfloor\delta n\rfloor$ positions. The decoder need not be smooth. Here $\delta$ measures the fraction of changes it can tolerate.

At sufficiently small constant clean error the smooth bound is $k\le n^\alpha\exp(O(\sqrt{\log n}))$. The exponent is $1-2/(r-1)$ for odd $r$, and $1-2(r+1)/((r+2)(r-1))$ for even $r$. The even improvement over the local decoding benchmark is $4/(r(r+2)(r-1))$.

| Queries | Smooth exponent | Sufficient ordinary corruption fraction at two-thirds success | Scope of this fraction |
|---:|---:|---:|---|
| 3 | 0 | 0.0729169562 | Binary adaptive |
| 4 | 4/9 | 0.1191661228 | Any fixed alphabet |
| 5 | 1/2 | 0.0052112869 | Binary adaptive |
| 6 | 13/20 | 0.0836538456 | Any fixed alphabet |
| 7 | 2/3 | Every fixed positive fraction | Any fixed alphabet |

At three queries, exponent zero means $k\le\exp(O(\sqrt{\log n}))$. **Length then grows faster than any fixed power of the number of encoded bits.** The odd-query bound at 75% success for every fixed positive fraction already holds over all fixed alphabets by the [companion paper](odd.md).

For even $r$, let $\eta$ be twice the guaranteed success minus one. For $0<\delta<1/4$ put $D=(1-2\delta)^r-(2\delta)^r$. The smooth exponent also applies to ordinary correction if $\eta\ge D-c$ for a sufficiently small positive constant depending on $r$, the alphabet and $\delta$. When $\eta>D$ by a fixed amount, the stronger bound is $k=O(n^{1-2/(r-1)}\log n)$. The stronger bound holds at every fixed $\eta>0$ for $\delta\ge1/4$. The even rows use rounded upper endpoints, so the strict bound applies there.

## Test a threshold

```sh
python3 -m src.uniform.bounds 3 --radius 0.073
python3 -m src.uniform.bounds 4 --radius 3/25 --success 2/3
python3 -m src.uniform.bounds 4 --radius 1/10 --success 88/125
make uniform-test uniform-replay
```

The first command brackets the adaptive sufficient success between 0.6665811247 and 0.6665811248. The second reports the strict exponent $1/3$. In the third case the success is exactly 0.704, at equality in the even threshold, and the certified exponent is $4/9$.

`sufficient_success` and `sufficient_radius` enclose crossings between adjacent decimals. Use the **upper endpoint**. A zero radius cutoff still requires a positive fixed fraction. A null interval or a false comparison leaves the question undecided. The calculator uses only the explicit inequalities, leaving out the additional slack proved to exist. It gives asymptotic implications, without any finite length constants.

For odd $r$, `adaptive` is the binary guarantee. The `signed_product` row requires each seed to return a signed product of $r$ distinct preselected signs. It gives the smaller sufficient radii 0.0632097677 and 0.0040325016 at three and five reads. The general three-query case at two-thirds success and arbitrarily small positive fractions remains open in this draft.

## Linear codes and earlier work

For ordinary correction over a fixed finite field of order $Q$, linear codes at success strictly above $1/Q$ have dual covering radius $O(n^\alpha\log n)$ and dimension $O(n^\alpha\log^2 n)$. For even $r$ and bounded multiplicity of each exact nonzero column, $\alpha$ can be reduced to $1-2r/(r^2-2)$. The dimension result also holds over arbitrary fields for smooth linear identities with a bounded number of distinct coefficients. The coefficient hypothesis matters.

[Lin's binary linear bound](https://arxiv.org/abs/2611.05034) is stronger for even queries. A trace expansion extends the comparison to fixed finite fields of characteristic two. For binary ordinary correction the strict even threshold follows from [Mergen's working draft on decoding](https://www.gokhanmergen.com/agentic-information-theory/papers/locally-decodable-codes-constant-query.html). The present proof treats near equality and descent from arbitrary finite alphabets. The [three-query working draft on decoding](https://www.gokhanmergen.com/agentic-information-theory/papers/ldc-3query-blocklength-bounds.html) gives stronger length bounds in a different success range.

The [Lean proof map](../lean/README.md#local-correction-at-every-query-count) distinguishes the finite statements proved in Lean from the asymptotic arguments in the paper. These results have not undergone independent human peer review.
