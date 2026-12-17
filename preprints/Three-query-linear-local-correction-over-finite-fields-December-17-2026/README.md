# Three-query linear local correction over finite fields

**Author** · Mark Marosi

**Working draft** · December 17, 2026 · AI-assisted · No independent human peer review

[Read the paper](main.pdf) · [LaTeX source](build/main.tex) · [Lean theorem](../../lean/FourierInference/ColumnTheorem.lean) · [Syndrome calculator](../../docs/entropy.md)

## A local rule bounds every linear function

Let a linear code of length $n$ over $\mathbb F_q$ correct any requested symbol with three adaptive queries and success strictly above $1/q$ on every word with up to $\lfloor\delta n\rfloor$ errors. How many symbols of a clean word suffice for a linear function of the message, even if it is absent from the code?

[Theorem 1](main.pdf#page=2) bounds that number by $O((q-1)\delta^{-1}\log_2(2+\delta n))$. This is the covering radius of the dual. Counting short expressions gives a dimension bound of order $(q-1)\log_2^2(2+\delta n)/(\delta\log_2 q)$. [Direct sums of quadratic evaluations](main.pdf#page=8) attain both orders in length and error tolerance at each fixed field size. Sharp dependence on growing $q$ is open.

The covering bound addresses the [finite-field question of Alrabiah and Guruswami](https://arxiv.org/pdf/2404.05864#page=4). [Janzer and Manohar](https://arxiv.org/pdf/2611.03145) obtained the binary dimension order for fixed error tolerance. The proof here follows one random column given the sum, accounts for negative coefficients, and uses the bits of a shortest expression to turn a probability estimate into a covering bound.

[![Information gained by adding a point in two affine examples of length 2 to the power 48.](../../docs/entropy.png)](main.pdf#page=12)

## Designs and exact examples

For binary parity checks supported on a weighted four-point design, [Theorem 2](main.pdf#page=2) gives the leading coefficient $1/(2\log_2 3)$ on $\log_2^2 n$. A [flag of closed sets](main.pdf#page=14) of sizes $1,4,\ldots,4^d$ gives the sharp affine bound $d^2+d+1$. The weak Hamada conjecture for all ordinary designs of these parameters remains open.

[Section 5.2](main.pdf#page=9) gives every coset weight for the binary affine example. In the incidence span of the lines of $\mathbb F_4^4$, **3,024 cosets have minimum weight six**. This disagrees with [Kovalenko, Theorem 5](https://www.mathnet.ru/eng/pdm481). The paper gives a six-point proof and the [incidence enumeration](../../benchmarks/entropy/incidence.py) checks all $2^{21}$ cosets independently of the formula.

## Reproduce

Run these commands at the repository root with Python 3.10 or later. No third-party Python packages are needed for these checks.

```sh
python3 -m src.entropy.express affine 4 '[[0,1],[1,0]]' --parity 0
python3 -m src.entropy.rank_walk -g 2 -d 4 --weights
make entropy-test entropy-replay
```

The [formal proof map](../../lean/README.md#three-query-correction-over-finite-fields) covers the explicit inequalities following Theorem 1, starting at an adaptive corrector. The sharpness constructions, asymptotic estimates and design results are proved in the text. [Reproduction details](../../benchmarks/entropy/README.md) distinguish the finite arithmetic checks from the general results.

## Citation

```bibtex
@misc{Marosi2026LocalCorrection,
  author = {Marosi, Mark},
  title = {{Three-query linear local correction over finite fields}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 17, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf}
}
```
