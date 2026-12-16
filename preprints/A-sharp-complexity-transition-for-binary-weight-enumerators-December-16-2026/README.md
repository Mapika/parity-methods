# A sharp complexity transition for binary weight enumerators

**Author** · Mark Marosi

**Working draft** · December 16, 2026 · AI-assisted · No independent peer review

[Read the paper](main.pdf) · [LaTeX source](build/main.tex) · [Run the constructions](../../docs/transition.md) · [Formal proof map](../../lean/README.md)

## Main results

For a binary check matrix with row width bounded by a fixed $r\ge3$, evaluate the weight enumerator at a common imaginary activity $it$. The transition is at $R_r=\tan(\pi/(4(r-1)))$.

| Parameter | Result |
|---|---|
| $0\le t<R_r$ | Deterministic fully polynomial relative approximation |
| $t=R_r$ | Randomized fully polynomial relative approximation |
| $t=1$ | Exact quadratic-phase sum in polynomial time |
| $R_r<t<1$ or $t>1$ | PP-hard sign and #P-hard constant-factor magnitude under Turing reductions |

The table concerns fixed polynomial-time computable real $t$. The hard examples are even codes with nonzero values, planar incidence and at most three checks per bit. [Theorem 1](main.pdf#page=2) specifies the promises, including the reduction types. The circuit consequence is for a specified return probability under commuting gates with a common angle. It does not concern additive error or output sampling.

[Theorem 9](main.pdf#page=13) gives the finite-size exponent on incidence forests. At row and column bounds three the excess above $\sqrt2-1$ is of order $m^{-3/4}$ for the closest tree zero attainable with at most $m$ bits. [Theorem 12](main.pdf#page=16) encodes the exact number of satisfying assignments in the nearest zero of a single planar code. The required precision is high. The proof excludes competing off-axis zeros. The theorem also gives hardness for a supplied rational activity approaching the boundary.

[Theorem 15](main.pdf#page=22) gives the exact multivariate zero radius for all incidence forests at every size with unrestricted column weights. Its excess above $R_r$ is $C_*/m+O(m^{-2})$ with $C_*=(1+R_r^2)\log(1/R_r)/2$. [Corollary 16](main.pdf#page=23) reaches that leading constant in the hardness constructions with just one column of degree above three.

[Theorem 17](main.pdf#page=25) gives a second transition for incidence graphs with sublinear cycle rank. For every fixed $C<C_*$ there is a randomized relative approximation scheme up to $R_r+C/m$ at large sizes. For every fixed $C>C_*$ the interval already admits hard instances. At equality zeros occur on even stars and the computational question remains open. On general graphs a randomized algorithm works for $C\le(1-R_r)\log 2$. [Theorem 18](main.pdf#page=26) gives a further bound in terms of column weight and cycle rank.

[Proposition 20](main.pdf#page=29) handles evaluation up to $R_r+O(1/m)$ given inverse-polynomial distance from any zero on the evaluation line. [Corollary 21](main.pdf#page=31) approximates the nearest modulus in this interval to inverse-polynomial absolute accuracy. The counting reduction in Theorem 12 uses higher precision.

## Verification

Run the following at the repository root with Python 3.12 and GNU Make.

```sh
make transition-test
make transition-replay
```

The first target checks all 278 predicates of arity at most three, the two compilers and small tree zeros. The replay verifies full matrices and a streamed planar construction. An independent [nearest-zero test](../../benchmarks/transition/nearest.py) enumerates a 24-dimensional binary kernel and counts zeros in a disk by repeated root squaring and a strict coefficient inequality.

Run `make lean-cache` then `make lean-replay` for the formal results. These cover the amplifier, tree recursion, greedy tuning, signed circuit identities, perturbation estimates and parts of the selector argument. The full complexity theorems, off-axis exclusion and software are outside those Lean statements. Run `make papers` to typeset the collection.

## Citation

```bibtex
@misc{Marosi2026Transition,
  author = {Marosi, Mark},
  title = {{A sharp complexity transition for binary weight enumerators}},
  howpublished = {Parity Methods, working draft},
  year = {2026},
  note = {December 16, AI-assisted},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf}
}
```
