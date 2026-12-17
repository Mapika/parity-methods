# Checking a three-query corrector

[Paper](../preprints/Superpolynomial-lower-bounds-for-nonlinear-three-query-local-correction-December-17-2026/main.pdf) · [Checker](../src/testing/decoder.py) · [Finite checks](../benchmarks/testing/README.md) · [Lean](../lean/README.md#nonlinear-three-query-correction)

A decision tree chooses positions from the signs it sees. The checker evaluates a distribution of trees for each target on a finite set of clean words, then computes the cubic correction in exact fractions. It can expose a rare branch whose address is popular on uniform inputs even though it meets the query bound on the code.

## Run the six-position example

```sh
python3 -m src.testing.decoder examples/three-query.json --depth 4
```

In the [input](../examples/three-query.json) all signs are equal. For each of the first three targets the decoder takes the product of those three signs with probability $3/4$. With the remaining probability it negates the product of the other three. For the last three targets the product of their own group is always used. The smoothness parameter is $1/6$ in this tiny example. The example tests the recursion itself.

The first group loses the correct sign at step three when a previous prediction is substituted directly into one factor. The cubic formula keeps the sign correct at every step. The first four maximum errors, starting at step zero, are $0$, $1/3$, $31/81$ and $650605/1594323$.

[![Repeated substitutions and the cubic error estimate.](testing.png)](../preprints/Superpolynomial-lower-bounds-for-nonlinear-three-query-local-correction-December-17-2026/main.pdf#page=4)

## Input format

Use an object with the following fields. Positions are zero-based. Supply probabilities and parameters as integers or strings such as `"3/4"`.

| Field | Meaning |
|---|---|
| `words` | Nonempty list of distinct equal-length lists of signs `-1` and `1` |
| `delta` | Positive smoothness parameter at most one |
| `radius` | Optional error ceiling $a$ for the iteration, with $0<a\le1/2$. Default `"1/2"` |
| `rows` | One distribution per target in position order, each a list of `[probability, tree]` pairs |

A leaf is a sign. A query is `[i, negative, positive]`. Follow the negative child if position `i` is $-1$. There may be at most three queries on a path. Queries on different branches need not have the same address. Repeated reads on a path use the remembered answer.

The tool checks the original probability of reading each address on every listed word against $1/(\delta n)$ and the original clean error against $a(1-a)$. At each depth it then stops before addresses reached on a uniform input with probability greater than $1/(\delta n a^3)$. It verifies the bound on clean abort probability, the leaf expansions, the cubic mass budget and both recursive formulas through the requested depth.

## Interpreting the report

`maximum_clean_load` is a single-address probability over the entire run. `maximum_clean_error` is measured before stopping any paths. The two abort fields use the pruned tree. `maximum_cubic_mass` is the sum of absolute coefficients after merging equal monomials, maximized over targets. `maximum_prediction_errors` records the worst absolute error at each depth.

The arithmetic cost of exact cubing grows quickly with depth. Short runs are suitable for checking examples. The [formal invariant](../lean/FourierInference/ResidualIteration.lean) handles all depths under its hypotheses. The command does not test all adversarial corruptions or compute an asymptotic bound from sample data.
