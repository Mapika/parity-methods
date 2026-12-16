# Randomized counting and perfect sampling

The [paper](../preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf) gives two models. All commands below run from the repository root with Python 3.12 and the standard library. The guides to [deterministic certificates](counting.md) and [Lean proofs](../lean/README.md) cover separate checks.

| Goal | Command | Guarantee under the hypotheses |
|---|---|---|
| Deterministic interval for $\log W$ | `certify.py` | A rational bound for the requested input |
| Estimate $\log W$ | `randomized.py log` | Absolute error with a failure bound |
| Estimate $W$, including complex $W$ | `count.py` | Relative error with a failure bound |
| One random product of mean $W$ | `count.py --single` | Relative variance at most 1 |
| A draw of row signs | `randomized.py spins` | Exact spin law for real activities |
| A kernel word | `randomized.py words` | Exact weighted word law for nonnegative activities |
| A real exponential interaction model | `exponential.py` | Spin draws, log estimates and counts |

The probability statements assume independent fair bits and exact integer arithmetic. By default the commands use `secrets.SystemRandom`. A supplied `--seed` switches to a deterministic generator for diagnostics and marks random results `diagnostic`. A seeded interval is a replay check. It has no confidence interpretation.

## Binary checks

Use the [same JSON format](counting.md#try-it-with-python-3) as the deterministic tool. A row is a list of distinct zero-based indices. Each activity is an integer, decimal or rational string. An empty row contributes a fair spin. A column in no checks contributes the factor $1+z_j$. Input `-` reads JSON on stdin.

Let $A_j$ be the set of rows containing index $j$. For row signs $\sigma$, write $\chi_S=\prod_{i\in S}\sigma_i$. The common normalizer is

$$W=\sum_{x\in\ker_{\mathbb F_2} A}\prod_{j:x_j=1}z_j
=2^{-n}\sum_\sigma\prod_j(1+z_j\chi_{A_j}).$$

Use $|z_j|<1$. After omitting the smallest modulus in each nonempty row, require the sum of the remaining $\arctan |z_j|$ to be at most $\pi/4$. The commands test this by rational tangent addition. For a worked calculation of the branch probabilities, see [Section 4.3](../preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf#page=7) and the [boundary example](../examples/boundary.json). The real [saturated input](../examples/saturated.json) attains equality in both rows and has $W=118/81$.

### Real log interval

```sh
python3 src/deletion/randomized.py log examples/saturated.json --epsilon 1/50 --plan
python3 src/deletion/randomized.py log examples/saturated.json --epsilon 1/50
```

The plan requests 17,791 draws for an absolute log error of 0.02 and failure bound 0.01. Use `--trials N` instead of `--epsilon` to set a work budget. The default is 10,000 draws. `--failure` changes the tail probability. For independent draws the reported radius covers sampling error, an optional cutoff bias and the enclosure of free logarithms. The endpoints are rounded outwards.

The default integral uses a random cutoff. At degree $d$ the basic survival probability $1/d$ integrates a log derivative. Although this cutoff has infinite mean, a second bound on the expected work at each fixed cutoff keeps the expected computation finite. The implementation computes the degree-two prefix exactly and adjusts the survival probabilities using disjoint rows. Use `--prefix 0` to omit the exact prefix. `--cutoff K` adds a hard stop, with a bias bound included in the radius. A cutoff too small to meet the requested error gives `inconclusive`.

### Relative counts and unbiased products

```sh
python3 src/deletion/count.py examples/complex.json --plan
python3 src/deletion/count.py examples/complex.json --epsilon 1/5 --failure 1/20
python3 src/deletion/count.py examples/complex.json --single
```

Here `[real, imaginary]` denotes one Gaussian rational. The [example](../examples/complex.json) has exact value $127/120-7\mathrm i/60$. The default plan uses 29 products and 6,844 log draws in expectation. `estimate` is a pair of decimal strings. The relative-error statement uses the complex modulus. The command reserves 10% of the requested tolerance for decimal rendering.

In `--single` mode the exact product appears in `exact_product_hex`, one hexadecimal numerator and denominator pair per component. Recover each rational as `Fraction(int(num, 16), int(den, 16))`. The exact product has the stated mean and is positive on real inputs. An individual sample can be far from its mean. The standard estimate takes coordinate medians and need not be unbiased. Both modes run to completion without a time cap. The paper describes a separate bounded-time conversion.

For complex input, rational moduli are kept exact. The first test rounds irrational moduli upwards with `--envelope-bits` precision, default 256. If this test fails, the command tries a rational interpolation certificate on the reduced system. It rounds down to radii covering slightly smaller evaluations, tests them, chooses one point per product and applies a signed interpolation weight. This works even if the true modulus is closer to the boundary than the first grid can resolve. The plan reports `interpolation` when used. To exercise it on a small example, run

```sh
python3 src/deletion/count.py examples/interpolation.json --envelope-bits 8 --single
```

### Perfect samples

```sh
python3 src/deletion/randomized.py spins examples/tetrahedron.json --count 3
python3 src/deletion/randomized.py words examples/saturated.json --count 3
```

A spin sample is a list of signs in input row order with probability $\prod_j(1+z_j\chi_{A_j})/(2^n W)$. A word sample lists its selected column indices in ascending order, so `[]` means the zero word. Each row meets this list evenly. Its probability is $\prod_{j\in x}z_j/W$. Negative activities are allowed for spin samples only.

The spin sampler pins one row at a time. A walk driven by estimates of the two log normalizers gives each conditional sign without evaluating an exponential. To sample a word, the code thins satisfied factors and draws a uniform word by binary elimination on the retained columns. Samples refer to the original input labels even when the intermediate counting problems contract pairs or drop forced bits.

## Real exponential interactions

Use `couplings` in place of `activities`. For $n$ row spins and real rational interactions the normalized partition function is

$$Z=2^{-n}\sum_\sigma\exp\left(\sum_j J_j\chi_{A_j}(\sigma)\right).$$

Each nonzero coupling needs a nonempty support. A constant interaction can be removed, adding it to $\log Z$ and leaving the spin law unchanged. The sufficient condition is $\sum_{j:i\in A_j}|J_j|\le\pi/4$ at every spin. The implementation checks the finite rational proposal and refresh bounds of the paper. These also accept some inputs beyond that condition.

```sh
python3 src/deletion/exponential.py spins examples/interactions.json --count 3
python3 src/deletion/exponential.py log examples/interactions.json --trials 10000
python3 src/deletion/exponential.py count examples/interactions.json --single
python3 benchmarks/deletion/fields.py --input 256 | python3 src/deletion/exponential.py spins - --plan
```

The [five-spin example](../examples/interactions.json) includes a fair isolated spin. Its plan bounds the expected number of parity substitutions per spin vector by 26. The sampler works directly on incident labels and cancels repeated terms in the cubic expansion of the conditional mean. Each log draw uses a fresh Pólya urn to integrate the response along the whole path of couplings. Reusing the urn within a draw gives all the coin flips a common random temperature.

## Interpreting cost and failure

- `--plan` on estimators gives the requested number of trials or expected number of draws, without generating them. The exponential sampler also has a plan. Exact sampling and a single unbiased product can take a random amount of time. Choosing a seed or discarding long runs can affect the law.
- In the deletion tools, `decisions` includes the individual skips represented by a jump, `skipped` counts skips handled in bulk, `charges` counts degree increments including attempted increments, and `steps` counts accepted walk steps. For exponential models, `rules` counts substitutions, `terms` counts selected interaction labels and `urn_tosses` counts the shared-temperature coin flips.
- A failed sufficient test or an invalid input returns `inconclusive` and exit code 2. The tests give no conclusion about zeros outside their certified region. Time and memory limits remain practical constraints. In particular large exact products and high-precision confidence targets can be expensive.
- `make sampling-test` runs exact branch, law, interpolation, urn and coefficient checks plus fixed-seed diagnostics. `make sampling-replay` repeats the [wide-check runs](../benchmarks/deletion/reference/boundary.json) and [dense exponential runs](../benchmarks/deletion/reference/fields.json). See the [benchmark guide](../benchmarks/deletion/README.md).
