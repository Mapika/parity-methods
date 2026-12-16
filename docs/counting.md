# Certifying a real binary weight enumerator

Given binary parity checks and real rational activities $y_j$, the [counting command](../src/deletion/certify.py) bounds the natural logarithm of

$$W_A(y)=\sum_{x\in\ker_{\mathbb F_2} A}\ \prod_{j:x_j=1} y_j.$$

It computes an **absolute log error**. On a certified input $W_A(y)>0$, so exponentiating the interval endpoints gives mathematical bounds on the enumerator. Keep the rational output if directed rounding matters. The [randomized guide](randomized.md) covers complex counts, wide checks, exponential interactions and perfect samples.

## Try it with Python 3

Run from the [repository root](../README.md). Small examples use only the standard library.

```sh
python3 src/deletion/certify.py examples/parity.json
```

`make certify` runs the same command. The [sample](../examples/parity.json) has three checks and six variables.

```json
{
  "rows": [[0, 1, 2], [1, 3, 4], [2, 4, 5]],
  "activities": ["1/12", "0.07", "-0.05", "1/20", "0.09", "0.06"]
}
```

The default run uses seven coefficients. It returns $-0.0000014328327430\le\log W_A(y)\le-0.0000007338300347$. The exact enumerator is $11999987/12000000$. Run `make lean-example` for a [machine-checked proof](../lean/README.md#checking-one-numerical-answer) of that particular interval.

A row is a list of distinct zero-based variable indices. The check requires an even number of selected variables in the row. The length of `activities` determines the number of variables. Empty checks have no effect. Variables in no checks are supported and contribute $1+y_j$ each. Integer and decimal JSON numbers and rational strings are read exactly. Negative activities are allowed.

## Run a new instance

```sh
python3 src/deletion/certify.py my-input.json --epsilon 1e-8 --max-order 14 --plan
make build/deletion/active
python3 src/deletion/certify.py my-input.json --epsilon 1e-8 --max-order 14 --timeout 120
```

Use `-` as the input path for stdin. For a full-size test with a second coefficient calculation, try family C.

```sh
python3 benchmarks/deletion/affine.py --input | \
  python3 src/deletion/certify.py - --q 187/1000 --epsilon 1e-7
python3 benchmarks/deletion/affine.py --replay
```

| Option | Meaning |
|---|---|
| `--epsilon` | Positive target absolute error in $\log W$. Defaults to $10^{-6}$. |
| `--max-order` | Cap on the number of coefficients. Defaults to 12. Increasing the order can cost much more time. |
| `--q` | Supply one rational scaling parameter in $(0,1]$, overriding the automatic search. |
| `--bound` | `sharp` is the default. `passage` also accepts $q=1$. The older `delayed` estimate requires $q<1$. |
| `--plan` | Check the region and determine the required order before running either coefficient engine. |
| `--engine` | `auto` enumerates up to 16 incident variables and uses `active` above that. Explicit `enumerate` supports up to 20 incident variables. |
| `--timeout` | Optional limit in seconds on the active C++ subprocess. |
| `--lean` | Emit a proof source file for a small input. Run `make lean-example INPUT=my-input.json` to generate and check it. |

The active engine needs C++17 and the GMP development libraries. Its checks have width at most 15 and the integer numerators after common-denominator scaling must fit a signed C++ `long`. Empty rows and free columns are handled in Python. Order zero requires no coefficient engine.

### Output

- `certified` means the rational upper bound on the error of `log_estimate` meets `epsilon`. `log_lower` and `log_upper` are outward-rounded decimal endpoints. The exact interval is the estimate plus or minus `log_error_bound`.
- `plan` reports a sufficient order and its bound. It contains no numerical estimate.
- `inconclusive` exits with code 2 and a reason. An angular test failure says this sufficient condition cannot certify the input at the attempted scale. It does not imply a zero. If the order cap is the obstacle, the report includes the bound at that cap.
- `system_sha256` hashes compact JSON containing the nonempty rows in order, the vector of integer weights and its common denominator. The benchmark hashes use the original solver input format, which also includes the order.
- With common denominator $D$, the returned integer at position $d-1$ is $D^d d[t^d]\log W_A(ty)$. Divide by $dD^d$ and sum to recover the exact rational estimate.

## How the bound is computed

Choose $q$ and put $z_j=y_j/q$. The code checks $|z_j|<1$ and tests every row after omitting its smallest absolute activity. The tangent of the residual angle is updated using $(u+x)/(1-ux)$ for $x=|z_j|$, starting from zero. Testing the denominator and the bound of one at every step avoids crossing a pole. These comparisons use integers.

After deleting column $j$, the planner visits incident checks in increasing order of residual tangent. One pass takes checks with disjoint residual supports. A second allows each remaining column to appear twice and gives each selected check weight $1/2$. When all checks are disjoint, the first pass already wins. Both choices obey the fractional packing constraints.

Each choice gives two numbers. The **size bound** multiplies $|z_j|$ by the product of the selected tangents raised to their weights. The **delay** is the ceiling of the sum of those weights. If the delay is $d$, the contribution from this column to the logarithmic derivative multiplied by $t$ vanishes through degree $d$. Take the smaller size bound and the larger delay independently. The code uses at most 64 degrees of delay to limit the cost of rational powers on high-degree columns. This can only increase the error bound.

Tangents and products are rounded upward on a $10^{-24}$ grid. For the half weights, the product uses a $10^{-48}$ grid before an upward integer square root. The remaining arithmetic is rational. The field `packing_by_delay` stores the sums $C_d$ of column bounds for each delay $d$. The field `peak_by_delay` stores the corresponding maxima $P_d$. Put $\ell=\max(K,d)+1$.

The [randomized deletion paper, Theorem 5](../preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf#page=4) gives two deterministic bounds, valid up to $q=1$. With `--bound passage` the contribution of group $d$ is at most

$$\frac{C_d q^\ell}{\ell(1-P_d q^{d+1})}.$$

With `--bound sharp` the planner also considers the following when $P_d\le1/2$.

$$\frac{C_d q^\ell}{\ell} F(P_d q^\ell),\qquad F(x)=\frac{-\log(1-x)}x,\quad F(0)=1.$$

The multiplier is increasing. The code rounds its argument upwards, evaluates a positive atanh series with a geometric remainder and rounds the result upwards.

For larger $P_d$, [Theorems 12 and 13](../preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf#page=15) give the sharp binary bound. With $R_h(x)=\sum_{k\ge h}x^k/k$, the group contributes at most

$$
\frac{C_d}{P_d}\max_{d+1\le r\le\ell}\frac{R_{\lfloor K/r\rfloor+1}(P_d q^r)}{r}.
$$

Here $r$ ranges over possible repetition lengths. A single column can realize this worst case. Using a common peak for the group may lose precision. The planner checks only the first length with each distinct quotient $\lfloor K/r\rfloor$. For a fixed quotient every later length gives a value no larger.

The last length always wins up to a peak of 0.767148751. At $q=1$ the cutoff used is 0.796812130. These are [proved lower endpoints](../lean/FourierInference/ThresholdValues.lean) for the two thresholds, rounded down to nine decimal places. Above the applicable endpoint, the planner checks the finite maximum. For arguments close to one it first writes $1-x=2^{-m}(1-y)$ with $0\le y<1/2$. This avoids rounding $x$ to one.

The planner takes the smaller of the rounded sharp and first-passage bounds per group. Summing gives `log_error_bound`. The first-passage comparison is always reported as `passage_bound_at_order`.

For $q<1$, `--bound delayed` reproduces the [earlier estimate from Theorem 7](../preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/main.pdf#page=5), $\sum_d C_d q^\ell/(\ell(1-q))$. The field `delayed_bound_at_order` gives this comparison even when using the default. `packing_bound_at_order` sets all delays to zero. `degree_bound_at_order` also replaces the packing sum by the number of variables. These three comparisons are omitted at $q=1$. The field `activity_budget` uses $\sum_j |z_j|$ without packing.

The automatic search first finds the smallest passing positive multiple of $10^{-6}$ by binary search, refining that grid when needed near one. When the trimmed test holds only at the boundary, it tries $q=1$ directly. It also considers $1/2$ if larger, and the midpoint between the first passing value and one. It chooses the lowest sufficient order, breaking ties by the error bound. This is a finite search. Better scales or packings can exist. The mathematical guarantee uses the selected feasible weights and scale.

## Equality in the angular test

```sh
python3 src/deletion/certify.py examples/boundary.json --epsilon 1/8
make lean-example INPUT=examples/boundary.json CERTIFY_FLAGS="--epsilon 1/8"
```

For the single check with activities $1/2,1/3,-1/4$, omitting the smallest magnitude leaves $\arctan(1/2)+\arctan(1/3)=\pi/4$. The exact value is $23/24$. The default bound meets the requested error at order 8, the first-passage bound at order 10. The delayed bound requires strict slack and cannot certify this case.

## When the last length loses

```sh
python3 src/deletion/certify.py examples/equal-pair.json --q 1 --epsilon .851
python3 src/deletion/certify.py examples/equal-pair.json --q 1 --epsilon .851 --bound passage
make lean-example INPUT=examples/equal-pair.json CERTIFY_FLAGS="--q 1 --epsilon .851"
```

The [two bits](../examples/equal-pair.json) must agree, so $W(t)=1-0.81t^2$. At order three the actual log error at one is $-\log(0.19)-0.81$, about 0.850731. The length-two candidate gives exactly that error before rounding. Using the length-four candidate alone would underestimate it at about 0.830366. The default certifies the requested tolerance at order three. The first-passage bound needs order ten.

## Two examples with no Taylor coefficients

```sh
python3 src/deletion/certify.py examples/triangle.json --q 1/2 --epsilon 0.026
```

In this [four-variable input](../examples/triangle.json), removing column 0 leaves the three edges of a triangle. Any two intersect. All three fit at half weight, which certifies a delay of two. At order zero the default error bound is below 0.01262. Under `--bound delayed` the half weights give a bound below 0.02515, while using only disjoint rows in that formula would give more than 0.0317. The exact enumerator is $4097/4096$.

For a 64-bit repetition code, every pair of variables is required to be equal. There are just two words, so $W=1+4^{-64}$. The following pipeline certifies the log within $4\times10^{-39}$ with a zero estimate, using the standard library alone.

```sh
python3 - <<'PY' | python3 src/deletion/certify.py - --epsilon 1e-12
import itertools, json
rows = list(itertools.combinations(range(64), 2))
print(json.dumps({"rows": rows, "activities": ["1/4"] * 64}))
PY
```

The [Lean proof](../lean/FourierInference/Repetition.lean) of this last bound uses the general delayed remainder theorem. The default CLI gets below $2.94\times10^{-39}$. On repetition codes with negative activity product of magnitude at most $1/2$, the sharp formula before rounding attains the true log error at every order below the word length.

## Verification boundary

The Lean library proves the analytic bounds. For small inputs the generated Lean proof checks the exact rational sum and the numerical interval independently. A large-instance JSON result is a reproducible computation using the proved bound. It relies on the implementation for the matrix, the coefficients and the arithmetic. See the [benchmark checks](../benchmarks/deletion/README.md) for the independent enumeration and low-weight classification tests.
