# Imaginary activities, counting and zeros

[Mark Marosi, *A sharp complexity transition for binary weight enumerators*](../preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf) · [Proof map](../lean/README.md) · [Archived results](../benchmarks/transition/reference)

An ordinary binary weight enumerator $W(z)=\sum_{Ax=0}z^{|x|}$ counts the words of a linear code by their Hamming weight. At $z=it$, words of weight two modulo four contribute negatively. On an even code the sum is real. It can change sign through a zero.

[![Polynomial approximation up to the threshold, the exceptional angle and the convergence of width-three tree zeros.](transition.png)](../preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf#page=2)

For $r=3$, the threshold is $t=\sqrt2-1$. The first two commands below illustrate the difference between fixing the activity and fixing the graph. They write size reports to the terminal. Use Python 3.12 from the repository root. No third-party packages are needed for these commands or the checks below.

```sh
python3 src/transition/compile.py examples/gap.json --t 5/7 --threshold 1
python3 src/transition/window.py examples/gap.json --depth 2 --threshold 1
```

Both start with [the same formula](../examples/gap.json), $(x_1\lor\neg x_2)\land x_2$. Its only solution sets both variables to one. The input field `variables` is the number of variables. Each list in `clauses` is a disjunction of signed one-based literals. The empty clause is false. An empty list of clauses is true.

## Fixed activity

The [first compiler](../src/transition/compile.py) constructs a parity matrix whose value at $it$, divided by a known positive scale, differs from $2(N-H)-1$ by at most $1/64$. Here $N$ is the number of solutions and $H$ is the threshold. In particular $H=1$ gives a negative answer even though the formula is satisfiable.

```sh
python3 src/transition/compile.py examples/gap.json --threshold 0 --t 5/7
python3 src/transition/compile.py examples/gap.json --threshold 1 --t 4/3
python3 src/transition/compile.py examples/gap.json --threshold 1 --planar --spacing 10
```

- `--width r` sets the row bound. The [tree builder](../src/transition/gadgets.py) needs a rational $t>\tan(\pi/(4(r-1)))$ other than one. It uses exact tangent addition. The actual row bound in a report can be smaller than the requested one.
- `--planar` orders copies of the input bits by median wire destination, then replaces crossings by three XOR checks. `--spacing` separates consecutive ports by that many equality steps.
- `--emit PATH` writes a new JSON file with zero-based `rows` and one Gaussian rational `[0,"t"]` per bit. Both compilers refuse to overwrite a file. The ordinary deletion commands have a sufficient condition for approximation which these hard instances need not satisfy.

At $t=5/7$ the three nonplanar threshold examples each use 203,642 bits and 195,058 checks. The precision is 40 bits. Every local constraint has a flag, and the product of all ideal weights on each linear word has modulus at most one. That fact matters more for precision than the largest individual weight of 256.

In the small-$t$ construction the exact gain can have a very large denominator. When this happens the program uses a dyadic upper bound with a verified one-sided loss. For requested precision $b$, gain $V>1$, upper approximation $V'\le V+1/S$ and $N'$ amplified positions, it requires $N'/S\le 2^{-b-2}$. Then $(V/V')^{N'}\ge1-N'/S$. Rounding the remaining gap down loses at most another $2^{-b-2}$ relatively. The remaining half of the error budget covers the greedy corrections. All physical activities stay exactly $it$.

The asymptotic construction can be expensive in practice. The last planar command has 3,644 swaps, 30,508,477 physical bits and 29,079,530 checks. Start with a size report before requesting a file. The [replay](../benchmarks/transition/replay.py) consumes this entire check stream in memory-bounded blocks. It compares every repeated translated adjacency list to a measured one, verifies all port connections, checks the rotation system of the logical graph and evaluates a rational enclosure using binary elimination. The absolute error in the normalized result is at most $1.024\times10^{-11}$. The [reference](../benchmarks/transition/reference/reduction.json) records outward integer bounds in units of $10^{-14}$.

## Fixed graph, varying activity

The [second compiler](../src/transition/window.py) turns an integer quadratic penalty into pairs of wires. Two selector trees make the first zero depend on the exact number of satisfying assignments. Here the graph depends on the formula and tree parameters. Only the common dyadic activity changes with the threshold.

```sh
python3 src/transition/window.py examples/gap.json --depth 2 --threshold 0 --point
python3 src/transition/window.py examples/gap.json --depth 2 --threshold 1 --point
python3 benchmarks/transition/nearest.py
```

The two points agree at ordinary double precision. Use the full fraction from `--point`. The 787-bit example has 763 checks and a 24-dimensional kernel. At threshold zero the sum is positive. At threshold one it is negative. The compiler constructs an instance of the evaluation problem. Neither compiler makes an oracle call or solves arbitrary SAT instances.

The [independent check](../benchmarks/transition/nearest.py) reconstructs the kernel from the physical rows, enumerates all $2^{24}$ words in Gray-code order and builds its integer weight histogram. For $Q(x)=W(i\sqrt{x})$ it counts one root inside $|x|<(23/50)^2$. Three root squarings suffice for the linear coefficient to dominate on the transformed circle. The program bisects this polynomial without a supplied count. It uses integer interval arithmetic and verifies the final endpoints exactly. The bracket has width at most $2^{-791}$. It expands the bracket in each direction by $2^{-787}$, allowing any answer at the theorem's stated precision. Contracting a physical tree at both endpoints and combining all possible endpoint bounds puts the decoded value between 1 and 1.000001 before rounding. Nine additional tests cover counts 0 through 4 on two-variable CNFs. The [certificate record](../benchmarks/transition/reference/nearest.json) gives the coefficients, two rational endpoints and the result for each of three examples.

`--depth` sets the number of generations of bits. The default root has two child checks. With `--depth 1 --arms 6` the root has six child checks and one external check. Increasing the number of arms in steps of four realizes the unrestricted column regime. `--length` is an optional multiple of four for the repetition length. The command computes a sufficient minimum. The proof uses longer lengths for the asymptotic girth promise.

The compact example has just 42 of its 787 bits in the trees. To apply the asymptotic size rule, choose a padded version. The first command makes a pair of depth-seven trees with column bound three, totaling 45,303 bits including the circuit. The second uses depth one with 2,826 checks per root and totals 12,919 bits. Their threshold points use 1,079 and 1,083 fractional bits respectively. They are tested for sizes, degrees and calibration. The companion single-column variant is tested separately by direct contraction.

```sh
python3 src/transition/window.py examples/gap.json --padded binary --threshold 1
python3 src/transition/window.py examples/gap.json --padded flat --threshold 1
```

## The optimal radius on forests

For a fixed bit budget and a row-width bound, [the radius calculator](../src/transition/forest.py) encloses the smallest possible maximum activity modulus at a zero of any incidence forest. This permits complex activities and unrestricted column weights. The optimal shape has one central bit with disjoint groups of leaves. It can require a phase at the center different from the common phase on the leaves. An even homogeneous subsequence has the same leading constant.

```sh
python3 src/transition/forest.py --width 3 --bits 41
python3 src/transition/forest.py --width 3 --bits 1000000000000 --digits 23
python3 benchmarks/transition/forests.py
```

At one trillion bits the enclosure is $[0.41421356237361134549544,0.41421356237361134549545]$. The calculator uses directed integer rounding and doubling for tangent addition and powering. No tree of that size is materialized. An [independent optimization](../benchmarks/transition/forests.py) checks both sides of 81 small radii with exact rational arithmetic over arbitrary tree shapes. The same file tests the one-column construction of Corollary 16 on 60 physical trees using Gaussian integer contractions. The optimal finite-size constant on general graphs with cycles remains open.

## Precision and independent cycles

Let $g$ count the edges outside a spanning forest of the incidence graph. Theorem 17 gives a second transition for $g=o(m)$. Define $C_*=(1+R_r^2)\log(1/R_r)/2$. At width three, $C_*\approx0.516297$. For fixed $C<C_*$ the whole interval up to $R_r+C/m$ admits randomized relative approximation for sufficiently large sizes. For fixed $C>C_*$ it already contains hard instances with one high-degree column. At equality some even stars have zeros in the interval. The corresponding computational question remains open.

The nearest-zero reduction requires far more input precision than is needed to specify the width of the interval. With the nearest zero promised within $R_r+C/m$, a randomized polynomial-time algorithm can approximate its distance to any fixed inverse-polynomial error. Near this boundary, evaluating a point separated from the zeros by an inverse polynomial is also tractable. These are theoretical runtime guarantees. The experimental checks here concern the reductions and forest formula.

## A tree with two certified endpoint signs

```sh
python3 benchmarks/transition/trees.py --depth 3
python3 benchmarks/transition/trees.py --depth 3 --emit lower
python3 benchmarks/transition/trees.py --depth 3 --emit upper
```

The first command reports a width-$10^{-18}$ bracket for a zero on 170 bits. The next two print the corresponding matrices at opposite signs. The [table of 16 depths](../benchmarks/transition/reference/trees.json) uses the recurrence alone at large sizes. Depth 16 represents more than eleven billion bits. Matrix emission grows as $4^d$ and is intended for small depths.

## Replay and proof boundaries

```sh
make transition-test
make transition-replay
make lean-replay
```

The first target runs [17 tests](../benchmarks/transition/test_transition.py), the independent forest checks and the tree brackets. The second runs the complete reduction checks and nearest-zero certificates. Use ordinary Python with assertions enabled. [Lean installation and cache instructions](../lean/README.md) apply to the third. The tests check finite instances. The Lean project checks selected mathematical steps independently of the Python implementation. The proofs of the asymptotic reductions and the exclusion of closer complex zeros are in the paper.

The results concern worst-case multiplicative approximation and high-precision zero location. They leave open a deterministic approximation scheme at the endpoint and the optimal finite-size margin for bounded-degree graphs with cycles.
