# Parity Methods

[Overview](overview.pdf) · [Figures](docs/figures.pdf) · [BibTeX](citations.bib) · [Reproduction guide](docs/reproduction.md)

## 001. Weighted counting and zero-free regions

**[Counting by deletion with unrestricted column degrees](preprints/Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/main.pdf)** · [Source](preprints/Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/build/main.tex) · [Citation and checks](preprints/Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/README.md)

For a binary check matrix with at most $r\ge2$ nonzeros per row, the largest uniform open zero-free polydisk of its multivariate weight enumerator has radius $\tan(\pi/(4(r-1)))$. The closed polydisk works for $r\ge3$. The radius is optimal even when all activities coincide. A deletion argument also gives the sharp constant $\pi/4$ for exponential moments of Boolean polynomials in the incident coefficient norm. For fixed width and fixed slack we give a deterministic fully polynomial relative approximation scheme with no bound on column degree. The recursion branches on a nonzero equation of a Fourier label. The approximation extends to geometric weights on integer variables with binary-encoded or infinite upper bounds. We also obtain sufficient disks for cyclic alphabets and scalar matrix coefficients on compact groups. Exact integer calculations on asymmetric instances certify the logarithm for up to 163,850 variables.

**[A sharp degree-independent radius for Boolean partition functions](preprints/A-sharp-degree-independent-radius-for-Boolean-partition-functions-December-14-2026/main.pdf)** · [Source](preprints/A-sharp-degree-independent-radius-for-Boolean-partition-functions-December-14-2026/build/main.tex) · [Citation and checks](preprints/A-sharp-degree-independent-radius-for-Boolean-partition-functions-December-14-2026/README.md)

We determine the largest uniform zero-free disk for the exponential moment of a multilinear polynomial on independent signs, measured in the incident coefficient norm. The proof bounds all shifted moments by deleting one factor. Remembering which coordinates have lost a factor gives the sharp disk for binary checks of bounded width. This note presents two results from *Counting by deletion with unrestricted column degrees*.

**[Fractional covers and packings for Boolean partition functions](preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/main.pdf)** · [Source](preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/build/main.tex) · [Citation and checks](preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/README.md)

A fractional cover strengthens the cosine lower bound. Fractional packings of a query give a product of tangent bounds and a lower bound on the first possible degree. For binary counting this replaces the variable count in the log remainder by an activity-dependent sum, attained at the coefficient level by repetition codes. A width-five example gives a separation from an earlier sparsity test under every change of binary checks on the same variables. See the [reproducible calculations](benchmarks/deletion/README.md) and [counting command](docs/counting.md).

**[Counting and perfect sampling by randomized deletion](preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf)** · [Source](preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/build/main.tex) · [Citation and checks](preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/README.md)

A randomized relative approximation works for complex rational activities of modulus below one whenever the sum of the incident angles $\arctan|z_j|$ is at most $\pi/4$ after removing any incident column. The algorithm allows equality, unbounded row widths and unbounded column degrees. A random cutoff of infinite mean integrates a logarithmic derivative with a quadratic expected number of branch decisions per draw. Real activities yield perfect spin samples and nonnegative activities yield perfect kernel words. The paper also treats real exponential interactions directly using at most four expected parity substitutions per incidence, counting each isolated spin once. See the [examples](docs/randomized.md) and [formal proof map](lean/README.md).

**[A sharp complexity transition for binary weight enumerators](preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf)** · [Source](preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/build/main.tex) · [Citation and checks](preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/README.md)

A common imaginary activity $it$ gives a sharp transition for each fixed width $r\ge3$. At and below the sharp radius there are polynomial-time relative approximation schemes. Above it, the sign is PP-hard and constant-factor magnitude is #P-hard under Turing reductions for fixed polynomial-time computable $t$, except for the exactly solvable point $t=1$. The hard examples have planar incidence and at most three checks per bit. A second construction recovers an exact SAT count from a high-precision estimate of the nearest complex zero. The paper also gives an exact formula for the optimal forest radius and a sharp leading constant for graphs with sublinear cycle rank. The [guide](docs/transition.md) includes two compilers, a radius calculator and a 24-dimensional enumeration check.

## 002. Sampling and representation

**[Fast parity sampling and the limits of structured distributional approximation](preprints/Fast-parity-sampling-and-the-limits-of-structured-distributional-approximation-December-14-2026/main.pdf)** · [Source](preprints/Fast-parity-sampling-and-the-limits-of-structured-distributional-approximation-December-14-2026/build/main.tex) · [Citation and checks](preprints/Fast-parity-sampling-and-the-limits-of-structured-distributional-approximation-December-14-2026/README.md)

Suppose the absolute Walsh coefficients of each one-site conditional mean of a positive binary law sum to at most $\rho<1$. A backward rank process gives worst-case total variation at most $n(1-(1-\rho)/n)^t$ after $t$ random-scan updates, and perfect sampling in at most $nH_n/(1-\rho)$ expected records. We identify the sharp uniform interaction load $\log(2)/2$ for the biased row test. We then exhibit bounded-degree laws with exact local sampling but exponential approximation cost for positive mixtures of signed and squared structured circuits, even when each component chooses its own variable tree. The lower bound holds for every fixed total variation error below one.

## 003. Time-ordered quantum systems

**[Time-ordered Pauli queries and anticommuting interactions](preprints/Time-ordered-Pauli-queries-and-anticommuting-interactions-December-14-2026/main.pdf)** · [Source](preprints/Time-ordered-Pauli-queries-and-anticommuting-interactions-December-14-2026/build/main.tex) · [Citation and checks](preprints/Time-ordered-Pauli-queries-and-anticommuting-interactions-December-14-2026/README.md)

For a time-dependent Pauli expansion we prove a zero-free region controlled by the incident load and the weighted anticommutation graph. If the maximum load is at most $1/3$ and the largest coefficient envelope times the maximum anticommutation load is at most $1/8$, all normalized nonidentity Pauli moments have modulus at most twice the largest envelope. A shorter-interval sign reversal and a Poisson estimator give bounded unbiased queries with fewer than twenty expected recursive calls. We distinguish this call bound from the cost of manipulating the labels.

## 004. Changes of coordinates

**[Slow local dynamics in recoverable coordinates](preprints/Slow-local-dynamics-in-recoverable-coordinates-December-14-2026/main.pdf)** · [Source](preprints/Slow-local-dynamics-in-recoverable-coordinates-December-14-2026/build/main.tex) · [Citation and checks](preprints/Slow-local-dynamics-in-recoverable-coordinates-December-14-2026/README.md)

We construct positive binary laws with interactions of order at most six and bounded incidence. Every sequence of individually stationary kernels making sufficiently small moves has exponential worst-case mixing time. A polynomial-time procedure recovers a change of basis from the potential list, after which an ordinary single-site sampler suffices. A dense encoding gives a separate finite-size obstruction from displacement affinity. The recovery guarantee assumes the specified factor pattern and exact masks.

## 005. Verification and prior work

**[Verification and priority for the theory papers](preprints/Verification-and-priority-for-the-theory-papers-December-14-2026/main.pdf)** · [Source](preprints/Verification-and-priority-for-the-theory-papers-December-14-2026/build/main.tex) · [Citation and checks](preprints/Verification-and-priority-for-the-theory-papers-December-14-2026/README.md)

This record accompanies the two full papers, the short extract and the two companion manuscripts of the December 14 edition. It separates matches in the literature from the parts of the arguments that may be distinctive. It also distinguishes mathematical guarantees, reproducible finite tests and questions left open.

## 006. Codes and local correction

**[Three-query linear local correction over finite fields](preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf)** · [Source](preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/build/main.tex) · [Guide](docs/entropy.md) · [Lean](lean/FourierInference/ColumnTheorem.lean)

A three-query corrector for a linear code over $\mathbb F_q$ implies a dual covering radius of $O((q-1)\delta^{-1}\log_2(2+\delta n))$ and a dimension bound of $O((q-1)(\delta\log_2 q)^{-1}\log_2^2(2+\delta n))$. Here $\lfloor\delta n\rfloor$ is the adversarial error budget and the worst-case success probability can be any value above $1/q$. The proof uses the distribution of a random summand given the sum. For weighted binary four-point designs the method gives the leading coefficient $1/(2\log_2 3)$ on $\log_2^2 n$. A complete flag of closed sets of sizes $1,4,\ldots,4^d$ gives the sharp affine bound. The unrestricted design conjecture stays open.

**[Doubly transitive binary codes of dual distance four](preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf)** · [Source](preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/build/main.tex) · [Citation and checks](preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/README.md)

The classification up to coordinate permutation applies to binary linear codes of dual distance four whose automorphisms act transitively on unordered pairs. Taking duals addresses [Hawtin and Praeger’s Problem 5.5.24](https://arxiv.org/pdf/2407.09803#page=31). For $D=\log_2 m$ the sharp dimension bound is $1+D/2+D^2/4$. Equality characterizes the dual of the binary point–line code of affine space over the four-element field. The paper classifies vectorial bent functions with doubly transitive codes and proves the growth and density assertions in [Ding, Munemasa and Tonchev’s Conjecture 17](https://arxiv.org/pdf/1808.08487#page=12). It gives exact disjoint repair counts at every length and their joint limits with dimension. Five helpers per set suffice for the unrestricted maximum. See the [calculator](docs/repair.md), [independent replay](benchmarks/repair/README.md) and [formal proof map](lean/README.md).
