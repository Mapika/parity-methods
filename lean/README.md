# Machine-checked partition functions and code bounds

The project uses Lean 4.35.0 and mathlib v4.35.0, pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Open this directory as the Lean project in an editor. The Python and C++ experiments run independently.

## Build and replay

With [elan](https://github.com/leanprover/elan) and GNU Make available, run these commands from the [repository root](../README.md).

```sh
make lean-cache
make lean-test
make lean-example
make lean-replay
```

- `lean-cache` retrieves compiled dependencies for the imported mathlib modules. A fresh setup needs network access and several GB of disk space. Keep the pinned manifest for a reproducible build.
- `lean-test` runs `lake build` and [Audit.lean](Audit.lean). The audit walks the imported `FourierInference` namespace and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. This includes admissions and extra axioms.
- `lean-example` also uses Python 3 to generate and check `build/CheckedInput.lean`. Its theorem states the matrix, the rational activities, the exact enumerator and the error interval. The default example needs only the Python standard library.
- `lean-replay` runs the audit and replays the project modules with Lean's own kernel checker. This is a second pass in the same proof system. The Make target defaults to two Lean threads to limit memory use. For a smaller machine try `LEAN_NUM_THREADS=1 make lean-replay`.

For the main counting theorem, open [Counting.lean](FourierInference/Counting.lean) and inspect `FourierInference.randomized_counting`. Its inputs are a finite binary check system, the trimmed angle inequalities and column moduli strictly below one. It gives a reduction trace, an exact scalar and a log estimator whose Poisson products have the required first and second moments for any positive rate at least the square of the remaining column count.

For a single module, run `cd lean && lake build FourierInference.Packing`. To inspect the public statements, import [FourierInference.lean](FourierInference.lean) and use `#check FourierInference.log_certificate` or `#print axioms FourierInference.expMean_sharp`.

## Correspondence with the papers

The site type is finite. A column is a finite set of sites and the active indices form a finite set `B`. Distinct indices may have the same support. In the average, Boolean false denotes +1 and true denotes −1. The empty label of `moment` is the partition function. Moments are unnormalised until division is justified.

### Two-query local decoding and correction over arbitrary alphabets

[Paper](../preprints/Two-query-local-decoding-and-correction-over-arbitrary-alphabets-December-17-2026/main.pdf) · [Reader's guide](../preprints/Two-query-local-decoding-and-correction-over-arbitrary-alphabets-December-17-2026/README.md) · [Recover a marked walk](../docs/twoquery.md)

The `FourierInference.TwoQuery` namespace proves the walk description and several supporting inequalities. The principal statement is `Walks.Starts.entropy`. It bounds the mean entropy of conditional walk laws using a finite law for the hidden input and initial address, a list of candidate starts and explicit hypotheses on the revelation histories. A representative history supplies the current graph and the pools reachable from each start. The matching can depend on the whole outcome.

| Part | Modules and main declarations |
|---|---|
| Adaptive default patterns and degree counts | [Tree](FourierInference/TwoQueryTree.lean) · `Tree.simulation`, `Tree.avoids`, `Tree.degree_bound` |
| Expected degree and conditional information | [Weights](FourierInference/TwoQueryWeights.lean), [Info](FourierInference/TwoQueryInfo.lean) · `Law.conditional_test`, `Law.stay`, `Law.trim` |
| Quadratic form of the conditional variance | [Variance](FourierInference/TwoQueryVariance.lean) · `variance_bound`, `indicator_bound` |
| Possible endpoints, mark tests and their tail probability | [Pool](FourierInference/TwoQueryPool.lean), [Walk](FourierInference/TwoQueryWalk.lean), [Marks](FourierInference/TwoQueryMarks.lean) · `candidate_count`, `Schedule.short_recover`, `Trial.exceptional` |
| Logarithmic cost and the uniform walk | [Cost](FourierInference/TwoQueryCost.lean), [Fair](FourierInference/TwoQueryFair.lean) · `Kernel.reference`, `Kernel.cheap`, `Routing.expected_visits`, `Routing.expected_crosses`, `Law.fair_bits` |
| First move, endpoint and marked bits | [Record](FourierInference/TwoQueryRecord.lean), [Description](FourierInference/TwoQueryDescription.lean) · `Walks.reconstruct` |
| Greedy segments and the Kraft bound | [Cut](FourierInference/TwoQueryCut.lean), [Entropy](FourierInference/TwoQueryEntropy.lean) · `Segments.readable`, `Segments.build`, `Law.record_bound` |
| Entropy including exceptional inputs | [Average](FourierInference/TwoQueryAverage.lean), [Forecast](FourierInference/TwoQueryForecast.lean) · `Walks.Starts.entropy` |
| Exact conditional distances and the budget update | [Directed](FourierInference/TwoQueryDirected.lean), [Budget](FourierInference/TwoQueryBudget.lean) · `Geometry.directed_unique`, `Geometry.propagate`, `Geometry.fair_charge` |
| Collision of suffixes for a fixed partner tape | [Private](FourierInference/TwoQueryPrivate.lean) · `Geometry.collision`, `collision_mean` |

The formal pool uses total probability at a labeled endpoint, which includes every individual path of sufficiently large probability. The Python example keeps the maximum probability of one path at each endpoint. Both give the required count.

These are partial formalizations. The matrix exponential step, the reductions from decoders to the abstract finite hypotheses, the selection and rounding argument for dependent coordinates, and the continuous density process have written proofs. Lean checks the exact-pair arguments under explicit directed distance identities. The final coding and private retrieval theorems are in the paper.

### Extremal ranks of line spreads and quadratic local correction

[Paper](../preprints/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026/main.pdf) · [Reader's guide](../preprints/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026/README.md) · [Binary examples](../docs/spreads.md)

The `FourierInference.Spread` namespace proves the squared logarithm bound for fractional packings over finite fields and applies it to quadratic binary codes.

| Part | Files and main declarations |
|---|---|
| Real inequalities and the finite numerical cases | [SpreadLog](FourierInference/SpreadLog.lean), [SpreadScale](FourierInference/SpreadScale.lean), [SpreadNumbers](FourierInference/SpreadNumbers.lean) |
| Rank-two alternating maps, point loads and hyperplane counts | [SpreadLine](FourierInference/SpreadLine.lean), [SpreadWeight](FourierInference/SpreadWeight.lean), [SpreadAverage](FourierInference/SpreadAverage.lean) |
| Induction on the support dimension | [SpreadTheorem](FourierInference/SpreadTheorem.lean) · `fractional_rank`, `square_rank` |
| Formulation from pairs of generators in the exterior square | [SpreadPair](FourierInference/SpreadPair.lean), [SpreadExterior](FourierInference/SpreadExterior.lean) · `exterior_rank` |
| Additive second differences and generator columns | [SpreadPolar](FourierInference/SpreadPolar.lean), [SpreadCode](FourierInference/SpreadCode.lean) · `weighted_dimension`, `quadratic_dimension` |

`exterior_rank` takes two independent vectors for each line and assumes nonnegative weights with load at most one at each nonzero vector. The binary code statements start from spanning generator columns indexed by vectors over `ZMod 2`. Their second differences are additive, and each listed triple $a,b,a+b$ recovers the column at zero. The proofs give both a penalty of $\log_4^2(1+3t)$ for total weight $t$ and the bound $1+d(d+1)$ at full coverage in dimension $2d$.

The equality classification, the exact adjacent ranks, completion, the passage from an arbitrary decoder to repair triples and the affine design result remain paper proofs.

### Local correction at every query count

[Paper](../preprints/Local-correction-at-every-query-count-December-17-2026/main.pdf) · [Reader's guide](../preprints/Local-correction-at-every-query-count-December-17-2026/README.md)

The `FourierInference.Joint` namespace treats the following parts of the argument.

| Part | Declarations |
|---|---|
| Insertion estimates with simultaneous bounds for every subset of slots | [JointMoment](FourierInference/JointMoment.lean) · `Moments.control` and [JointVariance](FourierInference/JointVariance.lean) · `subset_variance`, `inserted_mean` |
| Extension counting and the two choices of exponent | [JointExtension](FourierInference/JointExtension.lean) · `Extension.total_discard` and [JointPowers](FourierInference/JointPowers.lean) · `Exponents.ordinary`, `bounded_multiplicity`, `partner`, `three_groups` |
| Contraction at a target, iteration on the selected targets and the final finite covering estimate | [JointBatch](FourierInference/JointBatch.lean) · `contract`, [JointCore](FourierInference/JointCore.lean) · `core_tiny` and [JointRadius](FourierInference/JointRadius.lean) · `covering` |
| Correction at the boundary of the cube for a signed tensor | [JointFailure](FourierInference/JointFailure.lean) · `one_failure`, [JointDirection](FourierInference/JointDirection.lean) · `Tensor.power_bound` and [JointBoundary](FourierInference/JointBoundary.lean) · `Tensor.corrected` |
| Twelve rational endpoint tests at two-thirds success | [JointCrossings](FourierInference/JointCrossings.lean) · `Cutoff.adaptive_3` through `Cutoff.even_6` |

`covering` works in a finite abelian group with uniformly sampled labels and seeds. A label may have the same value as another. The selected generators include zero and are closed under negation and doubling. Each has a batch of identities with the required overlap and pivot bounds, and the next target stays in the selected set. If every sampled label costs at most $M$ selected generators, the bound is $16M(s+1)(1+jh)$ under the explicit hypotheses `Size`. Here $h$ is the tuple size, $s+1$ the pool size and $j$ the number of rounds.

`Tensor.corrected` assumes the normalized fixed point and a coordinatewise approximation to the indicated matrix power within $1/16$. It proves that the normalization is inactive. The general weighted sampling law, construction of the repair batches, reductions from adaptive decoding, existence and approximation arguments, and the asymptotic conclusions are in the written proof. See the [guide and calculator](../docs/uniform.md).

### [A sharp complexity transition for binary weight enumerators](../preprints/A-sharp-complexity-transition-for-binary-weight-enumerators-December-16-2026/main.pdf)

The following declarations are in `FourierInference.Transition`. The matrix-level nonvanishing results used on the algorithmic side are listed under the earlier papers below.

| Part of the argument | Main declarations |
|---|---|
| Positive amplification up to the first pole | [Amplifier](FourierInference/Amplifier.lean) · `ratio_mono`, `negative_arm`, `reach_pole`, `finish_arm`, `amplifier` |
| Conditional even and odd sums and stability at smaller arguments | [TreeSums](FourierInference/TreeSums.lean) · `Polar.xor`, `Polar.join`, `Cone.cons`, `fold_realize` |
| Complex identities and a zero in every interval immediately below a supercritical $t<1$ | [TreeZeros](FourierInference/TreeZeros.lean) · `entry_xor`, `entry_join`, `chain_formula`, `choose_lengths`, `dense_zeros` |
| A bounded number of corrections per scale, on both sides of one | [Tuning](FourierInference/Tuning.lean) · `geometric_tuning`, `tuning` and [HighActivity](FourierInference/HighActivity.lean) · `paired_arm`, `adjust_bounds`, `high_tuning` |
| Integer Walsh expansion, flag cancellation, planar swap equations, composition of signed errors and sign recovery | [GateGap](FourierInference/GateGap.lean) · `parity_expansion`, `signed_circuit`, `interchange`, `compiler_gap`, `shrink_distance` |
| Quadratic gate cost, four swaps on paired wires, tree selector and scalar decoder | [Selector](FourierInference/Selector.lean) · `penalty_nonnegative`, `balanced_swap`, `selector_formula`, `decode_zero`, `calibrated_gap` |
| Exact radius for unrestricted column weights on an incidence forest, including the attaining star | [ForestRadius](FourierInference/ForestRadius.lean) · `Forest.Tree.nonzero`, `Forest.budget_caps`, `Forest.forest_radius`, `Forest.forest_sharp` |

The formal `Tree` predicate generates a conditional-sum recursion. In `ForestRadius`, `Forest.Tree` separately describes weighted bit trees with arbitrarily many bounded-width checks per bit. `forest_radius` gives nonvanishing below the budget threshold and `forest_sharp` constructs a zero at equality, assuming the full group has gain at least one and the angles precede the first pole. The uniqueness of the crossing as a function of the activity has a written proof. The passage to incidence matrices, degree and planarity checks, the root-location argument for the whole graph, finite-size asymptotics, bit complexity and the full reductions have written proofs. The [finite checks](../docs/transition.md) exercise the programs separately. The theorem `compiler_gap` assumes a signed count and the perturbation budget, and `decode_zero` assumes the zero equation and leakage bound.

### [A sharp degree-independent radius](../preprints/A-sharp-degree-independent-radius-for-Boolean-partition-functions-December-14-2026/main.pdf)

| Result | Main declarations |
|---|---|
| Finite average, characters and independent signs | [Cube](FourierInference/Cube.lean) · `mean_prod`, `chi_symmDiff`, `moment_erase`, `moment_untouched` |
| Deletion and the trigonometric identity | [Angles](FourierInference/Angles.lean) · `angle_step`, `Trimmed` and [Deletion](FourierInference/Deletion.lean) · `Trimmed.controlled`, `Trimmed.nonzero` |
| Quantitative exponential disk, including equality | [Exponential](FourierInference/Exponential.lean) · `tendsto_repeated`, `expMean_lower`, `expMean_ne_zero` |
| Real-coefficient zeros above every larger constant | [Spike](FourierInference/Spike.lean) · `spikeMean_zero`, `expMean_sharp` |
| Actual sum over binary kernel words and both parity disks | [Parity](FourierInference/Parity.lean) · `weightEnumerator_eq_moment`, `weightEnumerator_open`, `weightEnumerator_closed` |
| Width-two boundary zero and larger-width common-activity zeros | [SharpParity](FourierInference/SharpParity.lean) · `weightEnumerator_two_zero`, `weightEnumerator_sharp` |

The local hypothesis at each site is equivalent to the paper's maximum-load condition on nonempty cubes and also covers the empty cube. For sharpness the proof chooses an angle strictly between π/4 and the proposed constant and then a sufficiently large dimension congruent to 1 mod 4. This proves optimality without requiring a particular convergence rate for the plotted sequence.

### [Fractional covers and packings](../preprints/Fractional-covers-and-packings-for-Boolean-partition-functions-December-16-2026/main.pdf)

| Result | Main declarations |
|---|---|
| Theorem 1 and Propositions 3–4 | [Cover](FourierInference/Cover.lean) · `partition_cover`, [Packing](FourierInference/Packing.lean) · `Trimmed.packing`, [Exponential](FourierInference/Exponential.lean) · `expMean_lower_cover`, `expMean_lower_root`, `expMoment_packing` |
| Coefficient estimate and analytic logarithm | [Coefficient](FourierInference/Coefficient.lean) · `norm_coeff_le`, [LogSeries](FourierInference/LogSeries.lean) · `exists_logBranch`, `truncation_error`, `IsLogBranch.column_budget` |
| Theorem 5 for complex activities | [LogCertificate](FourierInference/LogCertificate.lean) · `sum_contribution`, `contribution_disk`, `log_certificate` |
| Theorem 7 and the active-row identity | [ActiveRow](FourierInference/ActiveRow.lean) · `moment_words`, `active_row`, `IsPacking.syndrome_le` and [Delayed](FourierInference/Delayed.lean) · `contribution_coeff_zero`, `delayed_log_certificate`, `delayed_real_certificate` |
| Rational angle recurrence, uniform row packings and positive real value | [Rational](FourierInference/Rational.lean) · `checkAngles_spec`, `radius_of_check`, `trimmed_of_min`, `packing_of_capacity`, `packing_of_disjoint`, `real_log_certificate` |
| Repetition code equality | [Repetition](FourierInference/Repetition.lean) · `Repetition.enumerator`, `Repetition.budget_attained`, `Repetition.order_zero`, `Repetition.sixty_four` |
| Proposition 8 under the small-set incidence hypothesis | [Checks](FourierInference/Checks.lean) · `Represents.degree_bound`, `Represents.narrow` and [Incidence](FourierInference/Incidence.lean) · `UsesPairs.fourUnique`, `NoSquares.expansion` |
| Family C on the field of order 17 | [Affine](FourierInference/Affine.lean) · `all_presentations`, `comparison_lt`, `width`, `common_disk`, `nonzero` |
| Independent small-input verifier | [Exact](FourierInference/Exact.lean) · `cast_exactValue`, `log_enclosure`, `check_certificate` |

For the incidence construction, the general proof starts with the property that each nonempty set of fewer than $g$ edges touches more vertices than edges. A forest has this property. For family C the development proves it directly over the field of order 17. It then treats **every** binary check system with the same kernel on these coordinates, allowing redundant checks. Each has $r^2c \ge 180$ for maximum row and column weights $r,c$. The original width-five rows certify the closed disk of radius $37/187$ for every choice of omitted bits.

For an example without exhaustive enumeration, [Repetition.sixty_four](FourierInference/Repetition.lean) derives $|\log(1+4^{-64})|<4\times10^{-39}$ at order zero. The proof uses the packing on the 63 checks incident to each bit, then bounds each series starting at degree 64.

### [Counting and perfect sampling by randomized deletion](../preprints/Counting-and-perfect-sampling-by-randomized-deletion-December-16-2026/main.pdf)

| Result | Main declarations |
|---|---|
| Deletion in absolute Taylor norm | [Wiener](FourierInference/Wiener.lean), [Absolute](FourierInference/Absolute.lean) · `response_summable`, `contribution_mass` |
| First passage and closed-disk log estimate | [FirstPassage](FourierInference/FirstPassage.lean) · `first_passage`, [Boundary](FourierInference/Boundary.lean) · `boundary_log_certificate`, `IsLogBranch.weighted_summable` |
| Sharp integrated remainder and equality | [Block](FourierInference/Block.lean) · `block_window`, [SharpTail](FourierInference/SharpTail.lean) · `sharp_log_certificate`, [Repetition](FourierInference/Repetition.lean) · `Repetition.sharp_attained` |
| Theorem 12, equality or small mass | [Components](FourierInference/Components.lean) · `equalBits_factor`, `markedRatio_cases` |
| Theorem 12, exact worst case per column | [Monomial](FourierInference/Monomial.lean) · `multipleTail_sum`, [Envelope](FourierInference/Envelope.lean) · `envelope_log_certificate`, [Attainment](FourierInference/Attainment.lean) · `Repetition.envelope_attained` |
| Theorem 13, sharp criteria | [Threshold](FourierInference/Threshold.lean) · `boundary_threshold`, [Discount](FourierInference/Discount.lean) · `discountGap_high`, [Critical](FourierInference/Critical.lean) · `uniform_threshold` |
| Theorem 13, decimal brackets | [ThresholdValues](FourierInference/ThresholdValues.lean) · `discountLimit_bracket`, `boundary_bracket` |
| Reduction by singleton and pair equations | [Contraction](FourierInference/Contraction.lean) · `enumerator_merge`, `Trimmed.merge`, [Reduction](FourierInference/Reduction.lean) · `reduce_to_core`, `Reduction.angular`, `Reduction.value` |
| Finite trees, coefficient signals, work | [Lottery](FourierInference/Lottery.lean) · `Lottery.signal_fork`, [Draw](FourierInference/Draw.lean) · `drawable_feedback`, [Sampling](FourierInference/Sampling.lean) · `draw_log_certificate` |
| Uniform estimate on reduced inputs | [Core](FourierInference/Core.lean) · `trimmed_triple`, `core_budget`, `core_sampling` |
| Random integration and expected branch decisions | [Cutoff](FourierInference/Cutoff.lean) · `cutoff_work`, `cutoff_integral`, `unbiased_core` |
| Product estimator on the original input | [Moments](FourierInference/Moments.lean) · `LogDraw.HasMean.moments`, [Poisson](FourierInference/Poisson.lean) · `poisson_relative_variance`, [Counting](FourierInference/Counting.lean) · `reduced_log_draw`, `randomized_counting` |
| Simultaneous perturbation at a point in the polydisk | [Perturb](FourierInference/Perturb.lean) · `mixed_coefficient`, `simultaneous_perturbation`, `core_perturbation` |
| Exponential race and stopping walk | [Race](FourierInference/Race.lean) · `alternating_exp`, `race_probability`, `race_duration` |
| Pinning and the joint spin law | [Pinning](FourierInference/Pinning.lean) · `Trimmed.pin`, `pin_race`, `spinPath_mass`, `spinPath_normalized`, `log_coin` |
| From row signs to a kernel word | [Thinning](FourierInference/Thinning.lean) · `joint_spin`, `joint_retained`, `joint_word` |
| Real exponential rule estimates | [Implicit](FourierInference/Implicit.lean) · `Implicit.proposal`, `Implicit.geometric_envelope`, `Implicit.thin_linear`, `Implicit.urn_red`, `Implicit.urn_white` |
| Dense family and all valid parity checks | [Dense](FourierInference/Dense.lean) · `Dense.width`, `Dense.Valid.lower` |

The proof of Theorem 12 groups bits agreeing on every kernel word. It proves that the ratio for a marked column has small absolute coefficient mass or is a single monomial. The finite maximum uses delay `b`, one less than the first possible positive degree. `Repetition.envelope_attained` gives a length and activities achieving the integrated absolute coefficient bound at every column of that repetition code. Theorem 13 determines when the last term of the maximum suffices at every order.

The series formalization uses one complex variable. The finite lotteries distinguish failure, a hit with a degree and a bounded multiplier, and probabilistic branching. The infinite estimator is expressed through convergent sums over the cutoff and Poisson length. `LogDraw.steps` evaluates products by iterating the same expectation with independent coordinates. The `safe` and `effort` fields respectively bound the work along a path and in expectation over the cutoff. The theorem concerns this mathematical procedure. A separate rational implementation samples individual branches on demand.

## Checking one numerical answer

```sh
make lean-example INPUT=examples/parity.json CERTIFY_FLAGS="--epsilon 1e-6"
```

For the [six-variable example](../examples/parity.json) the checker recomputes $W=11999987/12000000$ over the rationals. A separate atanh enclosure proves the printed log interval, the absolute error of the estimate and the tolerance. The generated premises use `decide +kernel`. No external numerical result is taken as an axiom.

For another small input, change `INPUT` and inspect the generated columns and activities. The proof checks the numbers in the generated statement. Conversion from an input file to that statement is ordinary Python. Exact enumeration costs exponentially many subsets. The generator accepts up to 20 variables and 128 terms in the independent log enclosure, and kernel reduction may reach resource limits sooner.

The [triangle example](../examples/triangle.json) also exercises the half-weight packing at order zero.

```sh
make lean-example INPUT=examples/triangle.json CERTIFY_FLAGS="--q 1/2 --epsilon 0.026"
```

To test equality in the angular condition with the [boundary input](../examples/boundary.json), run

```sh
make lean-example INPUT=examples/boundary.json CERTIFY_FLAGS="--epsilon 1/8"
```

The [equal pair](../examples/equal-pair.json) tests a peak above both thresholds. At order three its actual error exceeds what the last candidate alone would predict.

```sh
make lean-example INPUT=examples/equal-pair.json CERTIFY_FLAGS="--q 1 --epsilon .851"
```

## Scope

The mathematical proofs and the generated numerical statements are checked separately. No proof here identifies a Python or C++ execution with the abstract procedure. The bit-cost analysis, concentration and amplification, random-bit source, complete sampler implementation, rational interpolation algorithm and large benchmark data have separate arguments or tests. The exponential sampler has formal checks on the proposal inequalities and scalar identities. Its full sampling and integration argument is in the paper. The probabilistic graph construction is outside this development. The coding results have the scopes described below. Formal checking establishes the stated implications without establishing priority.

## Nonlinear three-query correction

The [paper](../preprints/Superpolynomial-lower-bounds-for-nonlinear-three-query-local-correction-December-17-2026/main.pdf) uses a cubic correction to keep the prediction error bounded through arbitrarily many substitutions. Run `cd lean && lake build FourierInference.ResidualBounds` to check this group of proofs in the namespace `FourierInference.Residual`.

| Result | Lean declaration |
|---|---|
| Ordered weighted triples, absolute mass, telescoping and threshold | [ResidualCubic](FourierInference/ResidualCubic.lean) · `Row.telescope`, `Row.diagonal`, `threshold_eq` |
| Uniform prediction error and one recursive factor per term | [ResidualIteration](FourierInference/ResidualIteration.lean) · `System.error`, `System.expansion`, `System.endpoint` |
| Six positions and loss of sign at the third direct substitution | [ResidualExample](FourierInference/ResidualExample.lean) · `Example.sharp`, `Example.wrong_sign`, `Example.agreement` |
| Scalar bounds for a test and the final finite sum | [ResidualBounds](FourierInference/ResidualBounds.lean) · `transfer`, `deficit`, `final_cost` |

The input to `System.endpoint` is a row of signed triples at each target, a lower-order answer, and pointwise probabilities satisfying the clean-mean identity and the error, abort and cubic mass bounds. It proves absolute error at most $1/2$ at every depth for those inputs. The [tree checker](../docs/testing.md) constructs and tests the inputs separately on finite examples. The general derivation from decision trees, operator estimates, entropy argument and final code-size theorems remain written proofs.

## Three-query correction over finite fields

The [paper](../preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf#page=2) gives explicit bounds immediately after Theorem 1. They are proved in the namespace `FourierInference.Column`. To inspect the two conclusions, import `FourierInference.ColumnTheorem` and check `three_query` and `dimension`. Build just these proofs with `cd lean && lake build FourierInference.ColumnTheorem`.

Let $n$ positions carry vectors $v_i$ spanning a finite vector space over a field with $q$ elements. A message is a linear functional and the symbol at $i$ is its value on $v_i$. Take an integer error budget $1\le a<n$, put $N=2n(q-1)$ and define

$$
B=16\left\lceil 4N/a\right\rceil\bigl(32+\lceil\log_2(a+2)\rceil\bigr).
$$

[Corrects](FourierInference/ColumnDecoder.lean) asks for success strictly above $1/q$ on **every** message and every word changed in at most $a$ positions. For each requested symbol there is a distribution on deterministic [strategies](FourierInference/ColumnQuery.lean). A strategy records the positions read and the answer. Agreement on the positions read must preserve both. Any adaptive tree of depth at most three has this property, including early stops and repeated reads. Only finitely many distinct strategies occur on a finite domain.

[ColumnTheorem](FourierInference/ColumnTheorem.lean) gives a coefficient vector of support at most $B$ for every syndrome and proves $q^k\le\binom{N+B-1}{B}$ for $k$-component columns. The file also rules out correction after overwriting the entire word for a nontrivial message space.

| Proof step | Lean sources |
|---|---|
| Translate messages without changing the answers. Extract disjoint spanning sets. | [Query](FourierInference/ColumnQuery.lean), [Decoder](FourierInference/ColumnDecoder.lean), [Slots](FourierInference/ColumnSlots.lean), [Extract](FourierInference/ColumnExtract.lean) |
| Account for all nonzero scalar copies and zero padding. | [Cycles](FourierInference/ColumnCycles.lean), [Field](FourierInference/ColumnField.lean), [Repair](FourierInference/ColumnRepair.lean), [Bound](FourierInference/ColumnBound.lean) |
| Bound conditional variance, including zero-probability atoms. | [Mean](FourierInference/ColumnMean.lean), [Law](FourierInference/ColumnLaw.lean), [Posterior](FourierInference/ColumnPosterior.lean) |
| Transfer signed triples and bound the error from unequal loads. | [Flow](FourierInference/ColumnFlow.lean), [Gain](FourierInference/ColumnGain.lean), [Contraction](FourierInference/ColumnContraction.lean), [Time](FourierInference/ColumnTime.lean) |
| Test a hidden subset of a shortest sum. | [Shift](FourierInference/ColumnShift.lean), [Bits](FourierInference/ColumnBits.lean), [Cost](FourierInference/ColumnCost.lean), [Radius](FourierInference/ColumnRadius.lean) |
| Minimize over all expressions and count multisets. | [Words](FourierInference/ColumnWords.lean), [Volume](FourierInference/ColumnVolume.lean) |

The intermediate theorems `covering` and `binary_covering` apply to fractional triples in finite abelian groups. The latter saves a factor of two when doubling each generator gives zero. The [rational checks](../benchmarks/entropy/README.md), asymptotic simplification, sharpness examples, design results, affine syndrome formula and Python implementation have separate proofs or tests.

## Exact availability over the eight-element field

The [dimension and repair paper](../preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf) has a second proof of its exact finite formula at $g=3$ for the full line lift. The code is the set of all binary functions satisfying the translated plane checks. Helpers are offsets from the requested coordinate. Each helper set determines the target value by XOR on every word in this code.

| Statement | Location in `FourierInference.Repair` |
|---|---|
| Unrestricted maximum at every target and dimension | [RepairExact](FourierInference/RepairExact.lean) · `exact_availability` |
| Locality three, four and at least five | [RepairLocal](FourierInference/RepairLocal.lean) · `local_short`, `local_long` |
| Fractional maximum with unit helper capacities | [RepairFractional](FourierInference/RepairFractional.lean) · `exact_fractional` |
| Cardinality formula and arbitrary-dimensional lower bound | [RepairLower](FourierInference/RepairLower.lean) · `optimum`, `exists_batch`, `lower` |
| Four finite templates, compressed distinctness test and decoding | [RepairTemplates](FourierInference/RepairTemplates.lean), [RepairCheck](FourierInference/RepairCheck.lean), [RepairBase](FourierInference/RepairBase.lean) |
| The field, repair equations and recursive lift | [RepairField](FourierInference/RepairField.lean), [RepairRows](FourierInference/RepairRows.lean), [RepairLift](FourierInference/RepairLift.lean) |
| Necessary conditions on every XOR repair and the bound on triples | [RepairMoments](FourierInference/RepairMoments.lean), [RepairRays](FourierInference/RepairRays.lean) |

The independent [templates in Python](../src/repair/packing.py) use the same arithmetic and seed lists. Lean checks the small tables by kernel reduction and proves the recursion, the upper bound against arbitrary disjoint recoveries and the special rounding loss. This proof covers the full code over eight elements. The classification of group actions, sharp dimension theorem, constructions over other fields and implementation correctness remain outside Lean.

## Odd-query correction

For [Odd-query local correction over arbitrary alphabets](../preprints/Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/main.pdf), the namespace `FourierInference.Tuple` contains the following proofs.

| Scope | Lean modules |
|---|---|
| One uniform position per pool, exact moments and the scalar variance inequality | [TuplePool](FourierInference/TuplePool.lean), [TupleKernel](FourierInference/TupleKernel.lean), [TupleVariance](FourierInference/TupleVariance.lean) |
| The equal-sum insertion identity, including zero atoms, and contraction | [TupleInsertion](FourierInference/TupleInsertion.lean), [TupleShift](FourierInference/TupleShift.lean), [TupleContraction](FourierInference/TupleContraction.lean) |
| A sufficient pool size and number of rounds | [TupleTime](FourierInference/TupleTime.lean), [TupleScale](FourierInference/TupleScale.lean) |
| Padding disjoint spans, constructing representations and counting syndromes | [TupleField](FourierInference/TupleField.lean), [TupleTheorem](FourierInference/TupleTheorem.lean) |
| The exact simplex error and full-depth terms of adaptive trees | [TupleSimplex](FourierInference/TupleSimplex.lean), [TupleTree](FourierInference/TupleTree.lean) |
| Finite-depth stability at a tangent fixed point and the error recursion | [TupleEndpoint](FourierInference/TupleEndpoint.lean), [TupleResidual](FourierInference/TupleResidual.lean) |

`Tuple.odd_query` starts from `Column.Corrects` at $r=h+h+1$ queries, $h\ge1$. Given $0<a<n$ adversarial substitutions, set $m=\lceil a/r\rceil$ and take $b\ge1$ with $b^h\le m$. The explicit radius bound uses $D=2n(q-1)$, $\ell=1+\lfloor2048 hD/b\rfloor$ and $j=\lceil\log_2(8b)\rceil$. At most $16\ell(1+jh)$ nonzero coefficients suffice for every syndrome. `Tuple.dimension` bounds $q^k$ by the corresponding multiset count. The supporting decision-tree and extraction lemmas now accept a query count, defaulting to three.

For arbitrary alphabets `Tuple.endpoint` and `Tuple.signs` take an ensemble of decision trees for each target at a clean word. They require a pointwise wrong-answer bound, including any extra mass from pruning. `Tuple.three_stable` and `Tuple.many_stable` give explicit parameters at error $1/4$ for three queries and $266/729$ for at least seven. The sharper [calculator](../docs/odd.md), pruning, varying coefficient argument, matrix estimates and final asymptotic statements have written proofs in the paper.
