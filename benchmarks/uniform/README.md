# Finite checks for local correction at every query count

Run from the [repository root](../../README.md) with Python 3.10 or later. These experiments use integers and fractions throughout. They need no input files outside this repository.

```sh
make uniform-test uniform-replay
```

The [tests](test_uniform.py) include exact equality at the even threshold, invalid inputs, rounding near a crossing, and the difference between signed products and general binary trees. The [full replay](replay.py) repeats the experiments at the archived sizes and compares all results with [witnesses.json](witnesses.json). Keep assertions enabled.

| Experiment in [cases.py](cases.py) | Check |
|---|---|
| `crossings` | Enclose the maximizing roots by rational bisection and decide the original inequalities on both sides of each reported decimal. Both endpoints in the archive have denominator $10^{10}$. |
| `weighted_check` | Enumerate 729 outcomes of two pools of three independent draws from $(1/2,1/3,1/6)$. Compare 25 second moments and test the variance and conditional means. |
| `extension_check` | Test the heavy extension bound on all 256 binary tables with three binary indices at four cutoffs. |
| `costs` | Check 69,564 prescriptions in the joining argument and 859,692 in substitution, up to 64 queries. Prescriptions indistinguishable by the counts in each role are tested once. |
| `sparse_translates` | Test the two-block example at four primes. The ninth power of the ratio of a translate probability $1/P$ to the desired $(2P)^{-10/9}$ is $1024P$. |
| `power_check` | Check nilpotent block averages and 54 exact long-power representations on nonnormal matrices with repeated eigenvalues. |
| `mixed_check` | Evaluate the opposite-target attack by sampling all pairs of words with opposite targets under biased priors and summing over all subsets of addresses. Test a pure parity and a function with lower terms. |
| `letter_check` | Count 11,664 choices of input, masks and replacements for a ternary decoder. Check that the top interaction vanishes in the difference of the two predictions after scaling. |
| `flip_check` | Enumerate the 128 assignments of the seven used bits, both three-read trees and all 220 three-subsets of twelve positions. Check the law of the flip times, every cubic Fourier coefficient after sign adjustment, and the predicted mean after attack. |

The examples check finite identities used in the argument. They cannot establish asymptotic bounds. See the [paper](../../preprints/Local-correction-at-every-query-count-December-17-2026/main.pdf), [calculator](../../docs/uniform.md) and [formal proof map](../../lean/README.md#local-correction-at-every-query-count).
