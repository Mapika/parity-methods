# Finite checks for nonlinear local correction

[Paper](../../preprints/Superpolynomial-lower-bounds-for-nonlinear-three-query-local-correction-December-17-2026/main.pdf#page=14) · [Input format](../../docs/testing.md) · [Results](reference/checks.json)

Run from the root with Python 3.10 or later and NumPy.

```sh
make testing-test testing-replay
```

The eight [test cases](test_testing.py) exercise the six-position example, a nonlinear code with a rare third query, an adaptive choice between two distinct pairs, redundant reads, exact weights, malformed trees and invalid parameters, and complex matrix identities. In the first example, both groups meet the absolute error estimate with equality at every tested depth.

[The replay](replay.py) visits all decision trees on a three-address menu with no repeated read along a path. Each internal node may choose any remaining address. Every leaf may return either sign. Across the 16,430 resulting trees it compares the polynomial expansion to actual answers on all eight inputs, then independently computes the cubic coefficient from the truth table.

| Absolute coefficient | Trees |
|---:|---:|
| 0 | 5,894 |
| 1/4 | 7,680 |
| 1/2 | 2,448 |
| 3/4 | 384 |
| 1 | 24 |

The [three finite decoders](cases.py) have exact rational reports. The nonlinear example has four words of length 384. Its address load is at most $1/64$. Over the uniform cube the third query reaches a fixed address on half the inputs. On clean words its largest probability is only $1/128$.

[Matrix diagnostics](matrices.py) use NumPy and a fixed seed. They compare complex inner products from a distinguished first position and from the average over all positions. The Gram and trace norm identities use independently formed rectangular matrices. The recursive split enumerates all binary label assignments at two or four positions, checks every child is a test within numerical tolerance, and checks conservation of the total expected reference cost. For the small dense random tests the loss bound can exceed the initial acceptance. The additional rare-event example uses 128 orthogonal states, uniform independent labels and a complex effect on the span of the two states drawn. By permutation symmetry it suffices to hold the first label at zero and enumerate the second. This covers $128^2$ pairs. The loss is strictly positive and the upper bound is below the initial acceptance. The reference file records the number of cases that passed. These checks use floating point and do not establish the general inequalities.

To replace the local reference after deliberately changing the cases, run `python3 -m benchmarks.testing.replay --write`. The ordinary replay leaves it unchanged.
