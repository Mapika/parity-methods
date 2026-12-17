# Odd-query checks

[Paper](../../preprints/Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/main.pdf) · [Reader's guide](../../docs/odd.md) · [Calculator](../../src/odd/bounds.py)

The arithmetic checks use Python 3.10 or later and its standard library.

```sh
make odd-test odd-replay
```

The [unit tests](test_odd.py) check threshold intervals, the urn comparison, shift estimates, ternary trees, the linear certificates and the input restrictions. The [replay](replay.py) repeats the deterministic witness search and verifies each witness in [witnesses.json](witnesses.json). It runs these additional exact calculations in [cases.py](cases.py).

| Calculation | Size | What is compared |
|---|---:|---|
| Ordered products | 157,353 | Enumerated mixed moments against the independent-pool kernel, with repeated entries |
| Conditional insertion | 6,561 | Accepted masses before and after the seed-dependent correction |
| Ternary adaptive trees | 49,572 paths | Direct prediction and the sum of the terms with one recursive factor |
| Repetition walks | 1,956 comparisons | Actual squared shift divergence against the single-pool bound |
| Urn decisions | 203 | Likelihood overlap from all observable patterns against majority error |
| Degree-one grids | 8,120 | Every allowed one- and two-dimensional sampler choice against the linear identity and injectivity |

The insertion example gives pre-correction probabilities $725/729,728/729,1$. Conditioning directly on that event changes the seed law. The retention weights in Lemma 11 restore exactly the original proportions. The grid calculation uses the restricted sampler in Section 7.3 of the paper. These are finite checks of specific identities.

To regenerate the figure alone, install the packages from [requirements.txt](../../requirements.txt), then run

```sh
mkdir -p build/figures
(cd build/figures && python3 ../../src/odd/plot.py)
```

The [plot script](../../src/odd/plot.py) computes every plotted point from the same formulas. The vector PDF, editable SVG and PNG are written to `build/figures/`.
