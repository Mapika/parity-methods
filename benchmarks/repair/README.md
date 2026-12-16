# Replaying the repair constructions

[Paper](../../preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf) · [Calculator](../../docs/repair.md) · [Reference records](reference/packings.json)

Run these commands at the repository root with Python 3.12. They require no third-party packages.

```sh
make repair-test
make repair-replay
```

The [tests](test_repair.py) cover both algorithms, every target at length 64, two polynomial bases in each of two fields, all 70 choices of four distinct satellite labels over eight elements, and sampled queries in lengths up to $2^{969}$. The small cases compare the rank of the full line constraints with the complementary rank of the constant, coordinates and pairwise products. The tests enumerate weight-four checks through zero from XORs of generator columns. They also recompute every low-degree scalar character collision for binary dimensions 7 through 36.

The [dimension checks](dimension.py) reproduce the finite length sieve and the small unitary bounds. The catalogue tests compare the fixed-geometry formula with a direct enumeration of admissible spacings through binary dimension 26. The [finite witnesses](finite.py) verify the punctured, projected product, quadric, exceptional and Ree constructions. They check 349,499 quadric helpers and reproduce the three case counts in the exceptional upper bound. The exceptional calculation also compares the known six-variable representative with the trace formula by its polar coefficients.

[Replay](replay.py) visits 610,922 repairs in 20 packings at lengths up to 1,048,576, making 2,026,672 inverse queries. It checks every helper once as either used or unused. The general construction covers 14 parameter pairs. A second construction at $g=3$ covers dimensions one through six using the finite templates from the formal proof.

[The independent checks](independent.py) multiply polynomials by convolution and long division. For each quadruple they check distinct labels, zero XOR and the two-column minors for membership in a field line. For a five-helper row they reconstruct the pivot from the first two helpers and the target. Capacity is tracked separately for each target.

To obtain a fresh record on standard output, run `python3 benchmarks/repair/replay.py --print`. Each SHA-256 digest covers the rows in repair-index order. Encode one length byte followed by the helper labels as unsigned four-byte little-endian integers. Target, dimension, polynomial, algorithm and counts are separate fields in the JSON record.
