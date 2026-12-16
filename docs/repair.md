# Find a disjoint repair set

[Working paper](../preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf) · [Tests and archived counts](../benchmarks/repair/README.md) · [Lean proof map](../lean/README.md)

One bit is missing. In the 64-bit example below you can recover it from any one of 15 disjoint helper sets. No other bit is read by more than one of those sets. If all the sets must have at most three helpers, the largest number is nine.

## Look up a code or a class of bent functions

```sh
python3 -m src.repair.catalog length 64
python3 -m src.repair.catalog geometry 2 6
python3 -m src.repair.catalog bent 6 2
```

The first command gives every attainable parameter row at length 64 for the codes in the paper. Each row gives the length `m`, binary dimension `k`, number of shortest checks through a pair (`pair_count`), and the maximum number of disjoint repairs for one target with three helpers (`three`) and without a size restriction (`unrestricted`). A row can represent several inequivalent codes. An empty list means no code in the classification has that length.

The following two rows have identical length, dimension and pair count.

| Family | Length | Dimension | Pair count | Three helpers | Unrestricted |
|---|---:|---:|---:|---:|---:|
| Lines over eight elements | 64 | 10 | 3 | 9 | 15 |
| Exceptional trace | 64 | 10 | 3 | 18 | 19 |

The second command fixes the field degree $g=2$ and the dimension $d=6$ of the coordinate space. It lists all possible code dimensions at this geometry. The third counts extended affine classes of vectorial bent functions with doubly transitive codes on $2b=12$ input bits with $u=2$ output bits. The answer is four. The [orbit counter](../src/repair/catalog.py) enumerates binary subspaces and is intended for small parameters.

The [other constructions](../src/repair/other.py) provide explicit witnesses in the given coordinates. For example, `list(exceptional())` contains 18 triples followed by one five-set. The target is zero. The functions document which field, quadric or puncturing labels they accept.

```python
from src.repair.other import exceptional, ree

rows = list(exceptional())
assert [len(r) for r in rows] == [3] * 18 + [5]
assert len(set().union(*rows)) == 59
assert len(list(ree())) == 9
```

## Read and invert a repair

From the repository root with Python 3.12, run

```sh
python3 -m src.repair.spectrum -g 3 -d 2 -j 7 --index 5
python3 -m src.repair.spectrum -g 3 -d 2 -j 7 --helper 62
```

Both commands identify the same repair for target 7. The result gives two parity checks on the following rows.

| Row | Positions |
|---|---|
| First | 7, 33, 62, 24 |
| Second | 24, 6, 37, 59 |

The intermediate position 24 cancels. XOR the values at 33, 62, 6, 37 and 59 to recover the value at 7. You never need to read 24. If several positions are missing, use any helper set that avoids all the other missing positions.

The calculator takes a **field degree** $g$ and a **dimension** $d$. It uses the affine line geometry on $m=2^{gd}$ positions. A position is a packed vector of $d$ digits, each $g$ bits wide. The first coordinate occupies the low bits. The label of the missing bit, the helper labels and the repair index all start at zero.

- `--index` returns one set of helpers and the checks witnessing its validity.
- `--helper` finds the unique repair using that position. The result has `"index": null` for an unused point or the target.
- `--local` selects a separate optimal family of triples. The unrestricted family can sacrifice one triple to fit more repairs.
- `--counts` skips field construction. Use this for counts alone.
- `--modulus` takes the integer mask of a degree-$g$ irreducible binary polynomial, including the leading bit. The default is the smallest such integer. At $g=3$ this is `0b1011`, representing $X^3+X+1$. The modulus and orientation must agree with the code's labels.

## Use from Python

```python
from src.repair.spectrum import Field, Packing

p = Packing(Field(5), d=2, target=17)
assert (p.short, p.size) == (297, 323)
assert p.repair(322) == (176, 441, 689, 746, 323)
assert p.lookup(689) == 322
assert len(p.repair(296, local=True)) == 3

# One query with a position space of size 2^300.
large = Packing(Field(3), d=100, target=97)
i = large.size - 1
assert all(large.lookup(x) == i for x in large.repair(i))
```

[The field and partial spreads](../src/repair/binary.py), [projective directions](../src/repair/rays.py) and [small groups](../src/repair/packets.py) are indexed directly. Neither direction of the lookup has to list the code. With a supplied irreducible polynomial, the cost is polynomial in $gd$, the number of bits in a coordinate. Generating every repair still takes time proportional to the output at a minimum.

## Scope of the counts

Take binary functions on these positions whose restriction to every affine field line is affine over the binary field. This is the full lift in the paper. Each affine binary plane in such a line gives a weight-four parity check. The output recovers bits in this code and in every subcode. The maximum is certified for the full lift and for codes satisfying all the assumptions of [Theorem 5](../preprints/Doubly-transitive-binary-codes-of-dual-distance-four-December-16-2026/main.pdf#page=3). Without those assumptions additional dual checks can change the optimum. The program takes coordinates already in the specified geometry. It does not infer a field structure from an input matrix.

The integer count excludes reading the target itself. `fractional` is the optimum if repairs can instead be assigned fractional weights and each helper has capacity one. These are counts at one specified bit. Families chosen for different targets can share helpers. With adversarial value errors, a strict majority of correct disjoint repairs determines the bit, so up to $\lfloor(\nu-1)/2\rfloor$ wrong helpers can be tolerated across the family.

## Two constructions over eight elements

```sh
python3 src/repair/packing.py -d 4 -j 0 --index 1052
python3 -m src.repair.spectrum -g 3 -d 4 -j 0 --index 1052
```

Both packings have 1,053 repairs. The first uses finite templates in dimensions one through four and lifts one repair at a time. This is the construction checked in Lean. The second partitions the directions using the general theorem. The two orderings and individual helper sets can differ. Always invert with the same program and parameters that produced the family.
