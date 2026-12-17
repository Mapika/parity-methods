# Recovering a walk from a few recorded moves

[Paper](../preprints/Two-query-local-decoding-and-correction-over-arbitrary-alphabets-December-17-2026/main.pdf#page=8) · [Walk decoder](../src/twoquery/walk.py) · [Demonstration input](../examples/marked-walk.json) · [Reproduction](../benchmarks/twoquery/README.md)

Consider a square with addresses 0 to 3. At step one we may flip the low bit of the address. At steps two and three we may flip its high bit. Write 1 for crossing the available edge and 0 for staying.

![Two merging paths, and sizes of the largest groups of indistinguishable paths.](twoquery.png)

| Move string | Addresses visited | First move | Endpoint | Bit at step 3 |
|---|---|---|---|---|
| 101 | 0 → 1 → 1 → 3 | 1 | 3 | 1 |
| 110 | 0 → 1 → 3 → 3 | 1 | 3 | 0 |

Even knowing the first move and the endpoint leaves a choice. The two paths meet at step three. At that step a single extra bit distinguishes them.

```sh
python3 -m src.twoquery.walk examples/marked-walk.json
```

The result contains the route, exact reference probabilities, marked times, records and decoded bits. In this example the only marked time is 3. Changing the input bits to `[1, 1, 0]` changes the stored bit from 1 to 0. The decoder uses the records, the matching sequence, the actual answers and the initial address. It has no access to the original move string.

## What makes a time worth recording?

A possible state is an address and a symbol. At each step the reference walk gives weight $R$ to staying and one to each incident edge of the announced label. Both the possible replies and parallel edges matter. A true move uses an edge of a matching at the actual answers.

For a fixed start, collect the states reachable by a hypothetical prefix of probability greater than $1/L$. The prefix probabilities sum to at most one, so there are fewer than $L$ states. Mark the next time if the newly announced label joins two states in this set. A state may contain a reply that never occurs on the true word.

Read a record backwards. At an unmarked step there is at most one possible short predecessor. Otherwise that step would have been marked. At a marked step the stored bit chooses the predecessor. The first move is recorded because the initial symbol could have been outside the earlier palettes. A record closes when its reference probability first reaches or drops below $1/L$, or at the last observation.

This experiment exhibits **unique reconstruction**. The square has a deterministic schedule, so it does not illustrate the rarity of marks under a random label. The entropy estimate in the paper needs that additional probability bound.

## File format

- `answers` lists the actual reply at each zero-based address. Replies, addresses and labels are integers.
- `weight` sets $R$, a positive integer in this implementation. `limit` sets the integer $L\ge2$. The proof uses $L=2^{S/4}$.
- `start` is the initial address and `bits` gives one binary decision per observation. An unmatched address must stay.
- Each entry of `steps` gives a `label`, a list of `edges` and a `matching`. The entry `[i, a, j, b, z]` joins states `(i, a)` and `(j, b)` with label `z`. Parallel edges count separately. A matched pair `[i, j]` must appear with the current label at the actual answers.
- Observation numbers are one-based. A first-move field of zero means the entire segment stays. The demonstration prints just the marked bits. The proof pads them to a fixed allowance, using raw strings on exceptional inputs.

## A private retrieval example

```sh
python3 -m src.twoquery.private 8
```

For eight independent uniform bits this protocol uses 127 possible queries at each server. A query is a subset, represented as a binary mask. The reply is the parity of that subset of the database. Start with all masks, then remove masks 0 and 1. A first query is uniform over the remaining even subsets. Toggle the requested bit to obtain the odd query, unless this would hit a deleted mask. In that case toggle the low bit instead. The odd query is then the requested singleton. For every target the pairing is a bijection, so the marginals are uniform and independent of the target.

The protocol has repeated pairs with different target labels. The [replay](../benchmarks/twoquery/replay.py) also splits each query into three names with probabilities in the ratio 3 to 2 to 1. This gives many actual collisions of paths with different histories. The exact proof bounds their total effect on entropy.
