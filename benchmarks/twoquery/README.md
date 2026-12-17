# Finite checks for two-query recovery

[Manuscript](../../preprints/Two-query-local-decoding-and-correction-over-arbitrary-alphabets-December-17-2026/main.pdf) · [Worked example](../../docs/twoquery.md) · [Replay](replay.py) · [Tests](test_twoquery.py) · [Lean coverage](../../lean/README.md#two-query-local-decoding-and-correction-over-arbitrary-alphabets)

Run from the repository root with Python 3.12 and assertions enabled. These commands use the standard library.

```sh
make twoquery-test
make twoquery-replay
python3 -m src.twoquery.walk examples/marked-walk.json
python3 -m src.twoquery.private 8
```

| Check | Coverage and expected result |
|---|---|
| Default patterns | All 432 adaptive binary trees on three addresses, eight words and eight sets of overwritten addresses. All 27,648 simulations agree, including 4,608 repeated reads of a defaulted address. |
| Deleting palette entries | 1,152 comparisons of an online matching with exhaustive search for a maximum matching, capped at two. |
| Figure | All 2,046 nonempty strings through ten steps on the four-address schedule. At length ten, up to 256 agree on the endpoint and 128 agree on both the endpoint and first move. All complete records are unique. |
| Hypothetical paths | 128 seeded six-step graphs, including inactive addresses, multiple labels, repeated edges and unrealized replies. Direct enumeration checks 3,072 start and time combinations against the dynamic program. All 8,641 legal walks round-trip, including 5,981 with more than one segment. |
| Budget transport | 16,527 half-density configurations on grids of one to six cells. Each output density lies under its reference interval, loses at most half the new deficit and meets the joint entropy charge. |
| Private answers | All 331,376 database, target and seed combinations for the punctured binary protocol with two through eight records. Each query marginal is uniform on its support. |
| Private walks | 777,240 initial queries, alias tapes and move strings. All 43,675 nonsingleton suffix classes satisfy the pairwise cost and class-average bounds. |

The marked-walk replay uses rational arithmetic. The density test scales input mass by two and output mass by four. The retrieval test uses integer costs and noninvertible partner tables on query names, with aliases weighted 3, 2 and 1. It checks the parity-conditioned length sum on each side.

The checks establish finite identities and test the implementation. They do not prove the asymptotic bounds. The [plot script](../../src/twoquery/plot.py) enumerates its own data. Run `make figures` with the repository's plotting dependencies to rebuild the vector PDF, editable SVG and 400 dpi PNG.
