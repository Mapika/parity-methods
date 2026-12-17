# Bounds for odd-query correction

[Paper](../preprints/Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/main.pdf) · [Python calculator](../src/odd/bounds.py) · [Exact examples](../benchmarks/odd/README.md) · [Formal scope](../lean/README.md#odd-query-correction)

The [paper](../preprints/Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/README.md) gives dimension bounds in three settings. The command-line calculator uses the **finite-field linear** theorem, with the sharper estimates of Section 4.3. It also computes a lower bound on ordinary error using just two codewords.

## Calculate a bound

Run in the repository root with Python 3.10 or later. No third-party packages are needed for the calculations.

```sh
python3 -m src.odd.bounds 1000000 2 5 100000
```

Arguments, in order, are the block length $n$, field order $q$, odd query limit $r\ge3$ and number $a$ of adversarial substitutions, with $1\le a<n$. The caller supplies a prime power for $q$. The program does not test that field hypothesis. For the dimension and radius bounds, every target must be recoverable on every admissible received word with probability strictly above $1/q$. The code must be linear over this field. The algorithm may be adaptive.

The example gives a binary linear code of length one million at most **209,314 message bits** and a dual covering radius of at most **204,344**. The first number bounds dimension in field symbols. The second bounds how many codeword coordinates suffice to express any linear form in the message. These are upper bounds for all eligible codes. No particular code or decoder is supplied.

## Replay a witness

Each nontrivial result includes a starting number of summands, a pool length and a number of rounds. These are sufficient to recompute the inequality. The best radius and dimension in a finite search can occur at different parameters.

```sh
python3 -m src.odd.bounds 1000000 2 5 100000 --replay 3122 9366 8
python3 -m src.odd.bounds 1000000 2 5 100000 --replay 4162 12488 3
```

The first command verifies the dimension bound above. The second verifies the radius bound. The [witness table](../benchmarks/odd/witnesses.json) contains more examples. A null witness means that the elementary distance bound sufficed. Small codes can have better elementary bounds. The grid search makes no optimality claim.

The calculation tracks squared discrepancy from a sum of uniform column labels and accumulates upper bounds on entropy increments. It uses exact integer and rational operations, rounding upper bounds up and lower bounds down. In particular it uses integer powers to compare binary logarithms with multiples of $1/128$. Section 4.3 proves the recurrence. The [Lean theorem](../lean/FourierInference/TupleTheorem.lean) checks the more conservative general bound of Sections 4.1 and 4.2, which uses independent pools.

## What success is possible?

For any code with at least two words and $r\le n$, the command prints `two_word_error_floor` as a fraction. It is the majority error in a sample without replacement from an urn with $a$ corrupted positions, capped at $1/2$ once the balls intersect. It is a necessary lower bound on worst-case error. Binary repetition attains it for $a\le n/2$. This calculation allows nonlinear codes.

The function `threshold(r)` encloses the *sufficient error threshold* for the nonlinear code-size theorem in an interval of rational numbers. The blue curve below shows one minus this threshold. The red curve uses the two-word converse, at a different fixed radius from the right panel.

![Success thresholds at 45% corruption and finite linear rates at 10% corruption.](odd.png)

At five queries the nonlinear bound requires approximately 67.36% success. At seven queries it requires approximately 63.51%. These thresholds describe the scope of the proof. Codes with a smaller probability of success may still be subject to other bounds.

## More on the proof

The finite-field scheme lists nonzero scalar multiples of columns. For infinite fields the [scaled repair argument](../preprints/Odd-query-local-correction-over-arbitrary-alphabets-December-17-2026/main.pdf#page=10) uses a few scales at a time and corrects for selection bias in an insertion. The coefficient set can vary from one code to another. At fixed size and smoothness this gives near-exponential length in characteristic zero for three queries. The constants for this result are asymptotic. The calculator makes no predictions for arbitrary real decoders.
