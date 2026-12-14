# [Time-ordered Pauli queries and anticommuting interactions](main.pdf)

**Author** · Mark Marosi

**Date** · December 14, 2026

**Status** · Companion paper · v1.0

AI assistance is described in the [collection notes](../../README.md#research-notes).

## Citation

```bibtex
@misc{Marosi2026PauliQueries,
  author = {Marosi, Mark},
  title = {{Time-ordered Pauli queries and anticommuting interactions}},
  howpublished = {Parity Methods, companion paper},
  year = {2026},
  note = {Version 1.0},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Time-ordered-Pauli-queries-and-anticommuting-interactions-December-14-2026/main.pdf}
}
```

## Verification

See the [reproduction guide](../../docs/reproduction.md) for dependencies. Use the [repository root](../../README.md) as the working directory. Run `make theory-test` for the [rational inequalities](../../src/constant_checks.py). Run `make companion-test` for [dense and stochastic queries](../../src/qtests.py) and [ordered insertions](../../src/stress.py).

## Build

The [LaTeX source](build/main.tex) and its inputs are self-contained. Run pdfLaTeX twice from the source directory.

```sh
cd build
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The output is `build/main.pdf`. The [manuscript map](../../CONTENTS.md) lists the related preprints.
