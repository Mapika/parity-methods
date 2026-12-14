# [A sharp degree-independent radius for Boolean partition functions](main.pdf)

**Author** · Mark Marosi

**Date** · December 14, 2026

**Status** · Expository note · v1.0

AI assistance is described in the [collection notes](../../README.md#research-notes).

## Citation

```bibtex
@misc{Marosi2026SharpRadius,
  author = {Marosi, Mark},
  title = {{A sharp degree-independent radius for Boolean partition functions}},
  howpublished = {Parity Methods, expository note},
  year = {2026},
  note = {Version 1.0},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/A-sharp-degree-independent-radius-for-Boolean-partition-functions-December-14-2026/main.pdf}
}
```

## Verification

See the [reproduction guide](../../docs/reproduction.md) for dependencies. Use the [repository root](../../README.md) as the working directory. This note extracts two results from [Counting by deletion](../Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/main.pdf). Run `make theory-test` for the finite checks. The [witness generator](../../src/threshold.py) and [uniform-activity tests](../../src/stress.py) illustrate sharpness.

## Build

The [LaTeX source](build/main.tex) and its inputs are self-contained. Run pdfLaTeX twice from the source directory.

```sh
cd build
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The output is `build/main.pdf`. The [manuscript map](../../CONTENTS.md) lists the related preprints.
