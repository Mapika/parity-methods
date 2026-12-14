# [Fast parity sampling and the limits of structured distributional approximation](main.pdf)

**Author** · Mark Marosi

**Date** · December 14, 2026

**Status** · Full paper · v1.0

AI assistance is described in the [collection notes](../../README.md#research-notes).

## Citation

```bibtex
@misc{Marosi2026FastParitySampling,
  author = {Marosi, Mark},
  title = {{Fast parity sampling and the limits of structured distributional approximation}},
  howpublished = {Parity Methods, full paper},
  year = {2026},
  note = {Version 1.0},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Fast-parity-sampling-and-the-limits-of-structured-distributional-approximation-December-14-2026/main.pdf}
}
```

## Verification

See the [reproduction guide](../../docs/reproduction.md) for dependencies. Use the [repository root](../../README.md) as the working directory. Run `make theory-test` for exact pinning, fair-coin and row checks. Run `make companion-test` to reproduce the [rank comparisons](../../src/rankmix.py), [sampling tests](../../src/sample.py) and [biased-row checks](../../src/stress.py). The mixed-tree lower bound is asymptotic.

## Build

The [LaTeX source](build/main.tex) and its inputs are self-contained. Run pdfLaTeX twice from the source directory.

```sh
cd build
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The output is `build/main.pdf`. The [manuscript map](../../CONTENTS.md) lists the related preprints.
