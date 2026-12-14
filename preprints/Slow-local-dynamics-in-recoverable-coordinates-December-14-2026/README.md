# [Slow local dynamics in recoverable coordinates](main.pdf)

**Author** · Mark Marosi

**Date** · December 14, 2026

**Status** · Companion paper · v1.0

AI assistance is described in the [collection notes](../../README.md#research-notes).

## Citation

```bibtex
@misc{Marosi2026HiddenParities,
  author = {Marosi, Mark},
  title = {{Slow local dynamics in recoverable coordinates}},
  howpublished = {Parity Methods, companion paper},
  year = {2026},
  note = {Version 1.0},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Slow-local-dynamics-in-recoverable-coordinates-December-14-2026/main.pdf}
}
```

## Verification

See the [reproduction guide](../../docs/reproduction.md) for dependencies. Use the [repository root](../../README.md) as the working directory. Run `make theory-test` for the [finite constants](../../src/constant_checks.py). Run `make companion-test` for [dense recovery](../../src/recover.py) and [sparse recovery](../../src/sparse.py). The simulations test recognition of the encoded factors.

## Build

The [LaTeX source](build/main.tex) and its inputs are self-contained. Run pdfLaTeX twice from the source directory.

```sh
cd build
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The output is `build/main.pdf`. The [manuscript map](../../CONTENTS.md) lists the related preprints.
