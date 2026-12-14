# [Verification and priority for the theory papers](main.pdf)

**Author** · Mark Marosi

**Date** · December 14, 2026

**Status** · Technical supplement · v1.0

AI assistance is described in the [collection notes](../../README.md#research-notes).

## Citation

```bibtex
@misc{Marosi2026Verification,
  author = {Marosi, Mark},
  title = {{Verification and priority for the theory papers}},
  howpublished = {Parity Methods, technical supplement},
  year = {2026},
  note = {Version 1.0},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Verification-and-priority-for-the-theory-papers-December-14-2026/main.pdf}
}
```

## Verification

See the [reproduction guide](../../docs/reproduction.md) for dependencies. Use the [repository root](../../README.md) as the working directory. The record covers two full papers, a short extract and two companion papers. Run `make theory-test` for finite checks and `make theory-replay` for the counting and companion data. The [benchmark guide](../../benchmarks/deletion/README.md) explains the scope of the exact comparisons.

## Build

The [LaTeX source](build/main.tex) and its inputs are self-contained. Run pdfLaTeX twice from the source directory.

```sh
cd build
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The output is `build/main.pdf`. The [manuscript map](../../CONTENTS.md) lists the related preprints.
