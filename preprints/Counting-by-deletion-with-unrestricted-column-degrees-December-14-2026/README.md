# [Counting by deletion with unrestricted column degrees](main.pdf)

**Author** · Mark Marosi

**Date** · December 14, 2026

**Status** · Full paper · v1.0

AI assistance is described in the [collection notes](../../README.md#research-notes).

## Citation

```bibtex
@misc{Marosi2026CountingByDeletion,
  author = {Marosi, Mark},
  title = {{Counting by deletion with unrestricted column degrees}},
  howpublished = {Parity Methods, full paper},
  year = {2026},
  note = {Version 1.0},
  url = {https://github.com/Mapika/parity-methods/blob/main/preprints/Counting-by-deletion-with-unrestricted-column-degrees-December-14-2026/main.pdf}
}
```

## Verification

See the [reproduction guide](../../docs/reproduction.md) for dependencies. Use the [repository root](../../README.md) as the working directory. Run `make deletion-test` for the small counting controls and `make deletion-replay` to regenerate the seven full-size certificates. The [benchmark guide](../../benchmarks/deletion/README.md) describes the two families, input format and timings. The [active-row recursion](../../src/deletion/active.cpp) uses GMP integers. See [finite_checks.py](../../src/finite_checks.py) for the group calculation.

## Build

The [LaTeX source](build/main.tex) and its inputs are self-contained. Run pdfLaTeX twice from the source directory.

```sh
cd build
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The output is `build/main.pdf`. The [manuscript map](../../CONTENTS.md) lists the related preprints.
