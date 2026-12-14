# Reproducing Parity Methods

[Manuscripts](../CONTENTS.md) · [Counting benchmark](../benchmarks/deletion/README.md) · [Companion tables](../data/reference) · [Figures](figures.pdf)

Run commands from the repository root on Linux. Use CPython 3.12 with assertions enabled, GNU Make, a C++17 compiler and the GMP C++ development libraries. The archived runs used GCC 14.2. The Makefile limits BLAS and OpenMP to one thread. Use the [pinned packages](../requirements.txt) to reproduce the plots and floating-point checks.

```sh
python -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
make test
```

The checks use stored data and locally generated instances. They need no network access after installation. All run outputs go under `build/` unless you explicitly run `make sync-figures`.

## Exact checks

`make test` and `make theory-test` run the same checks.

| Target or file | Comparison |
|---|---|
| `make deletion-test` | 90 irregular signed binary systems and seven small asymmetric instances against enumeration, 96 additional integer or cyclic checks and 60 tests of geometric weights. |
| [finite_checks.py](../src/finite_checks.py) | A compact-group example on $S_3\times S_3$, 1,458 pinned Walsh norms and all 7,776 five-step schedules in the two-bit fair-coin example. |
| [constant_checks.py](../src/constant_checks.py) | Rational enclosures for the Pauli branching estimates, expansion probability and sparse and dense mixing bounds. |

## Full-size and numerical replays

`make theory-replay` runs both of the following targets. Run them separately to measure elapsed time without competition from another target.

**`make deletion-replay`** rebuilds the seven inputs using their seeds. The [replay script](../benchmarks/deletion/replay.py) checks their hashes and incidence structure, calls the [active-row recursion](../src/deletion/active.cpp) and compares all eight integer coefficients and the exact rational truncation intervals with the [archive](../benchmarks/deletion/reference). The timing table goes to standard output. The original measurements include a separate comparison with the [inverse recursion](../src/deletion/inverse.cpp). Use `make deletion-measure` to regenerate those measurements in `build/deletion/output/`. The [benchmark guide](../benchmarks/deletion/README.md) describes the input format, timing conventions and limits of each certificate.

**`make companion-test`** executes six programs in `build/companions/` and [compares](../src/compare_companions.py) eleven reference tables. It skips runtime columns. The tolerances are $10^{-8}$ relative and $10^{-10}$ absolute. These are numerical regression checks. Mathematical exactness of the samplers assumes ideal arithmetic and exact random draws.

| Program | Output or check |
|---|---|
| [rankmix.py](../src/rankmix.py) | Exhausts 20,736 length-four schedules. Computes transition matrices and mixing estimates in `rank.csv`. |
| [sample.py](../src/sample.py) | Compares two samplers with an enumerated six-bit law. Run `make demo` for this check alone. |
| [recover.py](../src/recover.py) and [sparse.py](../src/sparse.py) | Record basis reconstruction in `gl_recovery.csv` and `sparse_recovery.csv`. The sparse simulations reach $N=1024$. The stated sparse mixing theorem begins at $N=4{,}000{,}000$. |
| [qtests.py](../src/qtests.py) | Rebuilds `quantum_dense.csv`, `quantum_mc.csv`, `quantum_ordered.csv` and `quantum_zeros.csv`. |
| [stress.py](../src/stress.py) | Rebuilds `twist.csv`, `uniform_zeros.csv`, `bias.csv` and `bias_limit.csv`. |

## Papers and figures

Install TeX Live with pdfLaTeX, Latin Modern, AMS fonts, microtype, mathtools, booktabs, caption, hyperref, fancyhdr and preview. Use Liberation Sans for the plots. The [plot style](../src/figure_style.py) selects Arial or DejaVu Sans when Liberation Sans is unavailable. Fonts and TeX versions can change the layout and PDF bytes.

```sh
make papers gallery
make figures
```

- `make papers` compiles the six manuscripts and [overview](../overview.tex) twice. Rebuilt PDFs go to `build/papers/`. Each paper also builds independently with two pdfLaTeX passes from its own `build/` directory.
- `make gallery` extracts the five figure inputs and their captions from the checked-in papers. Output goes to `build/figures/gallery.pdf`.
- `make figures` regenerates the [sharpness data](../data/reference/sharp.csv) and produces a vector PDF, editable SVG and 400 dpi PNG for each figure. The [threshold script](../src/threshold.py) computes explicit zeros. The [remaining plots](../src/figs.py) use the reference tables and seeded constructions.
- `make sync-figures` explicitly replaces the five PDF inputs in the source directories. To typeset the new artwork, run `make papers gallery` afterward.

The counting sensitivity plot uses the analytical tail bound $m(sq)^9/(9(1-sq))$ with multiplier $1\le s\le16$. The pairs $(m,q)$ are $(163850,0.048)$ and $(49161,0.060)$. The bias plot truncates after 80 nonconstant Taylor coefficients. The recovery plots time basis recognition. Error bars for the quantum estimates represent one estimated standard error.
