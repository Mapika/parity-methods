.DELETE_ON_ERROR:

PYTHON ?= python
PDFLATEX ?= pdflatex
export MPLBACKEND := Agg
export OPENBLAS_NUM_THREADS := 1
export MKL_NUM_THREADS := 1
export OMP_NUM_THREADS := 1

PREPRINTS := $(notdir $(wildcard preprints/*))
PDFS := $(addprefix build/papers/,$(addsuffix .pdf,$(PREPRINTS)))
export PYTHONDONTWRITEBYTECODE := 1

# Fast finite checks. The larger numerical runs have their own replay targets.
.PHONY: test demo figures sync-figures gallery papers overview
test: theory-test

demo:
	$(PYTHON) src/sample.py

figures:
	mkdir -p build/figures
	cp data/reference/*.csv build/figures/
	cd build/figures && $(PYTHON) ../../src/threshold.py && $(PYTHON) ../../src/figs.py
	cd build/figures && $(PYTHON) ../../src/transition/plot.py
	cd build/figures && $(PYTHON) ../../src/repair/plot.py
	cd build/figures && $(PYTHON) ../../src/entropy/plot.py
	cd build/figures && $(PYTHON) ../../src/testing/plot.py
	cd build/figures && $(PYTHON) ../../src/odd/plot.py
	cd build/figures && $(PYTHON) ../../src/uniform/plot.py
	cd build/figures && $(PYTHON) ../../src/spreads/plot.py
	cd build/figures && $(PYTHON) ../../src/twoquery/plot.py

# Keep regenerated artwork separate until it is explicitly selected for the papers.
sync-figures: figures
	set -e; for target in preprints/*/build/figures/*.pdf; do \
		cp "build/figures/$$(basename "$$target")" "$$target"; \
	done

gallery:
	$(PYTHON) src/gallery.py
	$(PDFLATEX) -halt-on-error -file-line-error -interaction=nonstopmode \
		-output-directory=build/figures build/figures/gallery.tex \
		> build/figures/gallery.txt || { tail -n 25 build/figures/gallery.txt; exit 1; }

papers: $(PDFS) overview

# A separate directory per paper isolates auxiliary files in parallel builds.
define compile_pdf
	mkdir -p "$(abspath $(@:.pdf=))"
	cd "$(1)" && for pass in 1 2; do \
		$(PDFLATEX) -halt-on-error -file-line-error -interaction=nonstopmode \
			-output-directory="$(abspath $(@:.pdf=))" $(2).tex \
			> "$(abspath $(@:.pdf=))/compile.txt" || \
			{ tail -n 25 "$(abspath $(@:.pdf=))/compile.txt"; exit 1; }; \
	done
	cp "$(@:.pdf=)/$(2).pdf" "$@"
endef

.SECONDEXPANSION:
build/papers/%.pdf: preprints/%/build/main.tex $$(wildcard preprints/$$*/build/*.tex preprints/$$*/build/sections/*.tex preprints/$$*/build/figures/*.pdf)
	$(call compile_pdf,preprints/$*/build,main)

overview: build/papers/overview.pdf
build/papers/overview.pdf: overview.tex
	$(call compile_pdf,.,overview)

# Exact coefficient checks and full-size replays use separate scratch directories.
DELETION_FLAGS ?= -O3 -march=native -Wall -Wextra -std=c++17
DELETION := ../../benchmarks/deletion
build/deletion/%: src/deletion/%.cpp
	mkdir -p build/deletion
	$(CXX) $(DELETION_FLAGS) -o "$@" "$<" -lgmpxx -lgmp

.PHONY: theory-test deletion-test deletion-replay deletion-measure companion-test theory-replay
theory-test: deletion-test certificate-test sampling-test transition-test repair-test entropy-test testing-test odd-test uniform-test spreads-test twoquery-test
	$(PYTHON) src/finite_checks.py
	$(PYTHON) src/constant_checks.py

deletion-test: build/deletion/active build/deletion/inverse
	cd build/deletion && $(PYTHON) $(DELETION)/cases.py check
	cd build/deletion && $(PYTHON) $(DELETION)/cubic.py check
	cd build/deletion && $(PYTHON) $(DELETION)/alphabet.py
	cd build/deletion && $(PYTHON) $(DELETION)/box.py

deletion-replay: build/deletion/active
	cd build/deletion && $(PYTHON) $(DELETION)/replay.py

deletion-measure: build/deletion/active build/deletion/inverse
	cd build/deletion && $(PYTHON) $(DELETION)/cases.py run && $(PYTHON) $(DELETION)/cubic.py run

companion-test:
	mkdir -p build/companions
	cd build/companions && for program in rankmix sample recover sparse stress qtests; do \
		$(PYTHON) ../../src/$$program.py || exit 1; \
	done
	$(PYTHON) src/compare_companions.py

theory-replay: deletion-replay companion-test certificate-replay sampling-replay transition-replay repair-replay entropy-replay testing-replay odd-replay uniform-replay spreads-replay twoquery-replay

# Checks for local correction.
.PHONY: twoquery-test twoquery-replay
twoquery-test:
	$(PYTHON) -m unittest -v benchmarks.twoquery.test_twoquery

twoquery-replay:
	$(PYTHON) -m benchmarks.twoquery.replay

.PHONY: spreads-test spreads-replay
spreads-test:
	$(PYTHON) -m unittest -v benchmarks.spreads.test_spreads

spreads-replay:
	$(PYTHON) -m benchmarks.spreads.replay

.PHONY: uniform-test uniform-replay
uniform-test:
	$(PYTHON) -m unittest -v benchmarks.uniform.test_uniform

uniform-replay:
	$(PYTHON) -m benchmarks.uniform.replay

.PHONY: odd-test odd-replay
odd-test:
	$(PYTHON) -m unittest -v benchmarks.odd.test_odd

odd-replay:
	$(PYTHON) -m benchmarks.odd.replay

.PHONY: testing-test testing-replay
testing-test:
	$(PYTHON) -m unittest -v benchmarks.testing.test_testing

testing-replay:
	$(PYTHON) -m benchmarks.testing.replay

.PHONY: entropy-test entropy-replay
entropy-test:
	$(PYTHON) benchmarks/entropy/test_entropy.py
	$(PYTHON) benchmarks/entropy/transfer.py

entropy-replay:
	$(PYTHON) benchmarks/entropy/incidence.py
	$(PYTHON) benchmarks/entropy/replay.py

.PHONY: repair-test repair-replay
repair-test:
	$(PYTHON) benchmarks/repair/test_repair.py
	$(PYTHON) benchmarks/repair/finite.py

repair-replay:
	$(PYTHON) benchmarks/repair/replay.py

# Standard-library checks for imaginary activities and the nearest zero.
.PHONY: transition-test transition-replay
transition-test:
	$(PYTHON) benchmarks/transition/test_transition.py
	$(PYTHON) benchmarks/transition/trees.py
	$(PYTHON) benchmarks/transition/forests.py

transition-replay:
	$(PYTHON) benchmarks/transition/nearest.py
	$(PYTHON) benchmarks/transition/replay.py

# All sampling commands use Python's standard library.
.PHONY: sampling-test sampling-replay
sampling-test:
	$(PYTHON) benchmarks/deletion/test_randomized.py
	$(PYTHON) benchmarks/deletion/boundary.py
	$(PYTHON) benchmarks/deletion/test_fields.py
	$(PYTHON) benchmarks/deletion/fields.py

sampling-replay:
	$(PYTHON) benchmarks/deletion/boundary.py --replay
	$(PYTHON) benchmarks/deletion/fields.py --replay

# Independent from the C++ and Python toolchains. Fetch only imported mathlib modules.
.PHONY: lean-cache lean-test lean-replay lean-example
lean-cache:
	cd lean && lake exe cache get $$(sed -n 's/^public import \(Mathlib\..*\)/\1/p' FourierInference/*.lean | sort -u)

lean-test:
	cd lean && lake build && lake env lean -DwarningAsError=true Audit.lean

# Kernel workers each load a large mathlib environment.
lean-replay: export LEAN_NUM_THREADS ?= 2
lean-replay: lean-test
	cd lean && lake env leanchecker -v FourierInference

# The direct proof re-enumerates the input inside the kernel. Use small examples.
lean-example: lean-test
	mkdir -p build
	$(PYTHON) src/deletion/certify.py "$(INPUT)" $(CERTIFY_FLAGS) --lean > build/CheckedInput.lean
	cd lean && lake env lean -DwarningAsError=true ../build/CheckedInput.lean

INPUT ?= examples/parity.json
CERTIFY_FLAGS ?=
.PHONY: certify certificate-test certificate-replay
certify:
	$(PYTHON) src/deletion/certify.py "$(INPUT)" $(CERTIFY_FLAGS)

certificate-test: build/deletion/active
	$(PYTHON) benchmarks/deletion/test_certify.py
	$(PYTHON) benchmarks/deletion/affine.py
	$(PYTHON) benchmarks/deletion/comparison.py
	$(PYTHON) benchmarks/deletion/bounds.py

certificate-replay: build/deletion/active
	$(PYTHON) benchmarks/deletion/affine.py --replay
	$(PYTHON) benchmarks/deletion/comparison.py --replay
