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
theory-test: deletion-test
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

theory-replay: deletion-replay companion-test
