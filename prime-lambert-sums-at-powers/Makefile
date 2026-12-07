PAPER := prime-lambert-sums-at-powers
BUILD ?= .build
PYTHON ?= python3
export SOURCE_DATE_EPOCH := 1795910400
export FORCE_SOURCE_DATE := 1
export TZ := UTC

.PHONY: all check
all: output/pdf/$(PAPER).pdf

output/pdf/$(PAPER).pdf: paper/$(PAPER).tex Makefile
	mkdir -p "$(BUILD)" output/pdf
	pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$(BUILD)" "$<"
	pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$(BUILD)" "$<"
	cp "$(BUILD)/$(PAPER).pdf" "$@"

check:
	$(PYTHON) -B checks/check_signed_tails.py
	$(PYTHON) -B checks/check_prime_periodic_masks.py
	$(PYTHON) -B checks/check_prime_weights.py
