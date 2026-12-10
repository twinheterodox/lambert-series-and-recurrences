PAPER := prime-products-by-class
BUILD ?= .build
PYTHON ?= python3
export SOURCE_DATE_EPOCH := 1796860800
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
	mkdir -p "$(BUILD)"
	$(PYTHON) -B checks/check_mixed_classes.py > "$(BUILD)/mixed-classes-results.json"
	diff -u checks/mixed-classes-results.json "$(BUILD)/mixed-classes-results.json"
	$(PYTHON) -B checks/check_proof.py
	$(PYTHON) -B checks/check_audit.py
