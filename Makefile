PAPER := odd-index-lambert-sums
BUILD ?= .build
PYTHON ?= python3
export SOURCE_DATE_EPOCH := 1796169600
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
	$(PYTHON) -B checks/check_mixed.py > "$(BUILD)/mixed.txt"
	diff -u checks/expected-mixed.txt "$(BUILD)/mixed.txt"
	$(PYTHON) -B checks/check_symbolic.py > "$(BUILD)/symbolic.txt"
	diff -u checks/expected-symbolic.txt "$(BUILD)/symbolic.txt"
	$(PYTHON) -B checks/independent_checks.py > "$(BUILD)/independent.txt"
	diff -u checks/expected-independent.txt "$(BUILD)/independent.txt"
