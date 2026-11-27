NAME := prime-lambert-sums
SOURCE := paper/$(NAME).tex
PDF := output/pdf/$(NAME).pdf
TEXFLAGS := -interaction=nonstopmode -halt-on-error -no-shell-escape -output-directory=.build
export SOURCE_DATE_EPOCH := 1795651200
export FORCE_SOURCE_DATE := 1
export TZ := UTC

.PHONY: all check
all: $(PDF)

$(PDF): $(SOURCE) Makefile
	mkdir -p .build output/pdf
	pdflatex $(TEXFLAGS) $(SOURCE)
	pdflatex $(TEXFLAGS) $(SOURCE)
	cp .build/$(NAME).pdf $@

check:
	python3 checks/check_identities.py
	python3 checks/independent_checks.py
