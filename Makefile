PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := euler-bernoulli-beam-green-diagonal-split-thresholds.pdf

.PHONY: all check c99 figures pdf lean sums verify-sums clean FORCE

all: check figures pdf

check: results/verify.txt

results/verify.txt: code/verify.py code/common.py FORCE
	@mkdir -p results
	$(PYTHON) -B $< > $@.tmp && mv $@.tmp $@
	@tail -n 1 $@

c99: results/c99_cert.txt code/c99_cert.txt

results/c99_cert.txt: code/certify_beam_splits.c code/run_c99.sh FORCE
	@mkdir -p results
	bash code/run_c99.sh > $@.tmp && mv $@.tmp $@
	@tail -n 3 $@

code/c99_cert.txt: results/c99_cert.txt
	cp $< $@.tmp && mv $@.tmp $@

FORCE:

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build && lake env lean AxiomsCheck.lean && (ulimit -s 65536 && lake env leanchecker BeamMinimax)

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/BeamMinimax lean/BeamMinimax.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
