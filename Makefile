SHELL := /bin/bash
export PATH := $(CURDIR)/.venv/bin:$(CURDIR)/.deps/lean-4.24.0-linux/bin:$(PATH)
export LEAN_NUM_THREADS := 1
export PYTHONDONTWRITEBYTECODE := 1
export OPENBLAS_NUM_THREADS := 1
unexport PYTHONOPTIMIZE
JOBS ?= 3

.PHONY: help setup pdf contents verify pages rasters examples extended proofs lake integrity all
.NOTPARALLEL:
help:
	@echo 'Run make setup first. Use make verify for the distributed edition or make all to rebuild it.'
setup:
	bash tools/setup.sh
pdf:
	bash tools/build.sh
contents:
	python3 tools/contents.py
verify:
	python3 tools/contents.py --check
	python3 tools/links.py
	python3 tools/verify.py
	python3 tools/audit_sources.py
	python3 lean/verify.py --inventory
	python3 checks/witnesses/run.py
rasters:
	python3 tools/verify.py --rasters
pages:
	python3 tools/greyscale.py
examples:
	bash checks/run.sh
	python3 checks/witnesses/run.py --all
extended:
	python3 checks/witnesses/curves/elliptic_fields.py --extended
	python3 checks/witnesses/curves/chord_ideals.py --extended
proofs:
	bash lean/verify.sh -j $(JOBS)
lake:
	cd lean && lake build
integrity:
	sha256sum -c --quiet SHA256SUMS
all: pdf verify pages examples proofs
