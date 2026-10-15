# Distributed under the terms of the MIT license.
# Run from safechecker: make -f benchmarks/Makefile
.DEFAULT_GOAL := run
include Makefile.safechecker.conf

.PHONY: run
run:
	$(MAKE) -f Makefile.safechecker
	"$(COQBIN)rocq" compile -q $(COQMF_COQLIBS) benchmarks/ConversionBenchmarks.v
