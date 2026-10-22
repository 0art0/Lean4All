# The one-context, almost untyped checker. See TO_REVIEW.md, section 5.
all: theory

Makefile.untyped: _RocqProject Makefile
	rocq makefile --no-rocq-package-warning -f _RocqProject -o Makefile.untyped

theory: Makefile.untyped
	$(MAKE) -f Makefile.untyped

clean: Makefile.untyped
	$(MAKE) -f Makefile.untyped clean

mrproper:
	rm -f Makefile.untyped Makefile.untyped.conf

.PHONY: all theory clean mrproper
