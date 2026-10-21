# Keep the legacy user-contrib installation layout.
all: coq

coq: Makefile.rocq
	$(MAKE) -f Makefile.rocq

.PHONY: install html clean mrproper all plugin

install: Makefile.rocq
	$(MAKE) -f Makefile.rocq install

uninstall: Makefile.rocq
	$(MAKE) -f Makefile.rocq uninstall

html: all
	$(MAKE) -f Makefile.rocq html

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean

mrproper:
	rm -f Makefile.rocq

Makefile.rocq: _RocqProject Makefile
	rocq makefile --no-rocq-package-warning -f _RocqProject -o Makefile.rocq

.merlin: Makefile.rocq
	$(MAKE) -f $< $@
