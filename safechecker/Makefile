# Keep the legacy user-contrib installation layout.
all: theory

_RocqProject: _RocqProject.in metarocq-config Makefile ../tools/merge-rocq-project.awk
	awk -f ../tools/merge-rocq-project.awk _RocqProject.in metarocq-config > _RocqProject

Makefile.safechecker: _RocqProject Makefile
	rocq makefile --no-rocq-package-warning -f _RocqProject -o Makefile.safechecker $(DEPS)

theory: Makefile.safechecker
	$(MAKE) -f Makefile.safechecker

install: theory
	$(MAKE) -f Makefile.safechecker install

uninstall: Makefile.safechecker
	$(MAKE) -f Makefile.safechecker uninstall

clean: Makefile.safechecker
	make -f Makefile.safechecker clean
	rm -f benchmarks/*.vo benchmarks/*.vok benchmarks/*.vos benchmarks/*.glob benchmarks/.*.aux

mrproper:
	rm -f metarocq-config
	rm -f Makefile.safechecker _RocqProject

.merlin: Makefile.safechecker
	make -f $< $@

vos: Makefile.safechecker
	$(MAKE) -f Makefile.safechecker vos

quick: Makefile.safechecker
	$(MAKE) -f Makefile.safechecker COQEXTRAFLAGS="-unset \"Universe Checking\"" vos
