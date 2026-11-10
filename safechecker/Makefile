# Keep the legacy user-contrib installation layout.
all: theory

_RocqProject: _RocqProject.in metarocq-config Makefile ../tools/merge-rocq-project.awk
	awk -f ../tools/merge-rocq-project.awk _RocqProject.in metarocq-config > _RocqProject

Makefile.safechecker: _RocqProject Makefile
	rocq makefile --no-rocq-package-warning -f _RocqProject -o Makefile.safechecker $(DEPS)

theory: Makefile.safechecker
	$(MAKE) -f Makefile.safechecker

# Group targets build each directory and its module dependencies.
# rocq makefile follows the ordinary module dependencies between groups.
CHECKER_GROUPS := support pcuic-typechecker template-cumulativity-checker template-typechecker nested-checker almost-untyped-template-checker environment-checker pipeline
CHECKER_SOURCES = $(filter %.v,$(shell cat _RocqProject))
.PHONY: $(CHECKER_GROUPS)
$(CHECKER_GROUPS): Makefile.safechecker
	$(MAKE) -f Makefile.safechecker $(patsubst %.v,%.vo,$(filter theories/$@/%,$(CHECKER_SOURCES)))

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
