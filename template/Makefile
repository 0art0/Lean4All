# Keep the legacy user-contrib installation layout.
all: coq

_RocqProject: _RocqProject.in metarocq-config Makefile ../tools/merge-rocq-project.awk
	awk -f ../tools/merge-rocq-project.awk _RocqProject.in metarocq-config > _RocqProject

_TemplateRocqProject: _TemplateRocqProject.in metarocq-config Makefile ../tools/merge-rocq-project.awk
	awk -f ../tools/merge-rocq-project.awk _TemplateRocqProject.in metarocq-config > _TemplateRocqProject

Makefile.rocq: _RocqProject Makefile
	rocq makefile --no-rocq-package-warning -f _RocqProject -o Makefile.rocq

Makefile.template: _TemplateRocqProject Makefile
	rocq makefile --no-rocq-package-warning -f _TemplateRocqProject -o Makefile.template
# Avoid conflicting dependency file creation for the template plugin
	sed -e s/coqdeps/coqdeps.template/g Makefile.template > Makefile.template.tmp && mv -f Makefile.template.tmp Makefile.template

coq: template Makefile.rocq
	$(MAKE) -f Makefile.rocq

# Translation tests can quote PCUIC declarations, so the base syntax and
# quoting plugin must be ready before building the complete theory project.
SYNTAX_VO := $(patsubst %.v,%.vo,$(filter theories/%.v,$(shell cat _RocqProject.in)))
syntax: Makefile.rocq
	$(MAKE) -f Makefile.rocq $(SYNTAX_VO)

# The quoting plugin: it turns a Rocq term into this tree's Template AST,
# which is what the checker takes as input.
template: syntax Makefile.template
# Force building the ML code before the .v's requiring them.
	$(MAKE) -f Makefile.template optfiles
	$(MAKE) -f Makefile.template

.PHONY: install html clean mrproper all template coq syntax

install: Makefile.rocq
	$(MAKE) -f Makefile.rocq install

uninstall: Makefile.rocq
	$(MAKE) -f Makefile.rocq uninstall

clean: Makefile.rocq Makefile.template
	$(MAKE) -f Makefile.rocq clean
	$(MAKE) -f Makefile.template clean

mrproper:
	rm -f Makefile.rocq
	rm -f Makefile.template

vos: Makefile.rocq
	$(MAKE) -f Makefile.rocq vos

.merlin: Makefile.rocq
	$(MAKE) -f $< $@

quick: Makefile.rocq
	$(MAKE) -f Makefile.rocq COQEXTRAFLAGS="-unset \"Universe Checking\"" vos
