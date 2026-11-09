
all: checktoolchain printconf check-build-coverage pcuic export safechecker template-pcuic untyped-safechecker setmodel

# All self-contained sources, including extraction and optional proof timings.
# The arena adapters under tools/ need their separately installed plugins.
all-local: all pipeline conversion-benchmarks

-include Makefile.conf

# Build with the Rocq that ./configure.sh found, whatever the shell's PATH.
ifneq '$(ROCQBIN)' ''
  export PATH := $(ROCQBIN):$(PATH)
endif

ifeq '$(METAROCQ_CONFIG)' 'local'
  ifeq ($(shell which cygpath 2>/dev/null),)
  OCAMLPATH := $(shell pwd)/template-rocq/:$(OCAMLPATH)
  else
  OCAMLPATH := $(shell cygpath -m `pwd`)/template-rocq/;$(OCAMLPATH)
  endif
  export OCAMLPATH
endif

.PHONY: checktoolchain printconf all all-local check-build-coverage conversion-benchmarks utils common template-rocq template-pcuic pcuic safechecker untyped-safechecker export pipeline install uninstall html clean mrproper .merlin checktodos checkclosure setmodel

# The generated makefiles need the Rocq this tree targets (rocq-dev, 9.4):
# fail here with a message rather than deep in a component's plugin build.
checktoolchain:
	@rocq makefile -h 2>&1 | grep -q -- --no-rocq-package-warning || { \
	  echo "MetaLean needs a Rocq whose 'rocq makefile' knows --no-rocq-package-warning (rocq-dev, 9.4+alpha);"; \
	  echo "found $$(rocq --version 2>/dev/null | head -1) at $$(command -v rocq)."; \
	  echo "Put the right Rocq on PATH (e.g. eval \$$(opam env --switch=rocq-dev --set-switch)) and rerun ./configure.sh local."; \
	  exit 1; }

printconf:
ifeq '$(METAROCQ_CONFIG)' 'local'
	@echo "Local configuration"
else
ifeq '$(METAROCQ_CONFIG)' 'global'
	@echo "Global configuration"
else
	@echo "Run ./configure.sh first"
	@exit 1
endif
endif

install: all
	$(MAKE) -C utils install
	$(MAKE) -C common install
	$(MAKE) -C pcuic install
	$(MAKE) -C safechecker install
	$(MAKE) -C template-rocq install
	$(MAKE) -C template-pcuic install
	$(MAKE) -C export install

uninstall:
	$(MAKE) -C utils uninstall
	$(MAKE) -C common uninstall
	$(MAKE) -C pcuic uninstall
	$(MAKE) -C safechecker uninstall
	$(MAKE) -C template-rocq uninstall
	$(MAKE) -C template-pcuic uninstall
	$(MAKE) -C export uninstall

html: all
	"rocq doc" --multi-index -toc -utf8 -html \
    --with-header ./html/resources/header.html --with-footer ./html/resources/footer.html \
    --coqlib_url https://rocq-prover.org/doc/V9.0.0/corelib \
    --external https://rocq-prover.org/doc/V9.0.0/stdlib Stdlib \
		-R utils/theories MetaRocq.Utils \
		-R common/theories MetaRocq.Common \
		-R pcuic/theories MetaRocq.PCUIC \
		$(shell python3 tools/checker_layout.py --prefix safechecker/theories) \
		-R template-rocq/theories MetaRocq.Template \
		-R template-pcuic/theories MetaRocq.TemplatePCUIC \
		-R export/theories MetaRocq.Export \
		-d html $(shell find utils common pcuic safechecker template-rocq template-pcuic export setmodel -name '*.v')
	# Overwritten by rocq doc
	git checkout -- html/coqdoc.css

clean:
	$(MAKE) -C utils clean
	$(MAKE) -C common clean
	$(MAKE) -C pcuic clean
	$(MAKE) -C safechecker clean
	$(MAKE) -C setmodel clean
	$(MAKE) -C template-rocq clean
	$(MAKE) -C template-pcuic clean
	$(MAKE) -C export clean
	$(MAKE) -C pipeline clean

vos:
	$(MAKE) -C utils
	$(MAKE) -C common
	$(MAKE) -C pcuic vos
	$(MAKE) -C safechecker vos
	$(MAKE) -C template-rocq vos
	$(MAKE) -C template-pcuic vos
	$(MAKE) -C export vos

quick:
	$(MAKE) -C utils
	$(MAKE) -C common
	$(MAKE) -C pcuic quick
	$(MAKE) -C safechecker quick
	$(MAKE) -C template-rocq quick
	$(MAKE) -C template-pcuic quick
	$(MAKE) -C export quick

mrproper:
	$(MAKE) -C utils mrproper
	$(MAKE) -C common mrproper
	$(MAKE) -C pcuic mrproper
	$(MAKE) -C safechecker mrproper
	$(MAKE) -C setmodel mrproper
	$(MAKE) -C template-rocq mrproper
	$(MAKE) -C template-pcuic mrproper
	$(MAKE) -C export mrproper

.merlin:
	$(MAKE) -C utils .merlin
	$(MAKE) -C common .merlin
	$(MAKE) -C pcuic .merlin
	$(MAKE) -C safechecker .merlin
	$(MAKE) -C template-rocq .merlin
	$(MAKE) -C template-pcuic .merlin
	$(MAKE) -C export .merlin

utils:
	$(MAKE) -C utils

common: utils
	$(MAKE) -C common

pcuic: common
	$(MAKE) -C pcuic

template-rocq: common
	$(MAKE) -C template-rocq

template-pcuic: pcuic template-rocq
	$(MAKE) -C template-pcuic

export: template-rocq
	$(MAKE) -C export

safechecker: pcuic template-pcuic export
	$(MAKE) -C safechecker

setmodel: pcuic safechecker
	$(MAKE) -C setmodel

# Compatibility alias; the untyped checker is now part of safechecker.
untyped-safechecker: safechecker

# The extracted export -> check -> print executable; needs OCaml, not in `all`.
pipeline: safechecker
	$(MAKE) -C pipeline

conversion-benchmarks: safechecker
	$(MAKE) -C safechecker -f benchmarks/Makefile

check-build-coverage:
	python3 tools/check-build-coverage.py

ci:
	./configure.sh local
	python3 -B -m unittest discover -s tools/tests -p test_build_coverage.py
	python3 -B -m unittest discover -s tools/tests -p test_checker_layout.py
	$(MAKE) all-local TIMED=pretty-timed
	python3 tools/check-build-coverage.py --built --local

checktodos:
	bash checktodos.sh

# Report statements that this tree PROVES somewhere and still ASSUMES
# somewhere.  Needs pcuic/.Makefile.rocq.d, so run `make pcuic` first.
checkclosure:
	python3 checkclosure.py
