
all: printconf pcuic safechecker

-include Makefile.conf

ifeq '$(METAROCQ_CONFIG)' 'local'
  ifeq ($(shell which cygpath 2>/dev/null),)
  OCAMLPATH := $(shell pwd)/template-rocq/:$(shell pwd)/safechecker-plugin/src:$(shell pwd)/erasure-plugin/src:$(OCAMLPATH)
  else
  OCAMLPATH := $(shell cygpath -m `pwd`)/template-rocq/;$(OCAMLPATH)
  endif
  export OCAMLPATH
endif

.PHONY: printconf all utils template-rocq pcuic erasure install uninstall html clean mrproper safechecker-plugin .merlin test-suite translations quotation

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

uninstall:
	$(MAKE) -C utils uninstall
	$(MAKE) -C common uninstall
	$(MAKE) -C pcuic uninstall
	$(MAKE) -C safechecker uninstall

html: all
	"rocq doc" --multi-index -toc -utf8 -html \
    --with-header ./html/resources/header.html --with-footer ./html/resources/footer.html \
    --coqlib_url https://rocq-prover.org/doc/V9.0.0/corelib \
    --external https://rocq-prover.org/doc/V9.0.0/stdlib Stdlib \
		-R utils/theories MetaRocq.Utils \
		-R common/theories MetaRocq.Common \
		-R pcuic/theories MetaRocq.PCUIC \
		-R safechecker/theories MetaRocq.SafeChecker \
		-d html */theories/*.v */theories/*/*.v translations/*.v examples/*.v
	# Overwritten by rocq doc
	git co html/coqdoc.css

clean:
	$(MAKE) -C utils clean
	$(MAKE) -C common clean
	$(MAKE) -C pcuic clean
	$(MAKE) -C safechecker clean

vos:
	$(MAKE) -C utils
	$(MAKE) -C common
	$(MAKE) -C pcuic vos
	$(MAKE) -C safechecker vos

quick:
	$(MAKE) -C utils
	$(MAKE) -C common
	$(MAKE) -C pcuic quick
	$(MAKE) -C safechecker quick

mrproper:
	$(MAKE) -C utils mrproper
	$(MAKE) -C common mrproper
	$(MAKE) -C pcuic mrproper
	$(MAKE) -C safechecker mrproper

.merlin:
	$(MAKE) -C utils .merlin
	$(MAKE) -C common .merlin
	$(MAKE) -C pcuic .merlin
	$(MAKE) -C safechecker .merlin

utils:
	$(MAKE) -C utils

common: utils
	$(MAKE) -C common

pcuic: common
	$(MAKE) -C pcuic

safechecker: pcuic
	$(MAKE) -C safechecker

ci-local-noclean:
	./configure.sh local
	$(MAKE) all test-suite TIMED=pretty-timed

ci-local: ci-local-noclean
	$(MAKE) clean

ci-quick:
	./configure.sh --enable-quick
	time $(MAKE) quick TIMED=pretty-timed

ci-opam:
# Use -v so that regular output is produced
	opam install --with-test -v -y .
	opam remove -y rocq-metarocq rocq-metarocq-template

checktodos:
	sh checktodos.sh

# Report statements that this tree PROVES somewhere and still ASSUMES
# somewhere.  Needs pcuic/.Makefile.rocq.d, so run `make pcuic` first.
checkclosure:
	python3 checkclosure.py
