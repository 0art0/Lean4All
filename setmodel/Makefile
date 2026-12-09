all: coq

_RocqProject: _RocqProject.in metarocq-config
	cat metarocq-config > _RocqProject
	cat _RocqProject.in >> _RocqProject

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

coq: Makefile.rocq
	$(MAKE) -f Makefile.rocq

.PHONY: install html clean mrproper all tests long-test long-test-par long-test-cs long-test-typing check-cs-extracted

# Run 213: the test files live in tests/ (same logical paths as theories/,
# MetaRocq.SetModel.Nested.X) and are NOT part of the default build.
#   make -j8 tests      builds the theories, then every file listed in _RocqTests.in
# The generated Makefile.tests tracks the dependencies on theories/ and between tests.
_RocqTests: _RocqTests.in metarocq-config
	cat metarocq-config > _RocqTests
	cat _RocqTests.in >> _RocqTests

Makefile.tests: _RocqTests
	rocq makefile -f _RocqTests -o Makefile.tests

tests: Makefile.tests | coq
	$(MAKE) -f Makefile.tests

# Long tests (NOT part of the default build; see the header of
# tests-long/TypingAcceptance.v for what is checked and the run 123 block of
# NESTED_MODEL_HANDOFF.md for the cost: 72 min and 3.2 GB for each of the two
# files of long-test, 38.5 min of wall time for long-test-par).  The rule does
# not track theories/: remove tests-long/*.vo to force a re-run.
#   make long-test          the acceptance of typing, two oracles and one oracle
#   make -j4 long-test-par  the one-oracle statement in three parallel parts,
#                           and part 3 (the run 129 bundle extrab3, 419-pair table)
LONGT = tests-long
LONGDEFS = $(LONGT)/TypingAcceptanceDefs.vo
LONGPARTS = $(LONGT)/TypingAcceptanceP0.vo $(LONGT)/TypingAcceptanceP1.vo $(LONGT)/TypingAcceptanceP2.vo

long-test: $(LONGT)/TypingAcceptance.vo $(LONGT)/TypingAcceptanceOne.vo

long-test-par: $(LONGT)/TypingAcceptancePar.vo $(LONGT)/TypingAcceptanceP3.vo

$(LONGT)/%.vo: $(LONGT)/%.v | coq tests
	rocq c $$(grep -v '^#' metarocq-config) -R theories MetaRocq.SetModel -R tests MetaRocq.SetModel -Q $(LONGT) "" $<

$(LONGT)/TypingAcceptance.vo $(LONGT)/TypingAcceptanceOne.vo $(LONGPARTS): $(LONGDEFS)
$(LONGT)/TypingAcceptancePar.vo: $(LONGDEFS) $(LONGPARTS)
$(LONGT)/TypingAcceptanceDefs3.vo: $(LONGDEFS)
$(LONGT)/TypingAcceptanceP3.vo: $(LONGDEFS) $(LONGT)/TypingAcceptanceDefs3.vo

# Run 151: the wrapper gate accepts the environment ending in convSpec0
# ([tests-long/ConvSpec.v]); six kernel-checked parts, run them in parallel
# (make -j7 long-test-cs; run 154: about 35 min, the longest parts are ConvSpecC1 and C2).
CSDEFS = $(LONGDEFS) $(LONGT)/TypingAcceptanceDefs3.vo $(LONGT)/ConvSpecDefs.vo
CSPARTS = $(LONGT)/ConvSpecA.vo $(LONGT)/ConvSpecB.vo $(LONGT)/ConvSpecT.vo \
  $(LONGT)/ConvSpecC1.vo $(LONGT)/ConvSpecC2.vo $(LONGT)/ConvSpecC3.vo
long-test-cs: $(LONGT)/ConvSpec.vo
$(LONGT)/ConvSpecDefs.vo: $(LONGDEFS) $(LONGT)/TypingAcceptanceDefs3.vo
$(CSPARTS): $(CSDEFS)
$(LONGT)/ConvSpec.vo: $(CSDEFS) $(CSPARTS)

# Run 162: the wrapper gate on the environment ending in PCUICTyping.typing (opt-in).
TYDEFS = $(LONGDEFS) $(LONGT)/TypingTopDefs.vo
long-test-typing: $(TYDEFS)
$(LONGT)/TypingTopDefs.vo: $(LONGDEFS)

# Run 154: opt-in extracted check of the same statement (not kernel-checked; see
# tests-extracted/README.md).  Build products go to CSX_BUILD only.
CSX_BUILD ?= $${TMPDIR:-/tmp}/check-cs-extracted
check-cs-extracted: $(CSDEFS)
	bash tests-extracted/run.sh $(CSX_BUILD)

install: Makefile.rocq
	$(MAKE) -f Makefile.rocq install

uninstall: Makefile.rocq
	$(MAKE) -f Makefile.rocq uninstall

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean

mrproper:
	rm -f Makefile.rocq Makefile.tests

vos: Makefile.rocq
	$(MAKE) -f Makefile.rocq vos

.merlin: Makefile.rocq
	$(MAKE) -f $< $@

quick: Makefile.rocq
	$(MAKE) -f Makefile.rocq COQEXTRAFLAGS="-unset \"Universe Checking\"" vos
