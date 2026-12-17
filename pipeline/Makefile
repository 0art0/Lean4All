# The extracted export -> check -> print pipeline.  Not part of `make all`:
# it needs the OCaml toolchain (ocamlfind, rocq-runtime.kernel for the
# primitive integers, floats and strings).
#
#   make            extract Driver.v and build checker.exe and export_tests.exe
#                   (needs safechecker and export built: `make safechecker` above)
#   make natlit-test run the standalone carrier/extraction differential tests
#                   (only utils and common need to be built)
#   make test       write the quoted test environments to tests/*.ndjson with the
#                   extracted printer, run the checker on them with the flags
#                   and against the verdicts of tests/manifest, check that the
#                   output is a fixpoint, run the negative tests, the Lean
#                   fixtures and crafted exports (fixtures/lean), --reprint,
#                   --bisect, --explain, --back and the usage errors
#                   (run_tests.sh), compact-runtime tests, the differential
#                   test of the Zarith natural number literals against their
#                   plain extraction (natlit_tests.ml, NatLitRef.v) and the
#                   original/fused reader differential tests (test_streaming.py)
#   ./checker.exe [--sprop | --prop] [--rocq | --lean] [--bisect] [--explain] [--back FILE]
#                 [--reprint] [--incremental] INPUT [OUTPUT]
#                   check INPUT, a file of the rocq4all dialect of the
#                   lean4export NDJSON format (../export/FORMAT.md) or a Lean
#                   export (detected from the meta line), with
#                   sprop_checker_flags (the default) or prop_checker_flags:
#                   ACCEPT (exit 0, OUTPUT written if given), REJECT (1),
#                   DECLINED or PARSE ERROR (2), usage (3); see main.ml

-include ../Makefile.conf

ifeq '$(METAROCQ_CONFIG)' 'local'
  RFLAGS := -R ../utils/theories MetaRocq.Utils -R ../utils/partial Partial -R ../common/theories MetaRocq.Common \
    -R ../pcuic/theories MetaRocq.PCUIC -R ../template/theories MetaRocq.Template \
    -R ../template/translation MetaRocq.TemplatePCUIC \
    $(shell python3 ../tools/checker_layout.py --prefix ../safechecker/theories) -R ../export/theories MetaRocq.Export
  OCAMLPATH := $(shell pwd)/../template/:$(OCAMLPATH)
  export OCAMLPATH
endif

PKGS := rocq-runtime.kernel,unix,zarith
SHELL_ML := whnf_evidence.ml whnf_memo.ml argument_memo.ml ln_comparison_memo.ml ln_declaration_memo.ml ln_argument_memo.ml ln_renaming_memo.ml ln_inner_memo.ml oracle_memo.ml context_evidence.ml context_prefix.ml declaration_progress.ml declaration_progress.mli numeral_candidate_cache.ml numeral_candidate_cache.mli lean_name_key_cache.ml lean_name_key_cache.mli lean_symbol_index.ml lean_symbol_index.mli lean_done_index.ml environment_preparation_cache.ml syntax_sharing.ml declaration_index_cache.ml byte_string.ml lean_string_runtime.ml natlit_glue.ml shell.ml lean_compact.ml lean_universe_masks.ml template_first.ml main.ml export_tests.ml

all: checker.exe export_tests.exe

# The compiled libraries the extraction reads: when one of them is rebuilt,
# Driver.v and Inputs.v are recompiled and the programs re-extracted.
DEPS_VO := $(wildcard ../export/theories/*.vo) $(shell find ../safechecker/theories -name "*.vo")

# Inputs.v runs the extraction of both programs into extracted/.
extracted/.stamp: Driver.v Inputs.v NatLitExtract.vo DeclarationIndexExtract.vo SyntaxSharingExtract.vo Makefile ../Makefile.conf $(DEPS_VO)
	rm -rf extracted && mkdir -p extracted
	rocq compile $(RFLAGS) -R . MetaRocq.Pipeline Driver.v
	rocq compile $(RFLAGS) -R . MetaRocq.Pipeline Inputs.v
	touch $@

# Compile the extracted modules and the shell once into a library, then link
# both programs against it: a program links only the modules it uses, so the
# checker does not carry the test data.
hoist_bytestring_literals.exe: hoist_bytestring_literals.ml
	ocamlfind ocamlopt -package compiler-libs.common -linkpkg $< -o $@

cache_term_hashes.exe: cache_term_hashes.ml
	ocamlfind ocamlopt -package compiler-libs.common -linkpkg $< -o $@

# Keep the cache policy and its machine-integer extraction local to this module.
RecentIntern.vo LNReplayPolicy.vo: %.vo: %.v
	rocq compile -R . MetaRocq.Pipeline $<

LNReplayInstances.vo: LNReplayInstances.v LNReplayPolicy.vo ../safechecker/theories/template-typechecker/TemplateLNKernelTyping.vo
	rocq compile $(RFLAGS) -R . MetaRocq.Pipeline $<

extracted_recent/.stamp: RecentInternExtract.v RecentIntern.vo LNReplayExtract.v LNReplayPolicy.vo
	mkdir -p extracted_recent
	rocq compile -R . MetaRocq.Pipeline $<
	rocq compile -R . MetaRocq.Pipeline LNReplayExtract.v
	touch $@

_build/.stamp: LNReplayInstances.vo extracted_recent/.stamp extracted/.stamp $(SHELL_ML) hoist_bytestring_literals.exe cache_term_hashes.exe term_hash_helpers.ml.inc prepare_term_test.py
	rm -rf _build && mkdir -p _build
	cp extracted/*.ml extracted/*.mli extracted_recent/*.ml extracted_recent/*.mli $(SHELL_ML) _build/
	./hoist_bytestring_literals.exe _build/TemplateNat*.ml
	cd _build && { ulimit -s unlimited 2>/dev/null || ulimit -s $$(ulimit -Hs); } && ocamlfind ocamlopt -bin-annot -w -a -package $(PKGS) -c \
	  $$(ocamlfind ocamldep -sort *.mli *.ml)
	mkdir -p _build/reference_interfaces && cp _build/*.cmi _build/reference_interfaces/
	cd _build && { ulimit -s unlimited 2>/dev/null || ulimit -s $$(ulimit -Hs); } && ../cache_term_hashes.exe ../term_hash_helpers.ml.inc $$(ocamlfind ocamldep -sort *.ml)
	cd _build && { ulimit -s unlimited 2>/dev/null || ulimit -s $$(ulimit -Hs); } && ocamlfind ocamlopt -w -a -package $(PKGS) -c \
	  $$(ocamlfind ocamldep -sort *.mli *.ml)
	cd _build && ocamlfind ocamlopt -a -o pipeline.cmxa $$(ocamlfind ocamldep -sort *.ml \
	  | tr ' ' '\n' | grep -v -e '^main.ml$$' -e '^export_tests.ml$$' -e '^$$' \
	  | sed 's/\.ml$$/.cmx/')
	touch $@

checker.exe: _build/.stamp
	cd _build && ocamlfind ocamlopt -package $(PKGS) -linkpkg pipeline.cmxa main.cmx -o ../$@

# Keep the optimized executable separate from the ordinary extraction.
FAST_SRC := ../prototype/fast-checker
fast_checker.exe: _build/.stamp $(wildcard $(FAST_SRC)/*.ml $(FAST_SRC)/*.inc $(FAST_SRC)/*.py) \
  $(FAST_SRC)/build.sh test_hidden_arity.py test_lean_guard.py
	FAST_CHECKER_PIPELINE_BUILD="$(CURDIR)/_build" FAST_CHECKER_TESTS=1 \
	  FAST_CHECKER_CARRY_INDEX=1 FAST_CHECKER_LN_INFERENCE=1 FAST_CHECKER_LN_CUMUL=1 \
	  bash $(FAST_SRC)/build.sh _build/fast
	mv _build/fast/fast_checker $@

export_tests.exe: _build/.stamp
	cd _build && ocamlfind ocamlopt -package $(PKGS) -linkpkg pipeline.cmxa export_tests.cmx -o ../$@

NATIVE_UNIT_TESTS := nightly_decision_tests syntax_sharing_tests syntax_summary_tests declaration_index_tests environment_preparation_tests lean_name_key_tests numeral_candidate_tests runtime_tests
$(addsuffix .exe,$(NATIVE_UNIT_TESTS)): %.exe: _build/.stamp %.ml cache_term_hashes.exe prepare_term_test.py
	python3 prepare_term_test.py $*.ml _build/$*.ml
	cd _build && ocamlfind ocamlopt -w -a -package $(PKGS) -linkpkg pipeline.cmxa $*.ml -o ../$@

whnf_memo_tests.exe: _build/.stamp whnf_memo_tests.ml
	cp whnf_memo_tests.ml _build/
	cd _build && ocamlfind ocamlopt -w -a -package $(PKGS) -linkpkg pipeline.cmxa whnf_memo_tests.ml -o ../$@

argument_memo_tests.exe: _build/.stamp argument_memo_tests.ml
	cp argument_memo_tests.ml _build/
	cd _build && ocamlfind ocamlopt -w -a -package $(PKGS) -linkpkg pipeline.cmxa argument_memo_tests.ml -o ../$@
ln_comparison_memo_tests.exe: _build/.stamp ln_comparison_memo_tests.ml
	cp ln_comparison_memo_tests.ml _build/
	cd _build && ocamlfind ocamlopt -w -a -package $(PKGS) -linkpkg pipeline.cmxa ln_comparison_memo_tests.ml -o ../$@

whnf_evidence_tests.exe: _build/.stamp whnf_evidence_tests.ml
	cp whnf_evidence_tests.ml _build/
	cd _build && ocamlfind ocamlopt -w -a -package $(PKGS) -linkpkg pipeline.cmxa whnf_evidence_tests.ml -o ../$@

context_prefix_tests.exe: _build/.stamp context_prefix_tests.ml
	cp context_prefix_tests.ml _build/
	cd _build && ocamlfind ocamlopt -w -a -package $(PKGS) -linkpkg pipeline.cmxa context_prefix_tests.ml -o ../$@

context_evidence_tests.exe: _build/.stamp context_evidence_tests.ml
	cp context_evidence_tests.ml _build/
	cd _build && ocamlfind ocamlopt -w -a -package $(PKGS) -linkpkg pipeline.cmxa context_evidence_tests.ml -o ../$@

cached_term_hashes_tests.exe: _build/.stamp cached_term_hashes_tests.ml
	cp cached_term_hashes_tests.ml _build/
	cd _build && ocamlfind ocamlopt -w -a -package $(PKGS) -linkpkg pipeline.cmxa cached_term_hashes_tests.ml -o ../$@

exact_sharing_tests.exe: _build/.stamp exact_sharing_tests.ml prepare_reference_transforms.py prepare_term_test.py
	python3 prepare_reference_transforms.py _build/reference_transforms.ml
	cp exact_sharing_tests.ml _build/
	cd _build && ocamlfind ocamlopt -w -a -package $(PKGS) -linkpkg pipeline.cmxa reference_transforms.ml exact_sharing_tests.ml -o ../$@

# Standalone carrier tests use exactly the same extraction directives as Driver.
# They do not depend on extracting or compiling the checker.
NatLitExtract.vo: NatLitExtract.v Makefile ../Makefile.conf ../common/theories/NatLit.vo
	rocq compile $(RFLAGS) -R . MetaRocq.Pipeline NatLitExtract.v

SyntaxSharingExtract.vo: SyntaxSharingExtract.v Makefile ../Makefile.conf ../template/theories/TemplateSyntaxSharing.vo ../template/theories/TemplateSyntaxSummary.vo ../template/translation/TemplateSyntaxEquality.vo ../safechecker/theories/template-typechecker/TemplateSyntaxSharingScope.vo ../safechecker/theories/template-cumulativity-checker/TemplateConversionWhnfReplay.vo ../safechecker/theories/almost-untyped-template-checker/UntypedOpaqueReplay.vo ../safechecker/theories/template-typechecker/TemplateLNNatShortcut.vo ../safechecker/theories/template-typechecker/TemplateLNKernelConversion.vo ../safechecker/theories/template-typechecker/TemplateLNKernelTyping.vo
	rocq compile $(RFLAGS) -R . MetaRocq.Pipeline SyntaxSharingExtract.v

DeclarationIndexExtract.vo: DeclarationIndexExtract.v Makefile ../Makefile.conf ../safechecker/theories/template-cumulativity-checker/TemplateDeclarationIndex.vo ../safechecker/theories/template-cumulativity-checker/TemplateLiteralIndex.vo ../safechecker/theories/template-typechecker/TemplateEnvironmentPreparationCorrect.vo ../export/theories/LeanTranslate.vo ../safechecker/theories/template-typechecker/TemplateNatArithmeticEvaluator.vo ../safechecker/theories/template-typechecker/TemplateNatArithmeticBackend.vo ../safechecker/theories/template-typechecker/TemplateNatStagedContext.vo ../safechecker/theories/nested-checker/TemplateNestedPositivityChecker.vo
	rocq compile $(RFLAGS) -R . MetaRocq.Pipeline DeclarationIndexExtract.v

extracted_natlit/.stamp: NatLitNative.v NatLitExtract.vo Makefile ../Makefile.conf
	rm -rf extracted_natlit && mkdir -p extracted_natlit
	rocq compile $(RFLAGS) -R . MetaRocq.Pipeline NatLitNative.v
	touch $@

# The reference does not load NatLitExtract and retains the Rocq N operations.
extracted_ref/natlit_ref.ml: NatLitRef.v Makefile ../Makefile.conf ../common/theories/NatLit.vo
	rm -rf extracted_ref && mkdir -p extracted_ref
	rocq compile $(RFLAGS) -R . MetaRocq.Pipeline NatLitRef.v

natlit_tests.exe: extracted_natlit/.stamp extracted_ref/natlit_ref.ml natlit_tests.ml natlit_glue.ml
	rm -rf _build_ref && mkdir -p _build_ref
	cp extracted_natlit/*.ml extracted_natlit/*.mli extracted_ref/natlit_ref.ml \
	  extracted_ref/natlit_ref.mli natlit_glue.ml natlit_tests.ml _build_ref/
	cd _build_ref && { ulimit -s unlimited 2>/dev/null || ulimit -s $$(ulimit -Hs); } && ocamlfind ocamlopt -w -a -package zarith -linkpkg \
	  $$(ocamlfind ocamldep -sort *.mli *.ml) -o ../$@

natlit-test: natlit_tests.exe
	./natlit_tests.exe

legacy_checker.exe: _build/.stamp main.ml
	sed 's/Driver.streamed_main/TemplateNestedExportPipeline.run_unified_main/g' main.ml > _build/main_legacy.ml
	cd _build && ocamlfind ocamlopt -package $(PKGS) -linkpkg pipeline.cmxa main_legacy.ml -o ../$@

test: all whnf_evidence_tests.exe whnf_memo_tests.exe argument_memo_tests.exe ln_comparison_memo_tests.exe context_prefix_tests.exe context_evidence_tests.exe exact_sharing_tests.exe nightly_decision_tests.exe cached_term_hashes_tests.exe syntax_sharing_tests.exe syntax_summary_tests.exe numeral_candidate_tests.exe declaration_index_tests.exe environment_preparation_tests.exe lean_name_key_tests.exe runtime_tests.exe natlit_tests.exe legacy_checker.exe
	python3 ../tools/tests/test_downstream_arena.py
	python3 -m unittest discover -s ../tools/tests -p test_pipeline_harness.py
	python3 -m unittest discover -s ../tools/tests -p test_hoist_bytestring_literals.py
	python3 -m unittest discover -s ../tools/tests -p test_cache_term_hashes.py
	./numeral_candidate_tests.exe
	./lean_name_key_tests.exe
	./syntax_sharing_tests.exe
	./syntax_summary_tests.exe
	./nightly_decision_tests.exe ../tools/lean-template-import/tests/NightlyStringLiteral.ndjson
	./cached_term_hashes_tests.exe
	./exact_sharing_tests.exe
	./declaration_index_tests.exe
	./whnf_evidence_tests.exe
	./whnf_memo_tests.exe
	./argument_memo_tests.exe
	./ln_comparison_memo_tests.exe
	./context_prefix_tests.exe
	./context_evidence_tests.exe
	./environment_preparation_tests.exe
	./runtime_tests.exe
	./natlit_tests.exe
	sh run_tests.sh
	python3 test_streaming.py
	python3 test_lean_guard.py ./checker.exe
	python3 test_hidden_arity.py ./checker.exe
	python3 test_incremental.py
	python3 test_universe_parameters.py
	python3 test_lean_hints.py
	python3 test_incremental_rocq.py
	python3 test_incremental_verdict.py

incremental-test: all
	python3 test_incremental.py
	python3 test_universe_parameters.py
	python3 test_lean_hints.py
	python3 test_incremental_rocq.py
	python3 test_incremental_verdict.py

clean:
	rm -rf extracted extracted_ref extracted_recent extracted_natlit _build _build_ref tests checker.exe fast_checker.exe export_tests.exe \
	  whnf_evidence_tests.exe whnf_memo_tests.exe argument_memo_tests.exe ln_comparison_memo_tests.exe nightly_decision_tests.exe declaration_index_tests.exe syntax_sharing_tests.exe syntax_summary_tests.exe cached_term_hashes_tests.exe exact_sharing_tests.exe environment_preparation_tests.exe runtime_tests.exe natlit_tests.exe legacy_checker.exe lean_name_key_tests.exe numeral_candidate_tests.exe hoist_bytestring_literals.exe cache_term_hashes.exe \
	  *.vo *.vok *.vos *.glob .*.aux

# The pipeline test script with the replay table of weak-head answers in
# check mode (whnf_memo.ml): every hit is recomputed and compared, and a
# difference ends the checker with exit code 4, which fails the script. The
# table of argument comparisons (argument_memo.ml) is in check mode too, and
# the script fails unless every one of its hits was recomputed.
test-whnf-memo-check: all
	ROCQ4ALL_WHNF_MEMO_CHECK=1 sh run_tests.sh

.PHONY: all test test-whnf-memo-check natlit-test incremental-test clean
