# Staged registration on nat-literal

The registration foundation is in `common/theories/NatRegistration.v`,
instantiated for PCUIC by `PCUICNatRegistration.v`. A `literal_requests`
value is input configuration, not evidence that the requested declarations
are available. `resolve` consults the actual prefix and checks a completed
Nat/Bool shape. `active_completed` proves that every name it exposes has an
actual declaration lookup and the checked shape. Well-typedness of the
prefix remains a separate obligation of the environment checker.

The validator requires a relevant, finite/bifinite, universe-free single
family with no parameters or indices and completed elimination metadata.
Nat has a nullary constructor and a successor with one assumption of itself;
Bool has two nullary constructors. Reflection lemmas relate the executable
tests to these structural properties. The two shapes are disjoint.

`completed_arities_env` replaces unconditional preservation with an explicit
name-separation condition. `completed_arities_env_fresh` derives that
condition from availability and a fresh lookup. `active_arities_fresh` shows
that staging a fresh block's arities preserves previously usable names,
while `resolve_arities_self` shows that a block's own temporary arity copy
cannot activate it. `resolve_install` establishes activation after a
shape-complete declaration is installed. Completed registries are precisely
the fixed points of `active`.

The PCUIC tests cover pending, arity-only and completed Nat/Bool prefixes,
preservation during later constructor checking, rejection of malformed
shapes, and the counterexample to unconditional preservation under an
arity copy that shadows registered Nat.

The Template layer is in `TemplateNatRegistration.v`. Its successor check
recognizes the open block variable `tRel 0`, rather than a named global
reference. `PCUICNatRegistrationBridge.v` proves forward preservation of
completed shapes and registries under actual PCUIC-to-Template erasure,
including abstraction of Nat's recursive field. This is deliberately not an
arbitrary inverse of erasure, which can remove explicit typing lifts.

`TemplateLiteralValidation.v` validates completed inductive-worker results
for matching requests and checks that every requested name is available at
the end of an environment walk. Forward requests remain pending during the
walk. Its acceptance/refinement and no-request equivalence theorems do not
assume output certificates. `TemplateDirectLiteralEnvironment.v` now
connects these validators to the actual direct declaration checker. Its
resource-preservation and soundness theorems reuse the existing checker
resources. `direct_literal_environment_typed_registry` derives an actual
well-typed PCUIC declaration witness, its erasure, and the registry's source
lookups and constructor views from an accepted walk.

`PCUICNatLiteralView.v` handles explicit universe lifts around the recursive
field. Its Type-valued `literal_self_view` retains those lifts; argument typing
moves through them using PCUIC's existing raise/lower rules and actual code
typing. `PCUICNatLiteralViewBridge.v` recovers the complete constructor layout
from successful declaration erasure and raw validation, including that view
of the successor field. It does not assert exact equality with the old named
shape: a lifted field can have the same erasure as an unlifted one. Existing
source variables are shifted by abstraction and cannot fake the raw recursive
field. Applied, instantiated and other-member heads are likewise excluded.
The semantic registry remains structural evidence used alongside the
well-typed environment, rather than a replacement for environment typing.

The constructor interpretation is now in `PCUICNatLiteralSyntax.v` and
`PCUICNatLiteralTyping.v`. Every binary carrier value denotes an ordinary
zero/successor chain. From the actual declaration lookup, lift-aware block
view, well-typed environment and local context, `literal_denotation_typing`
proves that this chain has the named Nat type. The proof obtains successor
field typing from the checked constructor telescope and uses the existing
raise rule for retained lifts; no new typing axiom or normalization premise
is introduced. This interpretation specifies meaning and must not be used
to expand large payloads during executable inference or evaluation.

`literal_readback` recognizes exactly these constructor chains. Its two
inverse theorems prove both reconstruction and exactness, and denotation is
injective. It rejects foreign families, nonzero member indices, universe
instances, malformed constructor arities and malformed recursive fields.
`literal_denotation_view` connects a binary predecessor query to the ordinary
zero/successor view without computing a unary expansion.

`TemplateLiteralSemantics.v` connects the interpretation to actual accepted
registration checks. `direct_literal_environment_semantics` derives a
well-typed PCUIC source environment, exact erasure and typing of every
literal denotation internally from the accepted walk. Callers provide the
existing checker resources, not an output registry certificate.
`literal_environment_readback_typing` also types constructor chains recognized
in that environment. The interpretation proofs use ordinary constructor
rules; compact-node typing is now added separately as described below.

The former build bottleneck was in the existing case-comparison operation's
inline transported typing/support evidence. Those propositional witnesses
are now opaque checked lemmas via `abstract` in `PCUICSafeConversionView.v`.
The operation's branches and the case-progress theorem are unchanged.
`PCUICSafeConversionCaseProgress.v` rechecked in 5.32 seconds with about
1.14 GB peak RSS, compared with the earlier multi-minute run above 10 GB.

Requests remain an explicit API parameter, separate from the existing
`Retroknowledge` record. Executable entry-point arguments do not change; a
compact literal names its family and validates that family in the actual
completed prefix.

## Compact PCUIC node and typing

PCUIC now has `tNat ind value`, containing a named family and binary payload,
and a declarative `type_Nat` rule. The rule requires an actual completed Nat
member at index zero, local wellformedness and actual declaration lookup.
It does not activate a requested name or accept an arity-only declaration.
The pure structural views now live in `PCUICNatLiteralShape.v`, avoiding a
cycle between registration evidence and typing.

The typing witness `literal_nat_rule_view` is deliberately more general than
the singleton registration format. Existing inductive renaming may append
unrelated mutual members. Typing therefore identifies the Nat member and its
two constructors rather than requiring the entire block to stay singleton.
`literal_rule_rename` derives preservation from the existing
`rename_mib_agree`, without another guard/renaming premise. Strict completed
registrations supply this witness internally. The generalized
`literal_rule_denotation_typing` proves ordinary constructor semantics for
every rule witness, including blocks with trailing members; the previous
strict interpretation APIs remain available as wrappers.

The compact node has exact syntactic equality, binary decimal diagnostics,
and constant term-tree size. Lifting, local substitution, universe
substitution, annotation skeletons and local-variable renaming retain the
payload; global inductive renaming updates its family. Inductive occurrence
tests retain that named dependency. Both typing-derivation measures are
independent of the numeral's magnitude.

The typing and typing/conversion induction principles, environment weakening,
closed-term induction, local renaming, instantiation, context conversion,
substitution congruence, universe substitution/congruence, and completion
proofs have been ported. Completion uses `completes_literal_lookup`: a
literal's source declaration cannot be the temporary arity being removed.
No theorem needs an extra registration or normalization assumption.

The compact node is now integrated through Template syntax and erasure,
validated inference, the ordinary and staged checker completeness proofs,
and the environment import/check/export pipeline. Inference inspects the
actual completed declaration and is independent of the payload. Pending
arity signatures cannot activate literals. The node carries its family,
so literal inference needs no new global Retroknowledge field; the explicit
request-validation entry points remain available for configuration.

Literal/constructor conversion exposes exactly one zero/successor view,
retaining a binary predecessor. Both certified and computational reduction,
WHNF simulation, case reduction and fixpoint execution use that view.
Exact literal equality and rejection of unequal literals in the same family
use the binary carrier. Rejection runs in recursive conversion after the
existing positive shortcut and SProp proof irrelevance, before requesting
type or value normalization. Its correctness follows from finite constructor
observers: the new proof derives literal injectivity, accounts for erased
universe lifts, and preserves the existing public soundness/completeness
assumptions. No accelerated arithmetic hooks or trusted operation bodies are
installed.

Performance regression measurements (median of three complete CLI runs on
identical dependent-comparison inputs, comparing the preceding executable
with this change):

| Values compared | Before | After |
| --- | --- | --- |
| 10000 and 10000 | ACCEPT, 4.6 ms | ACCEPT, 4.6 ms |
| 10000 and 10001 | REJECT, 112 ms | REJECT, 4.1 ms |
| 100000 and 100001 | recursion-stack exhaustion | REJECT, 3.9 ms |
| `2^4096` and its successor | recursion-stack exhaustion | REJECT, 116 ms |

The 10000/10001 case is about 27 times faster. Measurements include parsing
and checking the input, not just the binary comparison. Three operational
regressions prove that unequal/equal 4097-bit values require no recursive
requests and that SProp irrelevance keeps priority. Extracted regressions
also check equal and unequal 4097-bit values and unequal million-sized
values. Both full runtime and importer suites pass. A combined assumption
audit of 33 referenced new/affected results adds no assumptions to existing
baselines; independent kernel checking passes for 14 proof/checker modules,
including public soundness/completeness and the import pipeline.

Lean import, canonicalization, reporting and readback preserve canonical
decimal literals without the former 100000 bound. The `natLit` JSON node
round-trips its binary payload. The initial integration passed full PCUIC,
Template, Export and SetModel project builds. All 174 typed SafeChecker
modules also build with the binary-comparison change, including the positivity certificates for
the new typing and conversion constructors; the separate almost-untyped
checker is excluded. The import/check/export pipeline and kernel regression
module also pass. The extracted full pipeline suite reports zero failures, including
mixed literal/constructor equality and rejection, cases, fixpoints, a
`2^4096` value, output fixpoints, large source literal readback, and the
one-megabyte-stack CLI test. The importer suite also passes. The embedded
checked fixtures were regenerated from the executable and their formal
round-trip/mutation tests pass.

The existing set-model typing/conversion soundness theorem now also covers
literals. Its mathematical interpretation is the ordinary constructor fold;
its membership proof uses existing constructor semantics and the recovered
lift-aware field metadata. This proof-only fold is never evaluated by the
checker. No new model assumption or proof-body reduction is introduced.
The 27 model/compatibility audit targets add no assumptions beyond the
existing constructor/abstraction and IZFU model baselines. Independent
kernel checking of 25 model, guard-shape and compatibility modules also
passes.

The original checker integration audits covered 131 results without additions to
the existing reflection/checker assumptions; focused independent kernel
checking covers the integration and public checker modules. The fifteen
compact-node, twelve constructor-interpretation, eight Template inference/
view controls, and actual large-payload JSON controls pass. The earlier
74-result core audit also remains a checked milestone.

Earlier registration milestones passed focused Common, PCUIC, Template
and SafeChecker builds, including
17 PCUIC controls, 23 Template registration controls, and 16 lift/erasure
controls. The latter cover nested lifts, recovery of complete Nat/Bool
constructor views, wrong recursive families, and attempts to fake the field
with a source variable or an applied/instantiated family. Independent kernel
checking passed for the new view/adapter modules and case-progress proof
against their compiled dependencies, with separate `-norec` arguments.
The earlier recursive Common check also passed. Source build coverage
accounted for all 828 Rocq sources at that milestone.
Assumption audits of 138 results add no assumptions beyond the existing
reflection and environment-checker baselines. Twelve further controls cover
exact recognition and declarative typing of constructor interpretations.
The 35 new interpretation/recognition/acceptance results also pass assumption
audits against the same three baselines without additions. Independent
per-module kernel checks passed for all four new modules.

Accelerated arithmetic remains a separate extension and must verify operation
bodies or registration proofs. Compact unquotation into Rocq's kernel is
also outside this checker/importer representation; this change does not add
a kernel primitive for natural literals.

# Carrier integration on fully-annotated-syntax

This integration selects Yannick Forster's standalone WP1 commit
`7ffd26c61eb8f72172f14c78671aa89f25b0fa2d` from `natlit-pr-fas`.
It supplies the binary carrier, operation specifications, Zarith realization
and differential tests. Literal AST nodes, operation registration and checker
acceptance changes remain separate; no prototype admissions are imported.

The shared directives now live in `pipeline/NatLitExtract.v`, which is loaded
by both `Driver.v` and `NatLitNative.v`. `NatLitRef.v` extracts the Rocq
reference separately. The test target needs only utils/common and the OCaml
Zarith package, and is included in `make all-local`:

```sh
opam exec --switch=rocq-dev -- ./configure.sh local
opam exec --switch=rocq-dev -- make natlit-tests
```

On the integration tree, the standalone differential suite passed 447,734
checks. All 29 carrier lemmas and reflection instances are closed under the
global context. The historical WP1 notes and validation below refer to the
original upstream commit.

# NatLit implementation log

## WP1 — carrier and extraction

Done:
- `common/theories/NatLit.v` (220 lines, registered in `common/_RocqProject.in`):
  `natlit := NatLit (n : N)`, `to_N`/`of_N` with round-trip and injectivity
  lemmas, the operations through `N` (`succ add sub mul div modulo gcd land
  lor lxor shiftl shiftr pow eqb leb`, each with its `to_N_*` lemma),
  `pred_view` with its spec, `bits := N.size`, the caps (`nat_max_bits = 2^30`,
  `nat_max_count = 2^32`, `fits`), `nat_op` (14 binary operations, NoConfusion,
  EqDec, `ReflectEq`), `nat_result`, `nat_op_eval`, `succ_checked`,
  `nat_op_checked`, and `nat_op_checked_spec`, `succ_checked_spec`,
  `shiftr_large`. No axioms or admits.
- `pipeline/Driver.v`: `Extract Inductive NatLit.natlit => "Z.t"` plus 19
  `Extract Constant` directives (Zarith directly for succ/add/mul/gcd/land/
  lor/lxor/eqb/leb, `pipeline/natlit_glue.ml` (69 lines) for to_N/of_N
  (linear, no stack growth), sub (truncated), div/modulo (by 0 gives 0 / x),
  shiftl, shiftr (0 when the count is at least the number of bits), pow,
  pred_view, bits).
- `pipeline/Inputs.v` extracts the NatLit functions as well; `pipeline/Makefile`:
  `PKGS` gains `zarith`, `SHELL_ML` gains `natlit_glue.ml`, new targets
  `extracted_ref/natlit_ref.ml` and `natlit_tests.exe`, the latter run by
  `make test`.
- Differential test: `pipeline/NatLitRef.v` (16 lines, does not load
  Driver) extracts the same functions plainly into `extracted_ref/`;
  `pipeline/natlit_tests.ml` (196 lines) compares all 19 realized functions
  plus `fits`, `succ_checked`, `nat_op_checked` (all 14 ops) with the
  reference on 0, 1, 2, 2^32-1, 2^32, 2^63-1, 2^63, 2^64, 2^100 and 120 seeded
  random values (all pairs), plus shift/pow counts up to 257; against the
  mathematical value for div/mod by 0, truncated sub, gcd 0 0, shifts by
  2^32..2^100, pow of 0/1 to huge exponents, and the caps at their exact
  boundaries (2^30-bit numbers). 447734 checks, 0 failures, ~20 s.
  Mutation check: breaking `modulo x 0`, `shiftr` large counts, or `bits`
  in the glue gives 1008 / 1443 / 134 failures.

Deviations:
- The plan speaks of both "15 ops incl. succ" and a "14-element
  enumeration". `nat_op` has the 14 binary operations; `succ` is the
  constructor and has its own cap, `succ_checked`.
- `pipeline/NatLitRef.v` registered in `tools/check-build-coverage.py`
  (the coverage check rejects unregistered .v files).
- Extracted names: positives are `Rocq_xI/Rocq_xO/Rocq_xH`, N is `rocq_N`;
  `land/lor/lxor` extract as `rocq_land/rocq_lor/rocq_lxor`.
- The plain extraction makes `natlit` a type alias of `n` (singleton
  inductive), so the reference really computes with `N`.

Build: `make -k -j24 all` exit 0; `make -k -C pipeline test` exit 0
(runtime tests, natlit_tests, run_tests.sh failures: 0, streaming
differential PASS); checker.exe links libgmp (zarith).
