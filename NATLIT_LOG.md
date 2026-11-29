## Current verified arithmetic status

The production declaration checker now includes checked worker registrations
for `Nat.div` and `Nat.modCore`, the actual public `Nat.mod` wrapper, right
shift, `Nat.gcd`, and bitwise `Nat.land`, `Nat.lor`, and `Nat.xor`.
Registration validates the imported implementations with the frozen
reference checker before binary evaluation. Actual division typeclass prefixes
use the complete checked inference path; their instance is part of the checked
function, not a name-based authorization.

The public remainder proof handles zero input, divisor zero, the smaller-input
branch and the call to the independently certified remainder worker. The
finite decision-frame proof keeps its SProp proof argument opaque and reduces
only the enclosing Nat-valued handler. Evaluator soundness, totality and
weakening use the existing checker assumptions.

Bitwise registration validates the actual measure worker, division and remainder
dependencies, recursive proof mapper, zero-left/right and positive equations,
finite parity decisions, four recomposition boundaries and public entry.
The numerical proof derives each recursive step from those certificates and
proves the independently sufficient counter computes the binary bitwise result.
The gcd registration also certifies the actual eager counter, its Boolean frame,
initial bound proof and public entry. The sufficient-counter worker theorem
then yields the compact gcd result.
No new public mathematical premise or SProp proof-body reduction is introduced.

The earlier checkpoints below retain their validation results and limitations
at the time they were recorded.

Validation of `dd19b99fa`: the actual root pipeline and legacy declaration/
Prop regressions compile; 48 numeric and 28 Boolean real-Lean/adversarial cases
pass. A combined audit of 98 theorem references adds no assumptions against the
existing baseline. All 24 changed theory modules pass independent kernel checks
with one `-norec` per module. The dependent substitution and finite-equation
instantiation helpers are checked preparation; they do not enable the seven
remaining operations.

Finite conditional validation is now implemented in
`TemplateNatBooleanFrameValidation.v`. It checks the actual proposition-code
functions and the Nat-valued frame body, discovers an opaque argument in each
Boolean boundary result, independently checks that argument's type, and checks
both data equations with the reference runner. Soundness ties both equations to
one checked Source body; totality and dependent instantiation are proved. The
private inferrer uses the complete term checker with a syntax-preservation
check, so cases are supported without weakening the exact-erasure contract.
These certificates are now connected to the registered fuel-worker steps in
`TemplateNatWorkerNumerical.v`; none of the seven remaining runtime shortcuts
is enabled by that mathematical connection alone.

The finite-frame increment passes nine operational controls: accepted body
typing, independently typed opaque arguments, genuine two-branch registration,
rejection of unconditional handlers, and rejection of an ill-typed discovered
argument. These fixtures make operational claims, not environment-typing
claims. Standard builds and five independent per-module kernel checks pass;
a combined audit of 42 theorem references introduces no assumptions beyond
the existing checker baseline. Source coverage accounts for 881 Rocq files.
The execution tests use finite reference graphs rather than computing the
definedness proposition of a partial fixed point.

Next validation dependency: Lean's `Nat.decLe` is built from `Nat.ble` and a
proof-producing decision wrapper, and `Nat.decLt n m` uses `decLe (succ n) m`.
The wrapper must be certified at its two Boolean input cases, with its actual
proof maps checked at their proposition types. This can use the already checked
Boolean evaluation without reducing proof bodies. Those executed certificates
must then discharge the actual fuel-worker step contracts and entry conditions.
Division/remainder unlock the halving required by right shift and bitwise
workers; gcd additionally needs its actual remainder-based worker validation.
Neither a mathematically equivalent flat recurrence nor a private hypothesis
record discharges this obligation.

## Historical four-operation milestone (`2caa06222`)

Natural addition, truncated subtraction, multiplication and exponentiation can
now use the existing Zarith/GMP operations during constant-declaration
conversion checks. Both operands must have finite arithmetic recipes with
closed, typed implementations. The checker validates generic defining equations
against the actual imported functions and helpers using a frozen reference
runner. Names select candidates; types or names alone never authorize arithmetic.

Addition checks its zero/successor equations. Multiplication independently
validates addition, exponentiation independently validates multiplication and
addition, and subtraction independently validates the actual predecessor.
Every dependency is checked at its actual declaration in the current prefix.
A failed registration preserves ordinary reduction, including the genuine
behavior of a forged same-name function. This is definitional equation checking,
not reflection of imported equality proofs or sampling of numerals.

`CertifiedShortcut` proves that proposed answers belong to the reference graph
and that the accelerated runner refines that graph. Computational Drivers are
separate from certified Backends, allowing ordinary inference, staged checking,
constant correctness/completeness and export metadata to retain their contracts.
The primary constant check is accelerated; accepted eta export plans are still
reconstructed by the reference runner. Requests without arithmetic recipes
bypass validation. Proof-irrelevance precedence and SProp opacity are preserved.

The GMP guards retain the existing result-size and exponent-count bounds.
At this historical milestone, division, remainder, gcd, Boolean comparisons and
bitwise/shift operations still used ordinary reduction. Current scope is listed
in the work-in-progress section above; no unchecked hooks were introduced.

`pipeline/fixtures/lean/VerifiedArithmetic.ndjson` contains actual Lean 4.34.1
implementations, including generated recursor helpers. The durable
`test_verified_arithmetic.py` checks 36 dependent-conversion cases: million-sized
and 4097-bit operands, nested arithmetic, wrong results, forged same-name bodies,
forged addition/multiplication/predecessor dependencies, and correct ordinary
fallback results. It runs as part of `pipeline/run_tests.sh`. No external Lean
installation is required for these regressions.

The combined assumptions audit covers 123 theorem/factory references, including
proposal soundness/totality, the four operation validators and evaluator, runner
refinement, constant correctness/completeness and public import/kernel soundness.
It adds no assumptions relative to the existing checker baseline.

Final validation: full Common and PCUIC builds; all 187 typed-SafeChecker
modules (excluding the separate almost-untyped checker); 39 independently
kernel-checked changed modules, each checked with its own `-norec`; 447,734
carrier/Zarith differential checks with zero failures; and the complete
pipeline/import suites with zero failures. The only optional external-reader
skip is the pre-existing absent `lean4export` dependency. All 36 new actual-Lean
and adversarial cases run without skips. Source coverage accounts for 858 Rocq
files (847 in `make all`, six additional `all-local`, five external arena).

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
assumptions. At the literal-only milestone no arithmetic hooks were installed;
the separately verified arithmetic stage is documented at the top of this log.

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


### Reference-preserving worker discovery and dependent transport

The next worker-registration layer can now record a conditional encountered by
an unchanged reference reduction. `ObservedRecursion` preserves heterogeneous
callback answers and guards; its graph and partial-run theorems show that an
observation changes neither the answer nor reference termination. The worker
observer records candidate `dite` calls with a closed inductive result head;
that syntactic filter does not establish the result type or an equation. A name match or a
recorded call is never an arithmetic certificate.

`PCUICNatBooleanFrameTransport` replaces the frame's Boolean argument by its
certified constructor value while retaining the same opaque proof maps and
handlers. It derives both the related six-argument substitution and the typed
five-argument boundary substitution. The Source frame corollary therefore
uses the original typed arguments and actual Boolean conversion; callers need
not provide a separate boundary-typing certificate.

`TemplateNatWorkerEquation` independently validates an open context, checks
both endpoints at the actual Nat type, and checks their equation with the
frozen reference runner. Acceptance yields actual Source terms, their typings,
exact erasures and conversion; totality uses the existing checker resources.
It is a conservative private checker, not an activated arithmetic rule.

A run on actual Lean 4.34.1 `Nat.div.go` found its genuine
`dite Nat (y <= x) (Nat.decLe y x)` and its recursive bound lemma. The private
checker now certifies the generic division and remainder successor equations
and their entry equations; forged zero equations reject. The earlier refusal
was in the diagnostic harness: it omitted the implicit zero universe level,
so the polymorphic `dite` instance failed validation. The new
`arithmetic_worker_environment_check` derives ambient levels and constraints
exactly as declaration checking does. Its Source soundness and totality are
proved from actual environment translation. Seven operational universe tests
cover implicit-zero availability, real polymorphic constant inference,
unavailable levels and wrong instance arity.

`TemplateNatFrameArguments` independently checks dependent frame arguments.
Acceptance yields a genuine typed Source substitution, including opaque proof
maps, and a typed instance of the same checked frame body with exact raw
erasure. Worker certificates likewise support arbitrary typed instantiation
and Source/raw substitution correspondence. Neither these certificates nor
an observation alone licenses GMP evaluation. Deriving the mathematical
fuel-step contracts and connecting them to runtime registration remains open;
division, remainder, gcd, right shift and the three bitwise operations still
use ordinary reduction.

`test_verified_worker_equations.py` builds a temporary extracted validator
against the checked libraries; it never replaces the checker. Its actual Lean
4.34.1 fixture covers `Nat.div.go`, `Nat.modCore.go`, their division/modCore
entries and generated helpers. Twelve open-equation controls include four
reflexive and four forged negative controls. Three further controls certify
the real `dite`/Bool-equality decision frame and its dependent arguments, reject
an ill-typed proof-map argument, and reject a constant forged frame. The test
is part of `pipeline/run_tests.sh`; no sampled arithmetic result is used to
authorize an operation.

The earlier `89b6d1e9e` checkpoint passed the standard observer/transport/Source builds, five
heterogeneous/guard observer controls, three discovery controls, and the nine
existing finite-frame operational controls. Seven affected modules passed
independent kernel checking with separate `-norec` options. A combined audit of
27 theorem references introduced no assumptions beyond the existing checker
baselines. Build-source coverage accounts for 886 Rocq sources. No arithmetic
entry point or runtime verdict was changed by this checkpoint.

The environment/argument-certificate increment passed the full rebuilt
repository Pipeline suite (`failures: 0`), including all fifteen new
worker/frame controls. A combined 42-reference assumptions audit added
nothing to the existing baselines. `TemplateNatWorkerEquation`,
`TemplateNatWorkerUniverseTests`, and `TemplateNatFrameArguments` passed
independent kernel checking with separate `-norec` arguments. Standard
focused builds, Python compilation, whitespace checks and 888-source coverage
passed. The initial full-suite attempt used an older extracted executable
and timed out on left shift; rebuilding the actual repository executables
and repeating the full suite eliminated that stale-artifact failure. These
checks do not claim the seven remaining runtime shortcuts are implemented.

### Composing the checked worker equations

`TemplateNatWorkerConversion` retains squashed witnesses of actual PCUIC
conversions at Nat, together with exact raw erasures. Existing typed erasure
coherence composes independently inferred middle terms without equating their
cached annotations. The relation has derived symmetry, transitivity,
argument-substitution and successor congruence, and realizes a result as an
actual typed conversion to a compact literal. Executed open-worker
certificates and finite decision-frame certificates feed this relation.
`arithmetic_worker_equation_check_sound_in_context` can pin acceptance to an
already well-typed Source context with the same erasure; it changes no program
or callback and assumes no new checker resource.

The division/remainder induction and entry composition now work with
Prop-valued step contracts. This matters because the independently checked
Source witnesses and opaque proof arguments remain squashed; registration
must not manufacture an unsquashed pointwise conversion oracle. The induction
uses the existing Lean worker counter mathematically, introduces no checker
evaluation fuel, and never evaluates a proof body. Zero-divisor entries are
covered explicitly.

These theorems are **conditional on registration deriving the actual step and
entry contracts**. That derivation and the seven runtime shortcuts remain
unfinished; the new relation is not a conversion rule or a license to enable
GMP evaluation. Standard focused builds passed, as did the fifteen actual
worker/frame regression controls, independent checking of three affected
modules, and a combined audit of 57 theorem references with no added
assumptions. Coverage accounts for 889 Rocq sources.

### Dependent worker descriptors and typed step instantiation

`PCUICNatWorkerSignature` constructs the five-assumption division/remainder
worker signature from an independently typed bound predicate and zero. It
proves the context and product sorting, fully annotated worker application,
actual argument substitution and open successor-step application typing.
Conversion of numeric predicate arguments retypes the identical opaque proof;
its body is never reduced.

`TemplateNatWorkerFunction` checks both the actual bound predicate and actual
worker with the frozen, complete, exact-erasure-preserving inferrer. Accepted
execution supplies Source typing and erasures internally. Its combined
signature/candidate-equation checker pins the equation certificate to that
same Source step context. Soundness, totality and instantiation at actual typed
arguments are proved. The typed-erasure conversion relation now also supports
finite typed substitution into arbitrary wellformed target contexts.

Fresh extraction tests both real Lean workers, rejects a wrong-arity function
and wrong bound-predicate type, and deliberately accepts a constant-zero
worker's dependent type. That same implementation fails its step equation and
the combined check. Both genuine division/remainder combined checks pass.
These controls keep signature typing distinct from arithmetic authorization.

This still does **not** derive the numerical recursive-step contract from an
arbitrary candidate RHS. Registration must connect the RHS to the certified
Boolean frame, actual recursive call and proof-map dependencies. All seven
remaining runtime shortcuts stay disabled until that derivation is complete.

### Typed worker signatures and recursive-bound arguments

The worker registration layer now checks a complete dependent signature using
an independently checked `Nat -> Nat -> SProp` bound predicate and fixed native
zero. Its accepted witness retains actual Source predicate/worker typings and
exact erasures. A combined check validates a candidate successor equation under
that same canonical Source context; typed substitutions give point instances.
A constant-zero function remains a positive typing control and fails the genuine
worker-step equation, so signature acceptance alone cannot enable arithmetic.

The actual `Nat.div_rec_fuel_lemma` also passes independent dependent function
checking. Its arguments are `x`, `y`, fuel, positive-divisor proof, branch proof,
and the original fuel-bound proof. The Core application theorem substitutes
these arguments into the result proposition, yielding the bound on the actual
subtraction call at predecessor fuel. The same proof term is retained; no proof
body is evaluated and no numerical inequality is inferred from its existence.
The corresponding raw application erasure is proved. A wrong-arity bound helper
is rejected by the extracted regression.

Validation of this increment: focused standard builds; 28 freshly extracted
actual-worker, signature, bound-map and frame controls; six independently
checked modules; a combined assumptions audit over 97 theorem references with
no additions; and coverage of 893 registered sources. These checks retain the
existing mathematical and checker resources.

This still does **not** activate division, remainder, gcd, right shift, land,
lor or xor. The missing connection is a registration theorem deriving the
numerical worker-step contract from the checked decision-frame arguments,
recursive-call shape and bound map, followed by the actual entry certificates.
The existing conditional worker-correctness theorems are not a substitute for
that derivation.

The regressions also build the division and remainder successor right-hand sides
by capture-avoiding instantiation of the independently tested Boolean frame.
The unchanged reference checker certifies both complete open equations. This
confirms their syntactic compatibility with the real workers, while the
registration-to-numerical-contract theorem remains to be implemented.

### Joint worker-dependency validation and recursive argument conversion

`TemplateNatWorkerDependencies.v` now validates the dependent worker, its bound
predicate, the order predicate, the predecessor/subtraction implementations and
the actual recursive-bound mapper in one frozen-reference computation. The
predicate checker uses complete inference with the existing exact-erasure guard;
this is necessary for the actual eta-expanded inductive `Nat.le` predicate.
Accepted checking yields one Source record retaining every typing, erasure and
the independently proved predecessor/subtraction laws. Soundness and totality
are proved from the existing checker resources. The record is a dependency
certificate, not a division or remainder certificate.

The recursive-call theorem derives subtraction's binary result from those
executed laws. It constructs the actual dependent bound-map application, retypes
that unchanged proof at the proposition about the binary difference, and proves
conversion of the recursive worker call to the call on that difference. No
numerical inequality follows from proof existence, and no proof body is reduced.
The Core argument/substitution and application lemmas retain full annotations.

Validation: 38 fresh extracted controls, including both actual dependency sets
and rejection of an identity predecessor, projection subtraction, wrong-arity
mapper and non-proposition-valued order function; eight separately checked
modules; a combined 113-reference assumptions audit without additions; focused
standard builds and source coverage. These are a new increment beyond the
preceding signature/bound-map validation counts.

The seven outstanding shortcuts remain disabled. The missing registration
connection is now the pointwise branch selection: instantiate the independently
checked Boolean frame and the generic worker equation in the same typed
context, connect its selected handler application to the recursive-call theorem
above (or the stopping value), and derive the numerical step contract. The
existing entry-composition theorem can then be applied. A checked dependency
record or candidate successor equation alone still cannot enable GMP division.

The canonical positive handler is also typed, including weakening of the two
surrounding opaque proof arguments under its new order-proof binder. Its erasure
is the actual lambda containing successor, recursive call, subtraction and the
six-argument bound mapper in the correct positions. The Nat-valued handler-beta
lemma substitutes the chosen proof into that lambda without reducing the proof.
The final 113-reference audit and eight-module kernel check include these
handler lemmas. The dependent finite-frame branch-selection connection described
above is still required; no new runtime operator is enabled by this checkpoint.

### Selected handlers and proposition-code conversion

`TemplateNatWorkerBranch.v` derives the actual selected opaque argument, its
instantiated proof-domain sorting, and the selected Nat handler's typing from
one finite-frame boundary certificate and the original six typed arguments.
It also derives the exact raw selected-handler equation. The handler-beta
lemmas reconcile independently inferred annotations with typed erasure
coherence and reduce the enclosing Nat-valued lambda; they substitute the proof
argument without inspecting or reducing its body.

Predicate presentations need not have identical syntax. For example, an
eta-expanded order function applied to two arguments and its beta-reduced
inductive code differ syntactically. `TemplateNatWorkerCodes.v` independently
checks both endpoints as proposition **codes** at `tSort sSProp`, then compares
those codes with the frozen reference runner using the Type1 comparison sort.
Consequently proof irrelevance cannot justify the code equation. Successful
checking retains actual Source sorting, erasures and conversion; its soundness,
totality and realization at independently typed endpoints are proved. Existing
sort/instance specifications and checker resources suffice.

The checked-handler theorem uses that actual code conversion to retype the
same selected proof and handler, and connects the frame to substitution into
an arbitrary actually typed Nat-valued handler body. A stopping-value corollary
returns a compact literal. Context conversion similarly transports the handler
body across the proof-domain conversion. No new conversion rule or public
mathematical assumption is introduced.

Validation: five operational controls accept identical/beta-equivalent codes
and reject distinct opaque codes, proof terms offered as codes, and disabled
SProp checking. Fresh temporary extraction passed all 40 actual-Lean worker,
dependency, frame and code controls, including beta-equivalent actual Nat.le
codes and rejection of Nat.le versus Nat.lt codes. Focused standard builds,
three separate independent module checks and a combined 134-reference
assumptions audit passed without additions. Source coverage accounts for 897
files.

This still does not activate the seven outstanding arithmetic shortcuts.
Registration must construct the concrete selected-handler/body and code
certificates, link the checked generic worker RHS to them and the canonical
recursive-call conversion, and thereby discharge the numerical step/entry
contracts. The new generic branch theorems must not be treated as those
registration results or as caller-supplied authorization.

The specialization in `TemplateNatWorkerPositive.v` now connects division's
canonical positive handler to that generic selected-handler theorem. The
Core body-typing lemma exposes the actual Nat-valued lambda body. Erasure and
substitution lemmas retain the exact worker, subtraction and mapper calls.
`arithmetic_worker_selected_positive` returns the selected order proof, the
same mapper application's typing at the binary-difference bound, and actual
typed-erasure conversion from the selected frame to successor of the recursive
worker call on that binary difference. It derives this using the independently
validated subtraction/dependencies; no inequality is inferred from possession
of a Source proof.

After this specialization, focused standard builds and independent checking
of seven affected modules passed. The expanded combined assumptions audit
covered 140 references with no additions. Source coverage accounts for 898
files after registering the positive-handler module. The final fresh 40-control runtime
run covers the unchanged code-checking programs and all earlier actual worker,
dependency and decision-frame controls. Concrete registration still must
supply the checked frame/body/code instances for the generic worker equation
and compose the stopping and recursive branches into the numerical step
contract before a division shortcut can be enabled.

### Joint worker registration and dependent point instantiation

`TemplateNatWorkerRegistration.v` now checks a single untrusted request for
its actual dependencies, generic less-equal equations, both decision-frame
cases, dependent frame arguments, and the generic worker equation. The
recursive handler and stopping expression are constructed by the checker;
quotient and remainder roles have different schemas. Soundness retains all
actual Source witnesses in one certificate, with the step equation pinned to
that dependency descriptor's canonical Source context. Totality composes
only the frozen reference checks.

The certificate also derives typed point substitutions for the generic step,
the six dependent frame arguments, and the same checked frame body. Closed
telescope types are preserved under argument substitution; opaque proofs
are substituted without normalizing their bodies. No caller supplies a
pointwise argument certificate.

A fresh extracted validator passes 55 actual-Lean positive/negative controls,
including both roles, switched-role rejection, a well-typed but false Boolean
comparison, malformed comparisons, forged frames/maps and a correctly typed
constant-zero worker. Four affected modules pass independent kernel checking. The expanded
146-reference combined assumptions audit adds no assumptions and covers the
new registration and instantiation results.

At checkpoint `fdb0eeabb`, connecting the instantiated frame to the selected
branch and deriving the numerical step contracts were unfinished. The next
section records those proofs. Runtime activation remains unfinished and the
production acceleration list is unchanged.


### Numerical correctness derived from accepted worker registration

`TemplateNatWorkerPoint.v` now derives the actual binary less-equal comparison,
selected dependent frame, proposition-code agreement, and canonical recursive
or stopping handler from the same registration certificate. The concrete
step equation is instantiated at typed arguments and composed with those
branch equations. The constructor successor used by the generic Lean schema
is reconciled with compact successor fuel using an actual related dependent
substitution; the identical opaque bound proof is retained.

`TemplateNatWorkerRemainder.v` supplies the parallel handler whose result is
the recursive value directly. `TemplateNatWorkerNumerical.v` therefore derives
both private step contracts internally and proves that every bounded actual
registered division/remainder worker call converts to its mathematical binary
result. The caller does not supply a step-equation oracle. Fully annotated
Source application typing and typed-erasure coherence connect that result to
the actual worker function. Numerical induction is a proof, not evaluation
fuel in the checker.

`PCUICNatWorkerEntry.v` and `TemplateNatWorkerEntry.v` type and independently
check the actual initial-bound mapper. Initial-worker correctness constructs
that mapper's proof argument, transports its assigned proposition across
successor-fuel conversion, and derives the numerical bound independently of
the proof. No SProp proof body is evaluated or used as evidence of numerical
truth.

The fresh extracted worker suite now checks the actual division and remainder
entry decision-frame equations as well as the successor equations, and checks
the genuine initial-bound mapper against wrong-arity and wrong-result controls.
This increment still does not install a runtime division/remainder shortcut:
registration of the public entry functions and its runtime factory remain,
as does the extra public `Nat.mod` wrapper. The other five operations remain
ordinary reduction. No additional GMP operation is claimed by these theorems.


Validation of this numerical-worker increment: focused standard Core/Source
builds, seven independent module checks (one `-norec` each), a combined
189-reference assumptions audit with no additions, and 60 fresh extracted
actual-Lean positive/negative controls pass. Source coverage accounts for
905 files. The runtime controls validate registrations and initial-map types;
they do not claim that the production evaluator executes division or remainder
through GMP yet.


### 2026-11-13: activate checked division, public remainder and right shift

The production declaration checker now proposes compact division, core/public
remainder and right-shift results through a certified worker backend. It checks
the actual dependent worker, initial bound mapper, entry handlers and entry
equation against the frozen reference checker. Public remainder additionally
checks its zero/successor wrapper equations and dependent decision frame.
The numerical proof handles zero divisors and the smaller-input branch.
SProp proof arguments stay opaque throughout the data-conversion proof.

Overloaded division and remainder require the complete inference path for
their actual instance applications; the older inference path rejected those
prefixes and silently left huge examples to ordinary reduction. The new worker
function validator has its own correctness/totality proofs. Names select
candidates only; forged workers, wrappers and instances fail validation,
and their genuine behavior remains available through ordinary fallback.

Final validation passes: normal Pipeline executable/quoted-test builds; the
complete pipeline suite (zero failures); 59 dependent-conversion controls;
18 independent module kernel checks; a 62-reference assumptions audit with
no additions; 447734 native arithmetic differential checks; 1001 compact
bytestring samples; and 311 streaming/original-reader comparisons. Actual
4097-bit `/` and `%` through Lean instances complete in roughly 1.6--1.7s,
including fixture import. The genuine Lean fixture source is retained in
`pipeline/fixtures/lean/VerifiedArithmeticInterfaces.lean`.

Gcd and bitwise and/or/xor are still uncertified runtime operations. The
existing numerical implementations do not authorize shortcuts for their
source functions; those require their own checked source schemas and
conversion proofs. This checkpoint does not claim all fourteen operations.

## Nat-measure workers: checked schemas and typed refinement

Continued the remaining gcd and bitwise work from the production
`0bcc56024` checkpoint. GMP shortcuts for these four operations are **not yet
enabled**.

Lean 4.34.1 compiles gcd through `WellFounded.Nat.fix.go`, specialized to a
`PSigma Nat (fun _ => Nat)` state. Its public entry supplies
`Nat.eager (measure state + 1)` and an opaque bound proof. The usual open
public gcd successor equation does not certify definitionally: recursive
entries choose different sufficient bounds. The actual bounded worker's
zero and recursive equations, and the public-to-worker entry, do certify.
The recursive proof mapper uses the actual checked `Nat.mod_lt`,
`Nat.le_of_lt_add_one`, and `Nat.lt_of_lt_of_le` declarations. Synthetic proof
binders must retain their irrelevant relevance annotation.

Added `PCUICNatMeasureWorker.v` for the four-argument dependent worker
signature: counter, two state values, opaque bound proof. It proves telescope
well-formedness, application typing, dependent substitutions, and transport
of the unchanged proof through certified data conversions.
`TemplateNatMeasureWorkerSignature.v` recovers actual typed bound and worker
functions using complete inference, with proved soundness and totality.
`TemplateNatMeasureWorkerStep.v` checks zero/successor equations in canonical
dependent contexts, pins their Source certificates to those contexts, and
instantiates them in arbitrary well-formed contexts.

`TemplateNatMeasureWorkerConversion.v` proves erased typed conversion to
compact gcd and each bitwise result from their private worker-step contracts,
including the sufficient initial counter. It uses numerical bounds
independently of proof possession. These contracts must still be derived
from the complete registered implementations; they are not new public
checker assumptions and do not authorize runtime proposals.

The genuine `VerifiedMeasureWorkers.ndjson` fixture exports gcd, land, lor
and xor from Lean 4.34.1 Init. Its regression suite checks 44 controls: actual
gcd worker equations and entry, each bitwise worker's two stopping cases and
entry, actual eager framing and its Boolean boundaries, dependent signatures,
and dependent gcd step registrations. Forged states, bounds, result types,
and binder relevance are rejected. A well-typed constant-zero worker is
explicitly accepted as a signature only, illustrating why the separate
numerical equation obligations remain necessary. The test is included in the
pipeline suite and reuses the existing extracted-validator builder.

Verification: the four new proof modules compile and pass independent kernel
checking; the assumptions audit covers 30 theorem references with no
additional assumptions. No SProp proof body is reduced and no admission or
axiom was added.

Next, in order:

1. Derive the gcd worker's private numerical contract from the checked step
   certificates, actual typed bound mapper, and independently certified public
   remainder implementation.
2. Connect the checked eager frame and actual certified Nat equality operation
   to the public entry's compact sufficient counter, transporting its bound
   proof unchanged.
3. Add exact gcd candidate reification, evaluator soundness/totality and large
   dependent-conversion tests, including forged bodies and genuine fallbacks.
4. Complete bitwise positive-step certification, including certified parity,
   halving and recomposition, then connect the three specialized entries to
   their already proved numerical contracts.


## Registered gcd worker computes the numerical gcd

The actual measure-worker registration is now complete, with soundness and
termination proofs in `TemplateNatGcdWorkerRegistration.v`. Acceptance requires
the dependent worker signature, independently certified public remainder and
its core entry, the actual typed recursive bound mapper, and both checked
worker equations. A quotient core is rejected. Names do not authorize a
shortcut.

`TemplateNatGcdWorkerNumerical.v` derives the private numerical step contract
from that registration. It instantiates the checked equations and bound
mapper, converts the actual remainder call through its existing certificate,
and transports the same opaque proof along the converted data arguments.
The sufficient-counter correctness theorem, initial-counter specialization,
and typed actual worker-call conversion to compact `N.gcd` are proved.
The validator uses rocq-partial; `fuel` in these lemmas denotes the imported
Lean worker's counter. Source SProp proof bodies remain opaque.

Validation:

- Targeted project build completed, including the refreshed worker and
  public remainder dependencies.
- All 50 genuine/forged measure-worker controls passed. Six new complete gcd
  registration controls cover the actual worker and rejection of a bad bound
  mapper, wrong remainder, wrong core, quotient core, and typed constant-zero
  worker.
- Independent kernel checking passed for all six measure/gcd modules.
- An audit of 56 theorem references, including the initial-counter corollary
  and typed-call theorem, found no assumptions beyond the existing baseline.

The first remaining task from the preceding checkpoint is closed. Gcd runtime
acceleration still needs the checked eager frame and actual equality operation
to convert its public entry's initial counter, followed by exact candidate
reification and evaluator soundness/termination. Bitwise positive-step
certification and entry integration also remain. The production proposer still
uses ordinary reduction for gcd and bitwise and/or/xor.


## 2026-11-13: certified public gcd acceleration and bitwise recomposition

The production worker evaluator now certifies and computes actual `Nat.gcd`
calls. Untrusted candidate generation recovers the imported public wrapper,
its Nat-measure specialization, packed state, recursive functional and initial
bound proof. It beta-substitutes only data lambdas. Independent validation
checks the actual worker, public remainder and core, recursive proof mapper,
initial proof and public entry equation. Names only select candidate schemas.

The eager-counter bridge is closed. A complete-inference unary validator
accepts the actual function and its eta expansion. Checked Nat-equality laws,
a typed Nat/Bool decision frame and both frozen boundary equations prove
that the actual eager counter preserves every compact Nat. The public-entry
proof transports the unchanged opaque bound proof to the compact successor
counter and composes the registered worker theorem with the checked entry.
Evaluator reification, soundness, termination and fallback include this path.
No SProp proof body is evaluated and no public mathematical premise is added.

A separate genuine gcd fixture keeps adversarial modulo tests meaningful:
gcd imports modulo-correctness lemmas, whose types would become invalid after
those tests deliberately replace modulo implementations. The dedicated gcd
tests cover 4097-bit inputs, zero cases, common factors, powers of two, wrong
answers, forged public functions and forged recursive functionals, including
acceptance of their genuine ordinary-reduction results.

Bitwise recomposition is also proved from independently checked addition and
four open Boolean boundaries of the actual Nat/Bool/Bool frame. Its numerical
result is twice the recursive result plus the selected bit. All three truth
tables certify; constant-zero results, forged addition, wrong domains and
wrong operation classifications reject. This certificate does not enable a
bitwise shortcut by itself.

Validation:

- The normal Pipeline checker and fixture-export executables built successfully.
- The full standard pipeline suite completed with zero failures, including
  59 division/remainder/shift/interface controls, 13 gcd conversion controls,
  and 76 measure/eager/entry/recomposition certificate controls.
- Independent kernel checking passed for 29 arithmetic and integration modules.
- An audit of 114 theorem references, including evaluator and final checker
  soundness, found no assumptions beyond the existing baseline.

Remaining: derive the positive bitwise-worker steps from checked actual
schemas, compose their sufficient-counter and public-entry proofs, then
activate and adversarially test `Nat.land`, `Nat.lor` and `Nat.xor` in the
production evaluator. Those three operations still use ordinary reduction.

## Production bitwise acceleration (2026-11-13)

The production worker evaluator now certifies `Nat.land`, `Nat.lor` and
`Nat.xor`, including the actual homogeneous and heterogeneous Lean operator
instances. Candidate construction preserves the supplied public function and
requested operation; familiar names only select untrusted schemas.

Registration checks the actual dependent measure-worker signature, independently
certified division and public/core remainder, recursive bound-proof mapper,
zero-left/right and positive worker equations, four recomposition boundaries,
eager initial counter, initial proof and public entry equation. Actual parity
is decidable equality after remainder by two. Its two reachable closed cases
are checked independently; the numerical proof establishes that those cases
exhaust the remainder image, avoiding the nondefinitional general successor
equality law. Source SProp proof bodies remain opaque.

The numerical bridge derives every recursive step from accepted certificates,
transports the same opaque bound proof across certified data conversions, and
proves a sufficiently bounded worker computes `N.land`, `N.lor` or `N.lxor`.
The public-entry theorem and evaluator soundness/totality use the existing
checker assumptions, with no added mathematical premise or admitted proof.

Validation completed: normal Pipeline checker/export executables; 57 dependent
bitwise-conversion controls against both fresh isolated extraction and the
normal executable, including 4097-bit operands, zero cases, mixed nested calls,
wrong results, forged public functions/recursive functionals/instances, and
genuine ordinary-reduction fallbacks; 35 independent module kernel checks;
a 163-theorem audit with no assumptions beyond the existing baseline; 447734
GMP differential checks; 1001 bytestring samples; and 323 streaming comparisons
with exact verdict, diagnostic and output equality. The default measure suite
also includes twelve complete-bit-entry acceptance/rejection controls.

All fourteen planned numeric/Boolean operation tags now have certified source
acceleration paths; ordinary reduction remains available when validation or
the existing evaluation guards decline a shortcut.

The full standard pipeline suite passed with `failures: 0`, including 59
division/remainder/shift/interface controls, 13 gcd controls, 57 bitwise
controls, and all 88 measure/eager/entry/frame controls. Existing parser
regression proofs also rebuilt successfully.

## Rebase over arity lifts and shared conversion (2026-11-14)

Rebased the complete native-arithmetic development onto
`fully-annotated-syntax` at `e8145d01ce7d50a209d15232060c60c3ba3e37ce`.
Both the upstream arity-lift/cumulative-inductive rules and the compact literal
rules remain in the syntax, typing, conversion, positivity and model proofs.

Literal metadata recovery now excludes an erased arity-lift head using a
structural guard derived from well-typed constructor-field sorting and the
existing normalization/injectivity resources. The regression distinguishes
matching erasure from a valid sorted recursive field; no new mathematical
assumption is imposed on the checker. Declaration checking uses upstream's
canonical views and full environment summaries.

The shared conversion frontend accepts computational drivers separately from
their refinement evidence. Ordinary drivers retain the upstream frontend;
certified arithmetic drivers execute their refined split oracle. Literal
unfolding normalizes its finite constructor view through a head request, so
upstream's quantitative repeatable-head invariant is preserved.

The checker/round-trip and set-model soundness builds passed. Independent
kernel checking passed for 43 modules; the 165-reference arithmetic assumptions
audit found no assumptions beyond the existing baseline.

Final rebase validation rebuilt all 17 affected set-model modules and the full
quoted typing/conversion positivity regression, plus worker universe, frame and
parser fixtures. Structural graph lemmas accept computational drivers directly;
semantic refinement remains in the correctness contracts. The fixture execution
tactics reduce the new routing projections without changing expected verdicts.

The normal checker/export executables and `make -C pipeline test` passed:
zero pipeline failures, all 59 division/remainder/shift/interface controls,
13 gcd controls, 57 bitwise controls, 88 measure/eager/entry/frame controls,
447734 GMP differential checks, and 327 streaming comparisons with exact
verdict/diagnostic/output equality. The isolated extracted checker independently
passed all 57 bitwise controls. Final independent kernel checking passed for
45 modules; the 165-reference assumptions audit found no additional assumptions.
All 24 original branch commits remain in order above fully-annotated-syntax
`e8145d01ce7d50a209d15232060c60c3ba3e37ce`.


## Production mutual import integration (2026-11-14)

Integrated the validated mutual adapter through `LeanImport`, `ImportUnified`
and the normal fused `LeanStream` reader. Family lookup now selects the actual
mutual member index, with its lookup theorem updated. Supported shared-layout
blocks become native Template mutual blocks and simultaneous native recursor
fixpoints; constructors, family inventories, parameter/universe layouts,
motives/minors and recursor rules are validated, and the ordinary public kernel
checker checks every emitted declaration. No temporary recursor signature escapes
as an axiom; generated definitions retain current definition heights and native
natural-literal support.

The fused parser carries a mutual registry and is proved exactly equal to the
batch importer, including later syntax/reference errors taking precedence over
resolution failure. Successful ordinary resolution selects the original importer
with exactly the same partial result. Existing ordinary admissibility and
conditional Lean round-trip guarantees are preserved. The extended pipeline
soundness/exportability proofs use the integrated importer; a general mutual Lean
read-back/source-translation theorem is not asserted.

The original unmodified CSLib `EvalExpr.below` / `below_1` closure (CSLib
`990e65a685bed413f43b139db900a36ad5322a10`, Lean 4.34.0, SHA256
`8236df30bdd7b5c5a9901077323297ce037a08b5a52bde66bf8dc0525544e1eb`)
now ACCEPTs through the normal public importer in 0.612 seconds and ACCEPTs on raw
replay. The 2,422,584,798-byte umbrella export was rechecked under a 24 GiB cap:
it DECLINED `nested mutual source blocks` in 449.282 seconds, peak RSS
3,812,480 KiB. Its first unsupported block is Lean.Compiler.LCNF Alt/FunDecl/
Cases/Code with two auxiliary nested recursors. Those nested-mutual layouts remain
a further translator extension; full CSLib acceptance is not claimed.

The focused runtime suite covers polymorphic two/three-family groups,
nonrecursive metadata, actual CSLib below, open mutual recursor equations,
ordinary-input compatibility, malformed inventories/flags/constructors/rules,
ill-typed recursor rejection, parse-error priority and public raw replay.
Independent kernel checking passed for all 10 affected import/pipeline
modules. The 191-reference assumptions audit found no additional assumptions.

The focused suite passed all 23 controls, including a mixed mutual registry and
an ordinary 4097-bit natural literal, with raw replay. The retained crafted
`mutual` fixture duplicates a family and omits recursors; its expected verdict is
now strict REJECT (1), rather than the old unsupported-input DECLINED (2).
All default runtime regression groups completed with zero failures on the rerun.

Final validation: the normal checker/export executables and full
`make -C pipeline test` pass, including 343 exact batch/fused streaming comparisons,
the default arithmetic/worker/entry regression groups, and 447,734 native
arithmetic differential checks. The separately rerun focused mutual suite passes
all 23 controls. Independent kernel checks cover 10 affected modules; the
191-reference assumptions audit reports no added assumptions.

### Container nesting in mutual imports (2026-11-14)

PCUIC's nested positivity criterion is unchanged. The importer now validates
shared nested counts, the complete primary/container recursor inventory, total
motive/minor counts and the actual major-premise constructor rules. Auxiliary
counts come from the supplied inventory before comparing source metadata, so an
oversized claimed count cannot allocate an oversized helper-name list.

The primary families remain one native mutual fixpoint. Container recursors are
closed using the existing nested-recursion helper construction inside that
fixpoint; independently exported helpers reference the completed primary block.
This preserves the kernel restriction that mutual fixpoint arguments belong to
one inductive block. It avoids mixing original families with Array/List majors
in a single recursive group, without weakening the typing or guard interfaces.

The genuine Lean 4.34.0 NestedMutual fixture has two polymorphic primary
families, three Array/List auxiliaries, five motives and nine minors. Open
constructor equations for both primary recursors and all three auxiliaries pass
Lean and the public checker, with public raw-environment replay. The focused
suite passes 32 positive/negative controls, including malformed inventories,
incorrect container rules, an ill-typed helper and an oversized nested count;
its output check also excludes escaped auxiliary signature axioms.

The actual four-family/six-recursor Lean.Compiler.LCNF closure resolves with the
new registry. Its import reaches the separate unsupported-string-literal path;
this result does not establish kernel checking of that entire closure. All 13
mutual groups in the pinned full CSLib export have consistent nested and
recursor counts, including the 12-primary/9-auxiliary Cutsat group.

The rebuilt main checker/round-trip proofs pass. Independent checking covers ten
modules; the 191-reference assumptions audit reports no additional assumptions.

Rechecking the same 2,422,584,798-byte umbrella export with the new importer
reached its 600-second wall limit without a verdict (24-GiB address-space cap,
memory-backed snapshot). This is a resource limit, not acceptance or rejection;
the prior early nested-mutual decline no longer short-circuits registry
resolution. Results and immutable checker metadata are saved externally under
/home/rocq4lean/cslib-nested-mutual-20261114.

Final validation passed: normal checker/export executables, full `make -C
pipeline test` (zero runtime failures), 447734 native-arithmetic differential
checks, 32 focused mutual controls and 347 exact batch/fused streaming
comparisons. The independently checked ten affected modules and the
191-reference assumptions audit also pass without added assumptions.

## Native literals with recursive conversion

Ordinary declaration checking keeps the recursive structural-argument-first and height-scheduled conversion frontend. A driver may provide an optional raw-term comparison probe. Arithmetic drivers first select supported syntax and validate/evaluate it with the frozen completed reference backend; the probe returns `None` on unsupported or declined cases, and ordinary conversion continues through the existing recursive frontend. The same hook runs at recursive ordinary requests, so arithmetic below binders is covered. The reference conversion worker never reads this probe.

The source capability contract proves every successful probe answer agrees with that reference worker and proves probe readiness for common-type values and type codes. Completed and staged drivers provide a trivial `None` probe. Arithmetic capabilities derive these laws from checked context/typing witnesses, existing numerical certificates, and the unchanged reference body; there is no separate trusted arithmetic oracle.

Compact unequal native literals are rejected before untyped predecessor expansion, after the existing proof-irrelevance precedence. Recursive speculation bypasses such pairs. Operational tests cover adjacent 4097-bit literals with zero recursive queries and the actual arithmetic driver falling back to shared-head congruence without exposing the head.

The pipeline harness requires consistent verdicts and process exit codes, and validates the verdict/exit status of accepted-output rechecks before comparing bytes. Its default test target includes the general importer suite, including huge and malformed numeric literals. Raw cast environment fixtures and concrete typed-PCUIC lifted-field proofs are deliberately separate: erased annotations alone cannot distinguish two identical raw inputs.

The existing GMP extraction realization remains trusted, and fast-path growth guards are not a global time or memory budget. Termination/productivity checking and the open normalization/injectivity metatheory are unaffected by this integration.

## Primitive string payloads and checked Lean strings (2026-11-15)

Started from the other agent's updated `fully-annotated-syntax` commit
`2c52623c889d84eeba1c441a5e11e013d531b153`, preserving its recursive
comparison and certified arithmetic routing. The importer reuses the existing
`PrimString.string` carrier, rejects capacity truncation and noncanonical UTF-8,
and proves valid scalar decoding and exact source-byte re-encoding. No new
kernel literal, primitive registration, extraction override or model case is
introduced.

Production string translation emits ordinary `Char.ofNatAux`/`String.ofList`
values with checked scalar/bound constants. A local dependent identity compares
actual projected bytes, mapped by a native list fixpoint to `List Nat`, against
the decoded payload. Wrapper inspection rejects SProp data and extra relevant
fields; validity proofs remain opaque. False helper implementations cannot
silently change bytes: regression controls reject their false claims and accept
their genuine zero/empty behavior. Closed reconstructed comparison witnesses
are cached only in an empty universe environment, with checked serialization
keys; key equality implies exact proposition equality. Generated constants have
bodies and computed definition heights.

Added independently checked numeral wrappers, size/scalar candidates and open
projection equations, together with worker arithmetic composition. Names and
record-field guesses only propose candidates; exact reconstruction, actual
inference and frozen reference conversion authorize each shortcut. The actual
Bool function and metadata are validated before a Boolean-head proposal is
used. Its conversion-to-constructor result yields an actual reduction and the
original reference head graph under the existing normalization/injectivity
contracts. Selected local execution is refined back to that graph in both
soundness and completeness; lazy speculation defers to selected heads. The
ordinary conversion probe and its reference contract are preserved.

The fused reader remains proved equal to batch import. Successful ordinary
canonicalization proves string-freedom, preserving the existing admissible
ordinary round-trip theorem. General Lean string read-back is not claimed;
checked output remains in the existing primitive-free model/export fragment.

The unmodified Lean 4.34.0 `Lean.Compiler.LCNF.Basic` closure now passes public
checking and raw replay, including its nested mutual block and parser strings.
Fixture SHA256:
`ecf4d25d29a3b3a9b5f583f3e53121f525d3c8f79198a8678f8bd16a8a9e0166`.
This does not establish acceptance of the complete CSLib umbrella export.

Known performance limits are retained explicitly as opt-in
`R4A_STRING_STRESS=1` cases. Mixed three/four-byte Unicode reached a 300-second
limit, and unequal String-record equality (`"Lean"` versus `"Leam"`) reached
180 seconds. These are timeouts, not accepted or rejected verdicts. The default
negative source-equation test rejects an incorrect exported UTF-8 byte list;
regular tests also cover constructor equality, two-byte UTF-8, NUL, malformed
UTF-8 and forged character/byte/string helpers. Codec proof tests cover all
scalar boundaries and one-to-four-byte decoding.

Validation completed at this checkpoint: normal checker/export executable
builds; all eight numeral-wrapper and eighteen default string controls,
including accepted-output replay; thirty-eight independent kernel checks; and
a 229-reference assumptions audit with no additional assumptions. Full pipeline
regressions are recorded below once complete.

Final validation: the complete pipeline runtime phase reported zero failures,
including 1001 bytestring samples, 447734 arithmetic differential checks, eight
checked-numeral controls, eighteen string import/replay controls, and the
existing arithmetic, mutual-import, worker and entry regressions. The streaming
phase initially exceeded its old 120-second budget on the genuine String
fixture with explanation enabled (which rechecks the input). A fixture-specific
300-second budget preserves every expected result; the full streaming rerun
passed all 355 cases with exact verdict/diagnostic/output equality. All 38
independent kernel checks and the 229-reference no-added-assumptions audit pass.

A fresh bounded check of the unchanged pinned full CSLib export
(2,422,584,798 bytes) reached 600 seconds under a 24-GiB address-space cap,
without stdout or a checker verdict. This is a resource limit, not acceptance
or rejection. Evidence is retained in
`/home/rocq4lean/cslib-string-import-20261115/result.json`. The smaller original
LCNF closure is accepted and replayed; full CSLib acceptance remains unproved.

## String routing and applied addition dictionaries (2026-11-15)

Selected WHNF requests now try metadata-only, argument-only congruence before
head execution. A declined comparison retains the certified selected executor.
Compact native-literal disequality is checked before consulting the selector,
including for an arbitrary driver. Recursive probe soundness and definedness
retain their existing theorem headers and hypotheses.

The UTF-8 encoder's applied `HAdd.hAdd` dictionary was declining the old
addition function inference after its division and remainder checks succeeded.
`TemplateNatAdditionFrameValidation` uses the existing certified, cast-aware
binary-function inference before checking the same frozen open addition
equations. Both arithmetic and worker evaluators use this validator. Numerical
hints still require independent typing and equation checks; the constructor
bridge and actual byte certificate are unchanged. The helper's soundness and
totality are kernel proved. The six-target audit of the probe/addition contracts, combined proposal and
concrete source contract prints the same 33 primitive assumption names and types as the reference checker
(accounting for the printer's `ListDef.list_compare` qualification).

The genuine `StringRouting` Lean export exercises a shared body recursing over
`2^128`, conversion under a binder, and ordinary fallback for unequal arguments.
The default string suite now also includes mixed three/four-byte constructor
and byte equations, a false final-byte equation, and scalar boundaries through
U+10FFFF, with raw replay of every accepted output. Streaming differential
controls include both the mixed-width and shared-head fixtures. The standalone
string harness raises its soft stack limit to the existing hard limit
(unlimited here); its per-process timeout remains 120 seconds.

With fresh Rocq extraction, independent public-checker measurements accept a
single three-byte character in 6.885 seconds, a four-byte character in 7.988
seconds, mixed `λ∃∀🎉` in 16.862 seconds, and scalar boundaries in 23.782 seconds.
All four had exceeded 120 seconds before the addition fix. Unequal whole-String
record equality (`"Lean"`/`"Leam"`) still reaches that limit and remains optional;
it is separate from the now-default negative UTF-8 byte-equation controls.
These changes do not establish full CSLib acceptance or general string source
read-back, and retain the existing guard, GMP and metatheory boundaries.

Named `UInt8.toNat` wrappers could leave a projection over an already exposed
constructor after candidate unfolding. Structural record cleanup now exposes
the open modulo candidate; the existing reference equation checker still
validates it. The genuine mixed-string byte equation accepts in 33.357 seconds.
Transparent source aliases are flattened only to their actual cached bodies
using the importer's existing symbol map; no per-declaration environment index
is added. This requires relevance, an empty universe instance, and a closed
context (monomorphic or empty polymorphic). `StringRouting` also exercises a
transitive alias.

The default mixed constructor equation uses actual `Char.ofNatAux` and checked
validity proofs, as the original two-byte fixture does. Its full genuine export
accepts in 42.658 seconds before the final alias-import rebuild. The original
fixture using ordinary character literals is preserved unchanged as
`StringCharacterStress.ndjson`: `Char.ofNat` reduction remains a separate
120-second performance limit, alongside unequal whole-String equality, in the
opt-in stress suite. Bare Unicode import and the source UTF-8 byte equation do
not require that ordinary-character-literal path.

### Certified worker operands in Boolean heads (2026-11-15)

This development is isolated on `worker-booleans`, based on
`a30954752`; it does not modify the parallel UTF-8 implementation.
`TemplateNatWorkerBooleanEvaluator` retains exact Boolean reification while
using the existing certified worker evaluator for both numeric operands.
`TemplateNatBooleanHeadProposal` composes those actual typed operand
conversions with independently checked Boolean function equations and the
existing constructor-reduction/reference-head proof. Division, remainder,
gcd, shifts, bitwise operations, addition and nested worker expressions can
therefore participate in `Nat.beq`/`Nat.ble` head evaluation.

Lean's actual exported `==` uses `instBEqOfDecidableEq`, whose general successor
equation need not be definitionally convertible. The worker Boolean validator
reuses the complete-inference, reference-checked parity contract for the two
closed `(0, 1)` and `(1, 1)` points. Its soundness theorem derives the actual
point conversion; other arguments retain the existing general Boolean-law
validator and ordinary fallback. No equation or implementation is trusted by
name, no new mathematical premise is introduced, and SProp proofs remain opaque.

The original, byte-identical Lean 4.34.0 `SparseBitTest.ndjson` now passes the
public checker. Its SHA256 is
`2b215b53fe09d9fb59d708c76ae81461ca323ea6abab01ab3513aa766f8dabfe`.
The focused suite passed all 43 dependent-conversion claims, including actual
decidable equality, 4097-bit operands, nested workers, wrong results, forged
comparison/worker bodies and genuine fallback behavior. The source theorem and
late malformed-input variants are also included in batch/fused differential
coverage. The normal checker/export executables build; 18 independent kernel
module checks and a 236-reference assumptions audit pass with no additions to
the established baseline.

Rechecking the original unmodified pinned CSLib dependency closures under the
same 180-second/8-GiB limits accepted all three previous sparse-matcher blockers:
`Network.Tr` in 47.394 seconds, `Cfg.Tr` in 49.964 seconds, and `CLL.Proof` in
148.921 seconds (concurrent runs). The inputs remain those from CSLib revision
`990e65a685bed413f43b139db900a36ad5322a10`, Lean 4.34.0. Evidence is saved in
`/home/rocq4lean/cslib-worker-booleans-20261115`; these closure successes are not
a complete CSLib acceptance claim.

Final validation: `make -C pipeline test` completed successfully with runtime
failures zero, all 43 new worker-Boolean dependent conversions, all existing
string/arithmetic/worker/entry regressions, 447734 native arithmetic differential
checks, and 359 exact batch/fused verdict/diagnostic/output comparisons. The
normal native executables, 18 independent kernel checks and 236-reference
no-added-assumptions audit also passed.

Rebased the worker-Boolean change onto `9cb8016ba` on
`fully-annotated-syntax`, preserving the UTF-8 routing/addition changes and
uniting all streaming fixtures. The combined normal executables and checker
proofs rebuild; `UntypedArithmeticRoutingTests` passes, all 43 worker-Boolean
and 23 updated string controls pass, and all 367 batch/fused comparisons agree
exactly. Independent checking passes 18 modules; the 236-reference assumptions
audit still reports no additional assumptions. These are validation results
for the combined rebase; the full pipeline run above preceded this rebase.

## Ordinary Char.ofNat and unequal strings (2026-11-15)

- Retain the original default arithmetic and Boolean evaluator contracts while
  parameterizing their internal numerical checks. A frozen earlier Boolean-only
  stage checks character scalar candidates against actual imported functions;
  it cannot invoke the character evaluator being certified. Invalid scalars
  retain actual zero behavior, including surrogate and huge invalid inputs.
- Preserve concurrent worker-backed Boolean evaluation from `39062e9c054`.
  Successors of worker expressions propose the actual open equation
  `S x = Nat.add x 1`; reconstruction, typing and reference equations remain
  independently checked.
- Exposed large dependent records reduce before typed arithmetic proposals.
  Byte-sized bounds retain their checked modulo recipes; advisory bound hints
  do not authorize values. This avoids both word-bound power expansion and
  unary byte arithmetic on negative string equations.
- Original ordinary-character constructor/UTF-8 equations, unequal ASCII and
  Unicode String equations, eleven scalar/huge-input boundary equations, and
  forged well-typed Char.ofNat controls now run by default, with raw-kernel
  replay of every accepted environment. The original exported stress fixture
  is unchanged. Streaming comparisons include original characters, boundaries
  and unequal strings.
- Existing guard, GMP, general read-back and full-CSLib limitations remain.
  No new arithmetic oracle, axiom or normalization assumption is introduced.

### Incremental Lean parsing, translation and checking (2026-11-16)

Added an opt-in `--incremental` entry on a separate branch based on
`667e9d3af`. The ordinary fused importer, batch equivalence and conditional
source round-trip theorem remain unchanged. The incremental reader calls its
consumer only at complete source declaration records, extends a persistent
symbol registry, and translates/checks output immediately when dependencies are
available. Forward references postpone a transaction; mutual/nested groups are
atomic. Only completed `st_decls` output, never temporary `st_globals`
signatures, reaches the checked prefix. Quotient output is buffered until its
registrations are complete; EOF forces unfinished output through checking.

The in-memory prefix stores raw and canonical checked declarations together with
an observation of the unchanged declaration checker. Extension checks only new
output; changed retroknowledge rechecks the accumulated raw prefix. The cache
refinement theorem produces an actual execution of the existing environment
checker. Accepted incremental runs therefore inherit its Source-environment
soundness under the same kernel certificate, and also have the existing fused
resolution result. This does not yet establish equality of batch/incremental
translation order or a new Lean source read-back theorem. Accordingly the entry
is opt-in and excludes the ordinary bisect/explain/back/reprint diagnostics.
Global ID tables remain retained. Remembered failures do not stop parsing; late
malformed input wins on completed runs, although expensive checking can delay
reaching it. The new algorithms use existing partial translation/checking and
structural input/declaration recursion, with no evaluator fuel or new axiom.

Validation: normal checker/export executables build; all 71 incremental cases
pass, including crafted verdicts, reversed forward references, genuine mutual,
nested, string and sparse fixtures, incomplete/complete quotient handling,
actual kernel-invalid typing, and late syntax/reference/metadata errors. Every
accepted test output is replayed through the ordinary raw checker. The existing
batch/fused differential passes all 376 cases with exact verdict, diagnostics
and output equality. Four modules pass independent `rocq check`; the 91-reference
assumptions audit reports no additions to the existing baseline.

On the original unchanged 2,422,584,798-byte pinned CSLib umbrella export, a
read-only instrumented copy first completes kernel checking after 1.208 seconds,
checks 219 emitted declarations by 2.197 seconds, and logs 944 checked by
109.995 seconds before the deliberate 120-second profile limit. This is early
prefix checking, not full-library acceptance. Same-executable paired checks of
private LTS accept in 1.67/1.72 seconds (ordinary/incremental), and Cfg.Tr in
49.39/48.44 seconds. FinFun reaches its 180-second limit in both modes; crypto
Commitment.Scheme reaches a separate 120-second limit in both. These limits are
inconclusive and individual proof costs remain. Evidence and immutable checker
hash: `/home/rocq4lean/cslib-incremental-20261116/report.json`.

The compact-carrier runtime also passes 1001 samples and all 447734 GMP
arithmetic differential checks. The final normal executable smoke check accepts
the genuine numeral fixture with the explicit incremental/read-back limitation
message. An unfinished quotient registration at EOF is an additional negative
regression: its earlier checked prefix must not be reported as acceptance.

## Share a proved declaration index (2026-11-16)

Global Template declaration lookup now has a derived persistent AVL index.
`TemplateDeclarationIndex.template_declaration_index_lookup` proves pointwise
agreement with the original newest-first list lookup for arbitrary environments,
including duplicate names and temporary signatures. The checker proofs retain
the definitionally visible list reference. The extraction-only equivalent-branch
selector uses the proved indexed implementation; a small typed OCaml ephemeron
cache shares indexes by exact physical identity of immutable environment lists.
It never supplies declarations or identifies environments by printed names.
Indexing the tail before adding the head preserves shadowing and shares indexes
between persistent prefixes. Changed and sibling environments remain separate.

The standalone differential/sharing tests exercise persistent prefixes, duplicate
and module-qualified names, temporary signatures, sibling environments, misses
and garbage collection. The new index proofs use only the existing primitive
types in their assumptions, with no new mathematical premise or axiom.

An isolated diagnostic linked the actual extracted proved AVL implementation
and the new sharing layer into the unchanged public checker algorithms. The
private List range helper's body checked in 44.845 seconds in the saved canonical
scope; that scope does not replay dependency proofs. The same diagnostic public
checker separately accepted the complete genuine helper export, replaying every
dependency proof, in 195.40 seconds (1,272,356 KiB peak RSS), and accepted the
original CSLib.FinFun closure in 297.26 seconds (1,667,252 KiB). Earlier list-lookup
runs exceeded the corresponding time budgets. These measurements are distinct
from the standard full-source rebuild and regression validation below.

The sharing callback additionally carries a Rocq equality witness to the exact
canonical AVL index for its environment; it is not an arbitrary map computation.
That witness erases at extraction. The indexed lookup is kept behind its query
argument so symbolic/Rocq execution of the reference does not eagerly build it.

After rebasing over `9734b685a` and preserving its incremental Rocq checking and
sort-polymorphic quotation changes, the normal checker/export executables and
quotation dependencies rebuilt successfully. A fresh separate extraction of
that production entry accepted the complete private List range helper closure
in 190.506 seconds and replayed its raw output in 191.417 seconds. The original
CSLib.FinFun closure accepted in 276.121 seconds and replayed in 167.341 seconds.
No dependency proof was skipped in either public check. The final sharing layer
passed 123,509 differential/sharing checks, independent kernel checking passed
25 selected modules, and the 96-reference assumptions audit found no additions.
The complete runtime regression result is recorded after its completion below.

Final normal-build validation passed `make -C pipeline test` with zero runtime
failures: 123,509 index differential/sharing checks; 1,001 compact bytestring
samples; 447,734 arithmetic differential checks; existing numeral/string/mutual,
worker Boolean, arithmetic and dependent-validator controls; 409 exact
batch/fused streaming comparisons; 71 incremental Lean cases with accepted raw
replay; and 119 incremental Rocq cases with exact outputs and accepted replay.
The combined build includes the upstream sort-polymorphic quotation and
incremental Rocq changes. Independent kernel checking passed 25 modules and the
96-reference assumptions audit added no assumptions. No typing, conversion,
guard or positivity rule was weakened.

### Keep native arithmetic through transparent unfolding (2026-11-16)

The private Mathlib `Nat.instLocallyFiniteOrder._proof_6` range certificate
normalizes polynomials whose constant-variable sentinel is 100,000,000. The
original timeout came from ordinary `Nat.blt` unfolding to recursive `Nat.ble`
while arithmetic operands still contained transparent aliases and projections.
No special case for the sentinel or `Nat.blt` is introduced.

Numeral candidates now follow actual Relevant constant bodies and declaration
order, including alias chains, and still require independent Nat typing and
frozen-reference conversion. Projection preprocessing traverses exposed data
fields and beta-applies actual Relevant projection-shaped getter definitions;
it does not trust getter names or unfold proof constants. The proposed numeric
result is checked against the original expression. Successor is certified from
the actual Nat constructor metadata directly, without requiring a separately
imported addition function. Bare alias candidates alone do not trigger numeric
conversion speculation on unrelated type constants.

Demanded computations containing compact numbers or actual numeral-alias
candidates are scheduled through the existing certified executor before
independent lazy-delta speculation unfolds recursive arithmetic. All answers
retain the existing reference-graph refinement; failed proposals still run the
reference body. Thus ordinary unfolding exposes the existing independently
validated `Nat.ble` operation instead of replacing the `Nat.blt` definition.

The genuine Lean 4.34.0 `NativeArithmeticUnfolding` fixture tests 100-million
aliases, alias chains, both pair fields, projected successors and surrounding
arithmetic. Its minimal prefix tests successors before any Nat.add declaration.
The imported fixture and ordinary raw replay pass in 0.211 seconds together;
changed aliases, false direct/projected comparisons and the wrong pair-field
claim all reject. Checker execution-proof fixtures retain their assertions and
explicitly reduce the computational backend projections. Final normal
executables build; the expanded full regression run is recorded below when it
finishes.

The original exported private Mathlib helper and all its dependencies already
passed an initial rebuilt public checker in 449.845 seconds and ordinary raw
replay in 561.007 seconds. These whole-closure times are distinct from the
39.760-second isolated body diagnostic using canonical dependency views, which
did not replay-check dependency proofs. The final snapshot is being measured
separately, with input/binary hashes and output replay retained under
`/home/rocq4lean/cslib-nat-interval-perf-20261116`.

The final snapshot accepted the unchanged 6,752,366-byte private Mathlib helper
closure, including its dependency proofs, in 547.242s; its checked raw output
also passed the ordinary checker in 474.342s. This is a complete public check,
not the earlier isolated-body experiment over canonical dependency views.
The five genuine unfolding/false-claim regressions pass in 0.21s for the
positive fixture; they include successors before `Nat.add` is imported. The
final independent check passes 22 affected modules, and the 96-reference
assumptions audit reports no additions. A regression found during development
required preserving existing specialized getter recipes: generic relevant
getter unfolding is now only a fallback when structural parsing fails. The
existing genuine string fixture accepts again with that ordering.

Final validation on the unchanged final source: normal checker/export builds
and `make -C pipeline test` pass with zero runtime failures, including the five
new unfolding regressions and all existing string, arithmetic, Boolean and
worker checks. The run passes 123,509 declaration-index checks, 1,001 bytestring
samples, 447,734 native arithmetic differential checks, 413 exact batch/fused
streaming comparisons, 71 incremental Lean cases and 119 incremental Rocq cases
with accepted-output replay. Independent kernel checking passes 22 modules;
the 96-reference assumptions audit adds no assumptions.

## Avoid declaration-index cache hash collisions (2026-11-16)

Stopped the full CSLib run at the user's request, preserving its events and
status. It had checked 4,257 declarations. Among completed checks, 51 lasting
more than a minute accounted for 7,582.9 of 9,826.7 kernel seconds; many were
small structures/classes. `SupSet` took 291.6 seconds in that run while its
minimal genuine export checked essentially instantly. `ByteSliceData` was
still checking after 273 seconds when the run was stopped; its minimal genuine
closure checks in about 0.14 seconds.

The derived index's sharing table used bounded polymorphic hashing of a head
kernel name. This hashes the shape of its compact bytestring/rope storage and
can stop before distinguishing label suffixes. On the original full-prefix
names, 4,263 declarations produced only 225 hashes, with a maximum collision
group of 526; hashing logical label bytes produced 4,213 hashes and maximum 2.
Read-only copied-extraction profiles found repeated cache bucket searches and
index construction. The original diagnostic hit its 1,200-second total limit during canonical
dependency-view preparation (after a 28-second import), while that preparation
completed in 19.712 seconds with a content-hash diagnostic. The subsequent isolated `ByteSliceData` check took
0.400 seconds and succeeded. These view-based diagnostics do not replay the
dependency proofs and are distinguished from public checker acceptance.

The runtime cache now hashes all logical bytes of the module-qualified kernel
name. A weak one-entry front cache avoids repeated name rendering. Both tables
still require exact physical immutable-environment identity; collisions cannot
supply another environment's data. Values remain the unchanged proved Rocq AVL
computation, with its proof-constrained callback. No Rocq definition, checker
rule, extraction selection, or mathematical assumption changes. New regression
coverage checks long shared-prefix rope identifiers, rope/native spelling
agreement, hash distribution, and all existing differential/GC/shadowing cases.

Validation: normal native executables rebuild; 126,511 index differential,
sharing, GC, representation and distribution checks pass. The ordinary runtime
suites pass (including strings, arithmetic, bitwise, worker Booleans and data
unfolding). Initial small proof-probe extractions did not export the optional
kernel-name printer used by the first hash implementation; the final helper is
self-contained over kernel-name constructors and logical identifier bytes.
Both extracted worker-equation suites pass after that correction. Exact
batch/fused streaming passes all 413 comparisons; incremental Lean passes71
cases and incremental Rocq119, including accepted raw replay. The only runtime
lookup change is cache bucket placement/sharing; Rocq proofs are unchanged.

This does not eliminate all proof-inference cost. A public check of the
original source prefix through `ByteSliceData` hit a scoped 900-second total
budget without a verdict. Separately, checking the original private
`Nat.instLocallyFiniteOrder._proof_2` body in its canonical dependency context
hit a 180-second total diagnostic budget during body checking (scope parsing
is included). Neither timeout is a typing rejection or acceptance; those proof
costs need further profiling. The full CSLib run remains stopped. Evidence and
scope distinctions: `/home/rocq4lean/cslib-structures-perf-20261116/report.json`.

### Share the declaration index in literal inference (2026-11-17)

The private interval helper `Nat.instLocallyFiniteOrder._proof_2` still spent
substantial time inferring its body after the declaration-cache hashing fix.
Profiling the original body under canonical older dependency views found a
second linear scan: `TemplateNatRegistration.literal_lookup`, used by native
literal typing and Boolean metadata validation, bypassed the conversion
engine's shared index. Eleven of the first fifteen sampled stacks were in
that traversal. The declared type inferred in about 0.04 seconds.

`TemplateLiteralIndex.v` proves that the original literal lookup agrees with
both the list reference and the shared index, for arbitrary prefixes including
duplicates and temporary signatures. Its key comparison is reversed relative
to the conversion lookup; the proof accounts for that difference. The pipeline
extraction specializes only this proved-equivalent function to the existing
extracted Rocq index. No new cache, metadata oracle, checker rule, proof-body
reduction or mathematical premise is introduced. Original metadata, typing
and conversion checks remain in place.

On the same isolated original-body/canonical-dependency scope, the ordinary
production checker reduced body inference from 189.303 seconds to 56.143
seconds. Those stage measurements do not replay dependency proofs. A separate
public check and raw replay of the genuine Lean 4.34.0 helper export are being
recorded in `/home/rocq4lean/cslib-interval-proof2-20261117`.

The declaration-index differential suite now also compares the extracted
literal lookup to the independently retained list implementation, including
shadowing, temporary declarations, misses, module paths and GC cases:
252,017 checks passed. Nineteen independent kernel checks and a 98-reference
assumptions audit passed with no additional assumptions. Full regression and
public full-closure benchmark results are recorded below once complete.
The full CSLib watchdog remains stopped at the user's request.

The immutable updated public checker also accepted the complete, unmodified
6,409,129-byte private-helper dependency closure in 294.499 seconds. Ordinary
raw-output replay accepted in 324.583 seconds. Both check dependency proofs;
input SHA256 is
`f0b126440237993665d7dde10b9d218482bac8d2667c900bc3091e2c730e4f30`.
These are total-closure times, distinct from the 56.143-second isolated body
measurement. Remaining sampled work includes proof-term substitution/traversal;
the optimization does not claim to eliminate those inference costs.

Final validation: normal checker/export executables built; full
`make -C pipeline test` passed with runtime failures 0, 252,017 index/literal
lookup checks, 1,001 bytestring samples, 447,734 native-arithmetic differential
checks, all existing string/arithmetic/Boolean/worker/entry regressions,
413 exact batch/fused streaming comparisons, 71 incremental Lean cases and
119 incremental Rocq cases, including accepted raw replay. Nineteen independent
kernel checks and the 98-reference assumptions audit passed without additional
assumptions. The long full-CSLib watchdog was not restarted.

## Compact short generated names (2026-11-17)

CPU sampling of a genuine CSLib range proof found roughly half its samples in
bytestring/name operations. Most imported declaration labels were concatenation
ropes, so even successful AVL lookups repeatedly walked names and allocated
comparison cursors. This cost remains after sharing the declaration index.

The extraction runtime now stores short constructed strings contiguously:
cons copies a native tail only below 64 bytes, and append copies eligible
non-rope inputs only when their combined length is at most 1,024 bytes. Larger
values retain their shared tails and concatenation nodes. Whole native strings
use native bytewise comparison; other representations retain the original
walker. Construction work is bounded, with no string-retention cache or change
to checker definitions, extraction directives, or proof assumptions.

On top of the shared literal-inference index at `38d51f0a4`, the genuine first
1,000 CSLib source declarations take 17.760 seconds before versus 14.378 seconds
after (means of an ABBA run). The 2,000-declaration prefix takes 161.886 versus
105.297 seconds. All runs ACCEPT and produce byte-identical checked output.
These prefix timings do not establish acceptance of the complete CSLib export.

Runtime regressions compare native strings with the original rope walker
across binary data, common prefixes, native/mapped slices, raw Cons/Cat trees,
construction thresholds and GC. They also check cons/append elimination and
preservation of large shared inputs: 93,285 differential cases, alongside the
original snapshot/runtime tests and 252,017 declaration-index checks.

The 3,000-record prefix (4,408 translated declarations) also ACCEPTs: 473.705
seconds before versus 304.014 after, with the same checked-output SHA256
`0ad0ff3000ad0325291c8b809fa006589e7a223fc2a2651b8f849476ab1ec598`.
Ordinary raw replay of that checked environment ACCEPTs in 467.770 seconds.

Validation passed 413 exact batch/streaming comparisons, 71 Lean incremental
cases and 119 Rocq incremental cases with accepted-output replay, plus the
arithmetic, bitwise, worker-Boolean, native-unfolding and worker-equation suites.
The default complete-pipeline attempt reports one existing resource failure:
wrong ordinary Unicode character rejection exceeds its 120-second limit on
both binaries. Independent 300-second-budget reruns correctly REJECT in
169.197 seconds before and 179.467 after; the three string controls following
that timeout also passed separately. This control remains slower than its
default budget; the compact-name change does not repair that arithmetic path.

## Share preparation of checked environment prefixes (2026-11-17)

The incremental checker already avoids rechecking old proof bodies, except for
its deliberate registration-change recheck. Its clients still repeatedly
scanned the same prefix to collect quotient/variance metadata, wrap completed
staging entries, reconstruct the completed view, and check freshness.

`TemplateConversion` and `TemplateStaged` now provide persistent folds with
proof-carrying callbacks equal to the original reference functions. Summary,
completed-stage and completed-view results share older tails. Temporary pending
names reuse an unchanged completed tail when absent from its proved index; when
present, the original all-occurrences masking is preserved. A separate theorem
proves indexed freshness equivalent to the original scan for arbitrary prefixes,
including duplicates. The ordinary logical checker contracts and definition
checks are unchanged.

Extraction chooses only the proved-equal results. Typed weak tables key each
sharing instance by exact immutable list identity, retain the complete logical
kernel-name hash, and call the Rocq computation on cache misses. They do not
construct declarations or accept a supplied validity claim. The existing
extraction/runtime trust scope now names preparation sharing as well as index
sharing. Temporary extracted validators carry the same runtime helper.

A preparation-only benchmark on the saved 4,262-declaration CSLib prefix made
500 warm requests per operation. Summary requests dropped from 0.147219s to
0.000041s, staging requests from 0.164162s to 0.000038s, completed-view requests
from 0.115693s to 0.000037s, and freshness from 0.193308s to 0.000181s. These are
isolated preparation timings, not whole-CSLib speedups; forcing the returned
lists still traverses them. The separate original interval-proof body diagnostic
was 52.598s versus the previous 56.143s, with canonical dependency metadata and
without replaying dependency proofs. Substitution and individual proof-checking
costs therefore remain independent optimization targets.

The new extracted preparation suite passed 32,044 reference-result, physical
sharing, historical/sibling prefix, duplicate/pending masking, variance/quotient
metadata and garbage-collection comparisons. Source proofs, normal extraction,
25 independent kernel module checks and a 104-reference assumptions audit passed
with no additional assumptions. Broader runtime and public closure validation
are recorded below once complete. The full CSLib watchdog stays stopped.

The unchanged genuine interval-proof export was accepted in 298.626s and its
checked output passed ordinary raw replay in 322.189s (24GiB, 900s per phase).
This full dependency-proof check is separate from the isolated preparation/body
measurements. It is comparable to the previous 294.499s/324.583s run; no overall
speedup of this proof closure is claimed. Evidence and input/checker hashes are
in `/home/rocq4lean/cslib-environment-preparation-20261117/report.json`.

The complete pre-rebase `make -C pipeline test` passed: 252,017 index/literal
lookup comparisons, 32,044 preparation/reference/sharing/GC comparisons, 1,001
bytestring samples, 447,734 arithmetic checks, all runtime regressions, 413 exact
batch/fused streaming comparisons, 71 incremental Lean cases and 119 incremental
Rocq cases with accepted-output replay. The runtime failure count was zero.

Rebased this change over `5940e3229` (compact generated names), preserving the
other runtime work. All 1,080 saved proof/project files retained byte-identical
contents, so their compiled proof checks remain applicable. Rebuilt native
checker/export/legacy executables with the combined runtime. Rechecked 252,017
index/literal comparisons, 32,044 preparation/reference/sharing/GC cases, 1,001
bytestring samples and the upstream 93,285 compact string comparisons. The
combined extracted worker-equation and measure/eager/entry suites, all 413
streaming comparisons, 71 incremental Lean and 119 incremental Rocq cases
passed. The full pipeline before this runtime-only rebase passed as recorded
above; the independent kernel and assumptions results remain 25 modules and
104 theorem references, without additional assumptions.

A matched benchmark now uses the same combined-runtime executable for both
reference and shared functions. On the same 4,262-declaration canonical prefix,
5,000 warm queries took: summary 1.405225 versus 0.000313 seconds; completed
staging getter 1.380140 versus 0.000294; completed-view getter 0.739197 versus
0.000290; freshness 1.583087 versus 0.001410. Checksums agree. These isolate
preparation and do not claim an overall proof-checking or whole-CSLib speedup.
The full CSLib watchdog remains stopped.

## Avoid redundant string copies and character-at-a-time output (2026-11-17)

The extraction runtime returns an existing complete native string directly,
copies a native or mapped slice once, and measures rope fragments before
allocating their flat byte payload exactly once. Traversal no longer creates a
cursor-list cell for every character. Whole native output slices go directly
to the channel; other output coalesces small native, mapped and character
segments in a lazily allocated 64KiB buffer. Large native fragments are written
directly. Neither conversion nor output adds a string-retention cache, and
output never flattens a complete mapped input or rope.

The runtime adds 1,259 byte-exact conversion/output cases across random binary
strings, native/mapped subranges, mixed representations, 64KiB boundaries and
100,000-deep left/right concatenations and character lists. Whole-native
conversion also checks physical sharing. The existing 1,001 runtime samples,
93,285 construction/comparison checks, 252,017 index/literal checks and 32,044
environment-preparation reference/sharing/GC checks pass. Public validation
passes 71 Lean incremental cases, 119 Rocq incremental cases with accepted
output replay, and 413 exact batch/fused streaming comparisons.

Component benchmarks compare the original and changed runtimes with identical
operations: flattening 32 two-MiB native ropes allocates about 67MB instead of
202MB; writing 64MiB of native data to `/dev/null` takes 0.0012s instead of
0.483s, and mapped output 0.119s instead of 0.474s. These measure runtime work,
not physical disk throughput or overall checker speed. The matched genuine
1,000-declaration CSLib ABBA test on the same `0b245134e` checker backend gives
14.178s before versus 14.052s afterward, with byte-identical checked output;
no substantial overall checking speedup is claimed. Evidence, source/binary
hashes and measurements are in `/tmp/rocq4all-string-io/`.

## Reuse rendered names and fixed arithmetic strings (2026-11-17)

CPU sampling of the actual first 3,000 CSLib source declarations identified
repeated JSON rendering during symbol lookup and repeated construction of
fixed arithmetic-hint strings, independently of AST substitution/lifting.
`LeanTranslate.name_key_shared` now accepts only a computation proved equal
to the original `name_key_reference`; `name_key_exact` is closed under the
global context. Extraction reuses that computation through a weak,
physical-identity name cache capped at 8,192 entries plus one recent entry.
Cache misses execute the original Rocq renderer. Values depend only on the
immutable name, with no checked-environment or universe-context state.

The pipeline build hoists closed `Byte_string.cons` character chains in
`TemplateNat*.ml` into module-local `Byte_string.of_string` constants. The
compiler-AST pass preserves dynamic constructors, avoids bound-name capture,
rejects shadowing of the runtime module, and replaces generated files
atomically. The current extraction moves 169 literal sites into 150 values.
It leaves the AST substitution/lifting modules untouched. This native build
optimization retains the existing extraction/runtime trust boundary.

New cache controls compare 108,018 canonical/reference keys across binary
strings, representation variants and numeric names, and check repeated-key
sharing, bounded live-key population and weak collection. Transformation
controls compile and execute original/transformed programs with binary
literals, dynamic tails, local/global binding collisions, idempotence and
failure cleanup. Existing operational frame tests now use the proved shared
lookup/reference equality; the existing extraction hook is registered in
build coverage.

Matched CSLib prefix timings against the unchanged 005bdca66 public checker:
1,000 declarations averaged 14.277951s before and 11.354986s after (ABBA);
2,000 declarations took 101.144066s before and 85.178748s after;
3,000 declarations took 286.391532s before and 255.572116s after.
Every run ACCEPTed and each prefix's checked output was byte-identical.
The 2,000/3,000 results are single before/after comparisons. Serialization
and AST substitution/lifting remain separate performance work.

Validation: the complete pipeline suite passed with R4A_TIMEOUT=300,
including 108,018 name-key cache/reference/representation/GC checks,
252,017 declaration/literal-index checks, 32,044 environment-preparation
checks, the bytestring/runtime suites, 447,734 GMP checks, 29 string checks,
32 mutual checks, 57 bitwise checks, 43 worker-Boolean checks, five native
unfolding checks, registration/measure equations, 413 exact streaming
comparisons, 71 Lean incremental cases and 119 Rocq incremental cases.
Accepted incremental outputs were raw-replayed. The pre-existing Unicode
negative equation still exceeds the default 120s budget on both binaries;
it correctly REJECTed in 167.258s before and 160.588s after. Both extraction
hoister semantic/hygiene tests passed; all 56 generated TemplateNat modules
were byte-identical across final hygiene hardening. The two new Rocq key
sharing/exactness assertions are closed under the global context. The direct
environment smoke compiled 439 extracted files and passed all controls.


## Bounded reference numeral candidates (2026-11-17)

Repeated arithmetic demand checks now share only the reference numeral candidate
for a constant and universe instance within the exact immutable declaration
prefix. The weak cache retains at most eight prefixes and 2,048 entries per
prefix, including negative candidates. Temporary signatures, sibling prefixes
and instantiated references remain separate; eviction drops old same-name
instance lists as well as the map. Nonconstant terms keep the reference path.
The original discovery implementation is preserved byte-for-byte under
`arithmetic_size_candidate_reference`; the public exactness lemma and the
proof-constrained sharing callback have precisely the existing reference
primitive-carrier assumptions. Candidate caching does not cache typing or
conversion decisions: successful numerical proposals still undergo the original
independent checks. Substitution and lifting are unchanged.

The current extracted interface passes 14,560 reference/scope/universe/eviction/
GC comparisons, including more than 2,048 instances of one constant, live
prefix eviction, cached absence, module-qualified keys, alias cycles and
shadowing. Validation also passes the full `all-local` build, 252,017 declaration
index checks, 32,044 environment-preparation checks, 108,018 name-key checks,
existing string runtime tests, verified arithmetic/Boolean and eight forged-
numeral-wrapper controls, 71 Lean and 119 Rocq incremental cases with replay,
413 exact streaming comparisons, 1,067 source-matching Rocq artifacts and the
439-file extracted-environment smoke test. All 1,386 source hashes were unchanged
during the fourteen-phase runtime validation.

Matched uninstrumented genuine CSLib-prefix timings (seconds; ordinary checked
output bytes identical in every comparison):
- 1,000 source declarations: 11.354995 -> 11.119934 (2.07% less time).
- 2,000 source declarations: 88.123451 -> 75.464359 (14.37% less time).
- 3,000 source declarations: 248.153369 -> 219.308510 (11.62% less time).

The 1,000-declaration comparison uses before/after/after/before order; the
2,000- and 3,000-declaration comparisons are single before/after measurements.
These are bounded-prefix results, not acceptance of the complete CSLib export.

## Share exact syntax transformations (2026-11-17)

The new `TemplateSyntaxSharing` module keeps `Ast.lift`, `Ast.subst` and
`Ast.subst_instance_constr` as independent specifications. Its structurally
recursive implementations carry equality witnesses for their results. Proved
zero-lift and closed-lift shortcuts preserve the original term. A stronger
closed/canonical-subtree test justifies substitution identity only when original
`mkApps` normalization is also preserved; empty substitution is not assumed to
be identity on arbitrary raw terms.

Typed runtime helpers preserve unchanged terms, lists, predicates, branches and
fixpoint definitions. Exact-input caches distinguish lift amount, binder cutoff,
substitution arguments and universe instances. A declaration-scoped wrapper is
logically identity on the original partial checker. Its runtime lifetime covers
one forced declaration check, including nested calls; normal return and
exceptions release its bounded tables. No global syntax cache retains proof
terms. Root caches, an adjacent-child cache and cached closedness tests avoid
paying full hash-table overhead on every atomic syntax node. All reference
operations remain available for differential tests and symbolic checker proofs.

The latest standalone extraction passed 72,583 exact-operation, binder, DAG,
universe, cache-eviction, scope-cleanup and garbage-collection checks. In isolated
original-body checks under saved canonical dependency views, `_proof_9` completed
in 79.320 seconds with 118,055,732,224 cumulative allocated bytes; its matched
reference scope took 214.740 seconds and allocated 160,135,572,312 bytes. These
are diagnostic scope measurements, not whole-environment speedups or dependency
proof replays. Earlier memoization variants regressed and were not treated as
successful fixes.

`_proof_12` remains unresolved: the latest bounded prototype still exceeded
660 seconds without a kernel verdict. Actual profiling shows both hundreds of
millions of syntax visits and expensive repeated `Nat.beq` head reductions over
computed expressions in its Omega certificate. Sharing syntax is not a claim
that those reflected computations have been eliminated. The full CSLib run
remains stopped. Production integration and final regression results follow
below when completed.

The complete checker proof build now succeeds with sharing selected at actual
universe-instantiation call sites as well as lifting/substitution. Local
instance registration must follow imports that reopen the ordinary Ast
instance; inspecting the actual extracted WHNF implementation caught and
corrected that integration issue. Existing symbolic execution tests explicitly
reduce the reference wrappers and scope identity; their assertions are unchanged.
The coherent extracted checker passes 72,583 differential, binder, DAG,
eviction, universe-instance and normal/exceptional scope-lifetime checks, plus
public incremental import and ordinary replay of NumeralWrapper, SparseBitTest
and NativeArithmeticUnfolding. Independent kernel checking passes 28 affected
modules, and the expanded 114-reference assumptions audit adds no assumptions.

A matched diagnostic using one production-extracted checker library/runtime
and the same original-body/canonical-dependency scope completes `_proof_9` in
84.145 seconds with sharing versus 250.944 seconds with the original
transformations. Both return successful body checks. Cumulative allocation is
120,392,913,816 versus 160,135,573,352 bytes; these are allocated totals, not
resident memory. Dependency proofs are not replayed in this stage diagnostic.
The larger `_proof_12` reference/sharing controls and full regressions are still
pending; this does not establish that its timeout is fixed. Full CSLib remains
stopped.

The matched `_proof_12` controls both exceed their 660-second stage limit:
reference 660.137s, sharing 660.035s, neither a typing verdict. Thus syntax
sharing demonstrably improves `_proof_9`, but does not resolve the larger
helper's timeout. The actual checker-source routing, differential tests and
soundness claims do not depend on a performance success for that helper.

The immutable feature extraction also accepts the full original genuine
`balanceL._proof_9` export, checking its dependencies, in 176.791 seconds;
ordinary raw replay accepts in 190.884 seconds. This public test is distinct
from the matched canonical-scope body measurements. It does not establish
acceptance or a speedup for `_proof_12`.

After rebasing over upstream numeral/name-cache and bytestring-runtime changes
through `89a92d92b`, the checker/export/legacy builds pass. The new syntax
suite passes 72,583 exact-operation, binder, DAG, eviction and scope checks;
30 affected modules pass independent kernel checking, and the expanded
115-reference assumptions audit adds no assumptions. All normal runtime
verdict controls pass. The first aggregate invocation failed only because
its temporary pruned extractions copied unused optional runtime helpers;
the probe builder now copies only realizations referenced by the extracted
program. The affected full worker-equation and measure validators are rerun
separately, with the existing kernel tests and expected verdicts unchanged.
Streaming passes 413 exact comparisons; incremental Lean passes 71 cases
and incremental Rocq passes 119 cases, including accepted-output raw replay.

Both corrected temporary extracted-validator suites pass in full, including
all actual worker equations, dependent signatures, eager/frame checks and
malformed-entry controls. Thus all regression phases complete successfully:
72,583 new syntax comparisons, 14,560 numeral-candidate cases, 108,018 name
cache cases, 252,017 declaration-index/literal comparisons, 32,044 preparation
cases, bytestring/compact-string/output checks, 447,734 native arithmetic
checks, all public runtime verdict controls, 413 exact streaming comparisons,
71 incremental Lean cases and 119 incremental Rocq cases. The packaging fix
changes only which optional runtime realizations a pruned test extraction
copies. Final independent kernel checking passes 30 modules; the expanded
assumptions audit covers 115 references with no added assumptions.

The full CSLib watchdog remains stopped. This branch supplies validated
sharing and the measured `_proof_9` improvement; it does not claim that
`_proof_12`'s remaining normalization/inference timeout is solved. The OCaml
sharing realizations remain within the explicitly documented extraction
trust boundary, alongside the existing runtime realizations.

## Cached hashes in native term construction (2026-11-17)

The native pipeline now stores one advisory integer in each extracted Template
term constructor. New constructors combine metadata with the hashes already
stored in their children; declaration-scoped transformation caches read this
field rather than hashing the source tree repeatedly. The existing exact input
identity, binder/substitution parameters and universe-instance checks remain in
place. Hash equality does not establish syntax equality, conversion or typing.
The reference equality functions ignore the additional field.

The implementation uses typed OCaml constructor identities, including aliases,
to distinguish Template terms from PCUIC terms and same-named local constructors.
It preserves every logical constructor field and updates re-exported signatures.
Original extracted interfaces are retained to type existing native test sources;
the same representation pass is then applied before linking those tests. Module
alias hygiene and unsupported-constructor-schema rejection have compiler-level
controls. Hash collisions, a 100,000-node shared DAG, exact transformation keys
and garbage collection are exercised by 104,008 new runtime checks. The existing
72,583 syntax-sharing reference/binder/DAG/scope checks also pass.

This is a trusted native representation optimization, not a change to the
calculus or a formally verified OCaml compilation pass. Source Rocq checker
algorithms and their contracts remain unchanged. Native constructor layout and
Marshal snapshots are build-specific; the NDJSON interface and checked bytes are
unchanged. Tests deliberately forge equal cache metadata for distinct syntax to
verify that the exact operation guards remain authoritative.

Two preliminary side-table designs were discarded: on the genuine 1,000-source
CSLib prefix they increased runtime from approximately 18.7 seconds to 25.4 and
28.0 seconds. The inline representation avoids that extra lookup and cold-tree
traversal. Final matched benchmarks and regression receipts are recorded under
`/tmp/rocq4all-construction-hashes`.

The upstream Boolean-frame execution tactic was updated to reduce transparent
`shared_lift`, `shared_subst`, `shared_instance` and `syntax_equal` wrappers; its
assertions are unchanged. The existing `pipeline/SyntaxSharingExtract.v` source
was also registered in build-coverage accounting.

Matched checks against the same `ed3863472` backend all ACCEPT with identical
checked-output bytes. The 1,000-source-declaration ABBA means are
20.311895 seconds before and 17.466579 seconds after (14.0% less time).
Single before/after comparisons are 96.987354 to 80.751665 seconds for 2,000
source declarations, and 317.684831 to 264.212387 seconds for 3,000 (16.7%
and 16.8% less time). RSS is not uniformly lower: the 2,000 run rises from
1,877,560 to 1,914,656 KiB, while the 3,000 run falls from 4,022,548 to
3,907,056 KiB. These are prefix measurements, not full CSLib acceptance.

The fresh checker proof/native builds and complete pipeline suite pass, using
`R4A_TIMEOUT=300` for the existing expensive Unicode controls. This includes
413 exact streaming comparisons, 71 Lean and 119 Rocq incremental cases with
accepted-output replay, all existing arithmetic/adversarial suites, and the new
compiler and cached-hash controls. All 1,070 selected Rocq sources have matching
build artifacts. The separate direct-environment smoke compiles 443 extracted
OCaml files and passes. Validation snapshots record no source changes during the
run; only this final benchmark/validation prose was appended afterward.

### Inline substitution-safety summaries (2026-11-17)

The current syntax-sharing profile spent substantial time repeatedly scanning
terms for `syntax_supported`, including lookups keyed by term and binder cutoff.
The native term representation now stores a second integer beside its existing
advisory hash. Constructors combine child summaries: a least supported cutoff
and a noncanonical-application flag. Binder depths are removed under products,
lambdas, lets, case contexts and mutual fixpoint bodies. Application heads and
empty argument lists retain the original supportedness restrictions. Named
variables deliberately follow this substitution predicate, rather than general
closedness. Bounds above the bounded representation use an unknown marker and
fall back to the original predicate; they cannot manufacture a positive answer.

`TemplateSyntaxSummary.v` defines the independent source summary and proves
`syntax_summary_exact` for every raw term/cutoff. Its primitive assumptions are
exactly those of the existing substitution-safety theorem. The native constructor
encoding remains part of the trusted representation pass, not a mechanically
verified OCaml compiler. The original `TemplateSyntaxSharing.v`, syntax-sharing
runtime source, typing and conversion algorithms are unchanged. Summary metadata
never establishes equality or a typing judgment. Native constructor layouts and
Marshal snapshots change again; NDJSON stays unchanged.

The native differential suite compares reference summaries, original predicates
and inline queries across binders, malformed spines, case inversion indices,
mutual fixpoints, primitive terms, random DAGs and GC. It also tests both answers
from oversized-bound fallback. Existing exact transformation, hash-collision and
compiler identity/hygiene tests are retained. Benchmark and full regression
results follow after validation.

Matched current-backend CSLib-prefix runs all accepted with byte-identical checked
outputs. The 1,000-source-definition ABBA means were 17.669361s before and
14.144483s after (19.95% less time). Single before/after pairs were
81.843371s -> 58.693415s for 2,000 definitions (28.29%) and
264.404567s -> 181.097827s for 3,000 definitions (31.51%). Observed peak RSS
was slightly lower for all these pairs; this is not a general memory guarantee
or a full-CSLib acceptance claim.

Final validation passed: full `all-local`, complete pipeline with
`R4A_TIMEOUT=300`, 97,255 summary checks, 104,008 hash/collision checks, 72,583
syntax-sharing checks, 18 upstream accessibility compatibility controls,
413 exact streaming comparisons, 71 Lean and 119 Rocq incremental/replay cases,
1,073 source-matching Rocq artifacts and 443-file extracted-environment smoke.
All 1,402 tracked/nonignored source-file hashes remained unchanged throughout
validation. No source typing/conversion rule or existing syntax-sharing
algorithm was changed.

### Advisory Lean irreducibility (2026-11-18)

The exporter patch records Lean's actual `@[irreducible]` attribute separately
from kernel reducibility hints. Definition records accept an optional Boolean
`irreducible` field (absent means false). Resolution retains it; imported
irreducible and opaque definitions retain their original bodies and receive
zero delta height. Both speculative delta schedulers defer zero-height heads.
The independent reference comparator retains unrestricted unfolding. Generic
preservation/progress and Lean serialization/read-back proofs were updated;
there are no additional mathematical assumptions or proof admissions.

Lean 4.34.0's fresh `Real.commRing._proof_6` closure contains 318,543 records
and 11 marked definitions, including `Rat.add`. Every original record is
unchanged after removing the new attribute field, including all bodies and
proofs. Initial same-binary target diagnostics with and without metadata both
exceeded 180 seconds. They checked the target against imported dependency views, without
replaying dependency proofs, and explicitly assumed `WellFounded.fixF_eq`.
They are not full-closure acceptance. The metadata diagnostic confirmed that
`Rat.add` retained its body at height zero. A trace at the actual reference
body-unfolding point then recorded `Rat.add`, `Nat.gcd` and `Nat.div`
unfolding despite height zero. Repeating the genuine-metadata target diagnostic
after integrating the newer native syntax-summary optimization also exceeded
180 seconds; that diagnostic likewise did not replay dependency proofs and
explicitly assumed `WellFounded.fixF_eq`.

The new profile stalls at the same conversion 3,606 and inference construction
2,134 as before. At 85 seconds it recorded 10,388,965 indexed lookups and
6,904,942 reference local/split steps, with no active typed probe. Thus deferring
speculative unfolding alone does not solve this Real timeout: the independent
reference path still normalizes symbolic rational arithmetic. No body-hiding
experiment was promoted into the production checker. Detailed inputs, hashes,
logs and diagnostic/replay results are in
`/home/rocq4lean/cslib-lean-reducibility-20261118`.

Validation passed: complete export-library build and combined-branch pipeline
test target, including syntax-summary tests, whole/incremental Lean regressions
for retained bodies, required abstract/Nat fallback unfolding, raw replay,
missing/false/true attributes, rejected forged bodies/proofs, malformed metadata,
and stable default-field omission. The main regression suite reported zero
failures; streaming equivalence checks also passed with exact outputs and
accepted raw replay.

The complete Real dependency replay reached a
checked kernel prefix of 7,653 declarations (8,444 acceptances including
rechecks), then timed out at `Real.commRing._proof_6` after 600 seconds for
that declaration; no declaration was skipped or accepted on timeout. This
replay also explicitly assumed `WellFounded.fixF_eq`.

### Guard speculative reference unfolding (2026-11-18)

The independent reference calls inside speculative argument comparisons now
abort before a WHNF request unfolds a definition with advisory height zero.
The whole probe declines; it never supplies a fabricated WHNF to a continuation.
Lazy delta can then continue choosing unfoldings, with irreducibility taking
precedence over height ordering. The final retained comparator can still unfold
any actual body when needed. Neither definition bodies nor the reference
machine were changed.

`TemplateConversionRequestGuard` proves that every original finite execution
has a finite guarded prefix, and that every successful guarded execution replays
in the original machine. Both generic theorems are closed under the global
context. The opaque argument oracles instantiate the existing positive-probe
soundness and readiness contracts: false denotes a declined proposal internally,
and only true may authorize acceptance. Existing normalization, injectivity,
source, and guard assumptions suffice for the final comparator's soundness and
completeness. No new axiom, admission, fuel limit, or termination assumption was
introduced. Proof irrelevance and SProp reduction policy remain unchanged.

The proved comparator checked the genuine `Real.commRing._proof_6` body in
0.405643 seconds against imported dependency views (an isolated diagnostic,
not dependency replay). A complete dependency replay subsequently accepted
all 7,654 kernel declarations, with 8,445 acceptances including rechecks; the
target took 0.391403 seconds, versus its previous 600-second declaration timeout.
The first replay hit its 8 GiB virtual-memory ceiling during final serialization,
after all proof checks succeeded. Repeating with 24 GiB returned `ACCEPT` and
exit zero in 242.743 seconds, including final serialization. These Real checks
explicitly assume `WellFounded.fixF_eq`; its original Lean proof is not checked.

Whole-file and incremental Lean regressions pass for retained bodies, required
ordinary and polymorphic fallback unfolding, raw replay, forged proofs/bodies,
malformed hints, and omitted defaults. Rocq execution fixtures prove that a
marked WHNF request aborts without evaluating an arbitrary machine body, while
positive-height requests are preserved. The direct checker/declaration execution
fixtures also compile against the new public comparator.

Evidence, input/source hashes, exact commands, and replay results are archived
in `/home/rocq4lean/cslib-unfolding-fix-20261118`. The four previously blocked
crypto exports were regenerated with actual Lean attributes; removing only the
new attribute reproduces every original record, including all proof bodies.

The normal production extraction/native runtime independently passes the target
body in 0.471632 seconds with attributes and 0.398745 seconds using the original
export without them (`Rat.add` has positive height in that control). These are
isolated diagnostics with dependency views and the same explicit compatibility
assumption. The guarded structural argument integration therefore also benefits
legacy exports; the measured speedup is not solely attributable to the new
metadata field. All original bodies remain present in both inputs.

The full production `pipeline` all/test target passed: zero main-suite failures,
including native arithmetic, bitwise, worker Boolean, forged-claim/schema,
UTF-8, mutual/nested, explicit compatibility, and open worker-equation controls.
Streaming equivalence passed all 119 cases with exact outputs and accepted raw
replay. The complete log and its SHA256 are archived with the report.

Full Commitment `Scheme` and PerfectSecrecy `EncScheme` closures now return
`ACCEPT` (577 and 579 seconds including serialization), under the same disclosed
`WellFounded.fixF_eq` assumption. The two longer SecretSharing `Scheme` and
Shamir `TailSampler` replays have also passed the original Real proof in
0.407463 and 0.376835 seconds and continue checking later Linarith dependencies.
Their watchdogs retain the 600-second per-declaration/transaction bound and no
global deadline; final results are written to `crypto-replay-results.json` in
the evidence directory. No declaration is skipped on a timeout.

### Use the downstream CSLib snapshot (2026-11-18)

The active corpus now uses the `cslib/` subtree of
`https://github.com/leanprover/downstream-lean4`, pinned to
`adace974e353c9a5b430b42827969b08a337a675` (November 17), with
`leanprover/lean4:nightly-2026-11-17`, Lean commit
`55069db87ef1cff027fd59149f022e63d6c5f1cf`. Its matched mathlib and other
sibling dependencies are selected through the tracked Lake package overrides.
The initially inspected November 18 tip `09d95794` fails because
`Relation.reflTransGen_symmGen` is declared twice; the selected snapshot has
successful upstream CSLib CI and requires no local CSLib source changes.

`tools/lean-template-import/cslib-source.json` records the reproducible source
pin. `prepare_cslib.py` restores matched dependencies/toolchain/artifacts,
preserves the package overrides and existing outputs, validates the strict
CSLib build, and compiles a separate matched exporter with irreducibility
metadata. Local sources are `/home/rocq4lean/downstream-lean4`, selected by
`/home/rocq4lean/cslib-current`; artifact storage is
`/dev/shm/cslib-downstream`. The older Lean 4.34 corpus and all its benchmark
inputs/results remain frozen rather than being relabeled as new data.

Validation: `lake build --wfail --iofail` succeeds (6,809 jobs); the matched
exporter library builds (five jobs) and its separate irreducibility-enabled
copy compiles. Importing `Cslib` and exporting genuine `Cslib.FinFun` plus
`Cslib.LTS.Execution` dependency closures produces a 5,872,724-byte,
114,009-record export. The normal production checker returns `ACCEPT` in
incremental Lean mode with no additional compatibility flags. This replays the
selected closures; it is not a claim that the whole updated CSLib was checked.
Inputs, build/export/check logs and hashes are archived under
`/home/rocq4lean/cslib-downstream-20261118`.

The regenerated full imported environment contains 44,866,084 records,
409,524 declaration records and 334 marked definitions in 2,557,525,860 bytes;
SHA256 `217ec37c79424b964b6cd8d57f3e8103d9ee5833387ce278cd7bba593aa5bf20`.
`/home/rocq4lean/cslib-current.ndjson` selects the snapshot-named input under
`/dev/shm/cslib-downstream/exports`. The first full replay unnecessarily retained
the older `WellFounded.fixF_eq` compatibility flag. Its archived result under
`full-replay/` timed out after 600 seconds in
`_private.Mathlib.Algebra.Order.Field.Basic.0.sub_self_div_two._proof_1_2`,
with checked prefix 14,172 and 15,143 acceptances including rechecks.

The pinned nightly instead proves `fixF_eq` using its choice-based fixpoint
graph and graph uniqueness. Exporting the genuine `Init.WF` theorem and its
dependencies produces 102,274 bytes (SHA256
`e86ef7e4f89b1840529edd73fc452b1426d4cf6a6dc0f964519736286e46ffa4`).
The unchanged production checker accepts this closure in 0.164512 seconds with
`--incremental --lean`, checking the original proof without a compatibility
flag or proof replacement. Logs are archived as `fixfeq-check.*`.

The active full replay has been restarted without the compatibility flag;
`run_full.py` and its metadata now request ordinary checking. It retains
production progress instrumentation, a 24-GiB address-space limit and 600
seconds independently per declaration or translation transaction, without a
global deadline. Live progress/results are under `full-replay-unmodified/` in
the same evidence directory; the previous run remains archived separately.

## Universe parameter telescopes without a fixed count limit (2026-11-18)

Removed the inherited twelve-parameter rejection from ordinary translation,
initial imports, reference execution and mutual references. Normalization and
read-back use the same unrestricted telescope policy. Universe instances must
still have exactly the declared arity; masks must fit the parameter list, and
canonical parameter names must remain distinct. Only referenced SProp masks are
materialized; their arbitrary-precision representation has no machine-word cap.
The normalization and read-back proofs were updated without a kernel universe
rule change or new axioms. The canonical-parameter length bound now relates to
the original telescope length rather than the constant twelve.

The former 13-parameter decline fixture now expects acceptance. New public
regressions exercise 13, 65 and 128 parameters, masks above 64 bits, exact
ordinary/incremental checked output, raw replay, read-back fixpoints, and
rejection of malformed instance arities and bodies. The genuine Lean nightly
ManyUniverses fixture contains two mutual families with thirteen parameters and
their recursors with fourteen. Kernel examples additionally retain rejection of
out-of-range masks and duplicate parameters beyond the old limit.

The unchanged named closure of Matrix.kroneckerMap_assoc from downstream CSLib
b0acc7a5e2eaf68d5fc97ae71a631b65c9536ada (input SHA256
12d25e441ef7f741d5f1db00f473f1c9c1d71d3df6aecee4c14f3fc77a853bdf)
now ACCEPTs in ordinary and incremental mode, with its actual proof body;
both outputs independently ACCEPT on raw kernel replay. No accessibility
compatibility assumption was enabled. This is a named-closure regression, not
a claim that the complete CSLib export has finished checking.

## Remove the accessibility-equation compatibility path (2026-11-18)

Removed the opt-in assumption introduced by
`eb8ecd28464c4211a61acfb3c12175691cf7ec0d`: its signature recognizer,
theorem-body erasure, specialized incremental checker, extracted entry point,
`--assume-fixF-eq` CLI option, old Lean 4.34 fixture and compatibility tests.
The ordinary and incremental pipelines now have no accessibility-equation
axiom-import mode. The existing `tools/lean-arena-pipeline` integration is
retained at the user's request, as is the current matched downstream setup.

Replaced the old compatibility tests with the genuine nightly
`WellFounded.fixF_eq` dependency closure (Lean commit
`55069db87ef1cff027fd59149f022e63d6c5f1cf`, nightly 2026-11-17).
Both normal modes must retain and check the theorem body; accepted outputs
are rechecked through the raw Rocq pipeline. Replacing that proof with a sort
must be rejected, and the removed CLI option must produce a usage error.
The fixture retains its exporter and toolchain provenance in its metadata.


### Repository-owned downstream arena (2026-11-18)

`tools/downstream-arena/arena.py` reuses the matched downstream source pin and
preparer instead of the retired accessibility-assumption path or the external
arena plugin. It supports cached named/module exports, source-record prefixes,
multiple checker argv configurations, explicit time/address-space limits,
process-group timeout cleanup, JSON/Markdown results and optional incremental raw
replay. Export caches include source/toolchain/exporter identities and verify
content hashes. The old `tools/lean-arena-pipeline` remains untouched.

The incremental Lean prefix extension now has an optional, definitionally
identity observer with a kernel-checked exactness lemma. Its native wrapper
returns the same partial result and records actual target checked-prefix length,
active declaration and timing through `ROCQ4ALL_PROGRESS_FILE`. Counts include
generated target declarations, not just source records. Retroknowledge-triggered
full-prefix rebuilding uses the same observed prefix-extension checker, with
reference equivalence proved from the existing extension theorem. Raw incremental
replay is observed too. Each declaration check has a 180-second deadline and
there is no global timeout by default. Import and final serialization remain
outside the per-declaration deadline. Ordinary checking and the unset-variable path retain their
existing behavior. No typing/conversion verdict comes from telemetry.

The actual pinned `adace974e353c9a5b430b42827969b08a337a675` downstream tree was
prepared and built, including the separate reducibility-patched exporter. Genuine
`WellFounded.fixF_eq` and `Matrix.kroneckerMap_assoc` closures accept through the
runner and raw replay; reported prefix lengths match their checked outputs
(47 and 633 target declarations). A separate genuine 1,000-source-record input
accepts/replays with 1,338 checked target declarations. A deliberate one-second
run reports TIMEOUT with its last active declaration and prefix count, never a
checker verdict. Full CSLib acceptance is not asserted.

Validation includes runner process/cache/progress tests, 71 Lean and 119 Rocq
incremental/replay cases, 413 exact streaming comparisons and 445-file extracted
environment smoke. The normal production proof/native build succeeds. The
pre-existing `TemplateConversionDeltaHeightsTests.v` unfolding-order proof-test
failure still prevents the broad source-matching coverage check; it was not
changed as part of this pipeline work.

Final validation with the per-declaration policy passed the production proof/native
build, nine runner tests, 71 Lean and 119 Rocq incremental cases, 413 exact
streaming comparisons and the 445-file direct-environment extraction smoke.
Both genuine pinned proof closures and their incremental raw replays recorded
180-second declaration budgets and no global deadline. A deliberately tiny
declaration budget produced TIMEOUT with the exact active declaration, not a
checking verdict. Full CSLib acceptance is not asserted.


### Record-shaped nightly decisions in arithmetic workers (2026-11-18)

The nightly `Decidable` is a one-constructor record with Boolean data and a
`Bool.Reflects` proof. The previous candidate used two constructors and
`instDecidableEqBool`, which is absent from the minimal genuine `≤` closure.
Frame validation declined, leaving the UTF-8 encoder's division/remainder to
ordinary recursive reduction. Clearing irreducibility flags did not help.

The environment-aware candidate selects a record frame for the single-constructor
shape, keeps the original Boolean field, and computes its reflected proof by
cases. A closed equality elimination proves false differs from true without
an additional imported decision instance. Legacy candidates remain available
for two-constructor exports. The division, remainder, shift-right, GCD and bit
candidate paths use the environment-aware selector. All existing independent
signature, dependency, comparison, frame, argument, worker-step and entry checks
remain authoritative; there is no new arithmetic oracle or kernel rule.

The exact original 572676-byte nightly literal export (SHA256
`c24490005487712004eb16f524b4287473ff0d62a5b2ba121140402e46a316fc`)
is checked without adding a synthetic frame helper. Native regression tests
certify both actual div/mod entries in its checked predecessor environment and
reject a constant-zero frame and an incorrect Boolean data field. Public tests
check both readers, raw replay, zero-divisor cases, an incorrect quotient, and a
well-typed forged division function: false claims reject and true zero behavior
uses ordinary fallback. Candidate generation and its consumers' soundness and
totality proofs were recompiled normally.


Validation: on the exact unchanged input, incremental checking fell from
125.993273 seconds to 1.267746 seconds with byte-identical checked output
(SHA256 `16378ab376cca55822e94547b5bcd41eec9dcb4ff0af26830ed7253fb2f45884`).
Both readers and accepted-output raw replay pass within the dedicated 30-second
regression budget. The complete runtime pipeline passes, including 421 exact
streaming comparisons, 71 Lean and 119 Rocq incremental/replay cases and the
legacy arithmetic/string suites. Nine normally kernel-compiled entry, evaluator,
shift, combined-proposal and concrete-source audit targets have exactly the same
33 primitive names and full types as the generic reference entry validator and
previous audited reference. The production dependency/consumer proof builds pass.

The optional broad safechecker proof-test sweep still reports unchanged
unfolding-order failures in DeltaHeights, RecursiveExecution, NestedArgument and
ProductionComparison fixtures. Its unrelated long-running DirectQuot test was
stopped; artifact coverage consequently also lacks that fixture. Those existing
proof-test issues were not modified or represented as a successful full build.

## Check computed scalar operands before native arithmetic (2026-11-18)

The original downstream `sub_self_div_two._proof_1_2` stalls in its generated
Kronecker certificate. A captured closed `Nat.ble` compares shifted magnitudes
whose exponents still contain `Lean.Grind.CommRing.Mon.code_k`. Arithmetic
reification previously refused that application. In controls, the computed
monomial code causes an eight-second timeout while replacing it by its checked
value, 21, accepts the same shift in 0.046838 seconds. Even `id` around a
literal exponent reproduces the miss.

Closed unknown application operands can now propose checked scalar literals.
Open operands cannot be validated in the empty numeral-checking context, so
they retain ordinary symbolic comparison. New scalar candidates do not select native execution by themselves; recognized
operations evaluate them as operands. Root parsing and dedicated worker parsing
retain priority, including division beneath ordinary additions. Existing byte
and Unicode projection recipes retain their original readiness and selection.
The selectors also check candidate availability against the actual declarations
before redirecting execution. Unsupported applications retain lazy comparison.
Relevant wrapper syntax identifies argument or literal candidates without reducing
wrapper bodies or proof arguments, and a bounded monomial-code decoder
proposes the small code before exponentiation. The existing frozen numeral
checker checks the original operand's Nat type and conversion to each candidate.
Names and constructor positions remain hints. Correctness/totality proofs
compile with the existing assumptions; no new axioms, admissions, fuel or proof
reduction are introduced.

The separately extracted proved evaluator accepts the original Kronecker
certificate in 0.925418 seconds, and the unchanged original generated helper's
body in 2.606427 seconds, versus the previous 600-second timeout. The isolated
helper harness imports original dependencies without replaying their proofs;
it is not complete dependency acceptance. No proof or compatibility axiom is
substituted. Whole-file/incremental Lean fixture imports and raw replays pass.
Adversarial controls change the actual wrapper or `Mon.code_k` body to return
zero: the old claims reject, and the actual fallback result accepts.

The final normal production extraction checks the original helper body in
3.886470 seconds under concurrent validation load (131.333622 seconds including
import), without diagnostic linking adapters. This isolated harness still does
not replay dependency proofs. All required Rocq proofs and imported execution
fixtures rebuild. The complete original CSLib export is being checked again in
`full-replay-computed-scalars-integrated`, with no skipped proofs, no compatibility
assumptions and a 600-second per-declaration/translation watchdog.

The eligibility guards preserve existing byte/Unicode projection recipes. A
control reproducing the intermediate misclassification timed out at 20 seconds;
with that correction it accepts in 2.525263 seconds, versus 2.382818 seconds on
the original checker. All 29 primitive-string bridge controls pass. Root and
nested worker division have genuine/forged-result controls; changed wrapper and
monomial-code bodies are checked through their actual fallback behavior.

Evidence and reproducible controls are under
`/home/rocq4lean/cslib-sub-self-div-two-20261118`. Validation covers the full arithmetic, worker, Unicode, forged-body and
computed-scalar regression groups. The first full runtime run had three
13-universe fixture failures caused by stale export-library objects from before
the upstream universe-limit removal. Rebuilding the complete export library and
relinking cleared all three: direct import, accepted raw replay and exact
back-translation fixpoint. Final extended universe tests (13/65/128 parameters),
streaming differential (421 cases), incremental Lean (71 cases), and incremental
Rocq (119 cases) all pass. The full CSLib replay remains separate ongoing work;
these results do not claim complete library acceptance.

The complete original-corpus replay subsequently accepted the previously blocked
`sub_self_div_two._proof_1_2` at universe instances 0 and 1 in 3.319504 and
3.244502 seconds, with all original proofs retained. It later stopped with
`Fatal error: out of memory` under the 24-GiB address-space limit, after
40,547 checked declarations / 41,518 kernel acceptances including rechecks,
while checking `MvPolynomial.optionEquivLeft._proof_1` at instance 0. Recorded
wall time was 1:59:27 and peak RSS 20,010,140 KiB. This is a resource failure,
not final library acceptance; no additional proof was skipped or assumed.
The supervisor had stopped updating its status before the checker exited;
`full-replay-computed-scalars-integrated/result.json` explicitly reconstructs
the final state from the event log and process-resource summary.

## Bound exact native syntax sharing (2026-11-19)

Native Template constructors now share only exact immutable syntax. Hashes and
cached scope summaries select candidates; constructor tags, every payload field,
binder annotations and relevance, universe instances, predicates, branches and
recursive definitions must still match. Primitive floating-point payloads use
physical identity to preserve signed zero and NaN distinctions. Unsupported
constructor or nested-record schemas are rejected.

The weak table clears after one million insertions. Per-root lifting,
substitution and closedness caches retain at most 100,000 reference-computed
results, keyed by exact input, parameters and binder depth; their scopes are
restored even on exceptions. No typing or conversion verdict is cached, and no
proof body is reduced by sharing. Rocq definitions and mathematical assumptions
are unchanged; these optimizations remain within the trusted native runtime.

Translation of the unchanged original source prefix through
`MvPolynomial.optionEquivLeft._proof_1` completed in 357.825 seconds. Keeping
both resolved source and all 40,551 translated declarations alive after major
GC retained 66,642,400 words (about 0.50 GiB), versus the baseline
1,100,748,876 words (8.20 GiB). Peak sampled RSS was 1,226,715,136 bytes. The
diagnostic used a 12 GiB address-space limit and a 10 GiB RSS stop. It is a
translation-memory result, not kernel acceptance of the dependency prefix.

The isolated original helper still exceeded the 600-second diagnostic budget,
with peak RSS 198,897,664 bytes, versus approximately 2.1 GiB before sharing.
This fixes substantial syntax retention; it does not establish that the
remaining expensive reference reduction finishes within the declaration budget.

Native tests pass 18,486 payload, deliberate-collision, binder, original-algorithm
differential, deeply shared DAG, weak-GC and capacity checks. Complete pipeline
validation passed with zero main-suite failures, streaming/legacy equivalence,
incremental Lean and Rocq replay, and unbounded-universe controls. An ordinary
full original-source CSLib replay uses the production binary, a 12 GiB hard
address-space limit, a 10 GiB RSS stop and 600 seconds per declaration. It has
no proof substitutions or compatibility assumptions; live results are under
`/home/rocq4lean/cslib-downstream-20261118/full-replay-exact-sharing`.
Evidence and limits are in
`/home/rocq4lean/cslib-exact-sharing-20261119/report.json`.

## Decline expensive acceleration for tiny arithmetic (2026-11-19)

`List.Perm.bagInter_right._proof_1_3` exposed an arithmetic scheduling cost:
the normal isolated original-body check took 173.761245 seconds, whereas
retaining the proof and disabling arithmetic acceleration took 2.629381 seconds.
Instrumentation measured 1,261 whole-context validations, 187.623024 seconds of
a 192.156479-second profiled body check, and 8,640,892 inference constructions
inside those validations. Most occurred during selected execution rather than
explicit conversion proposals.

The worker driver now declines native execution and conversion proposals for
small numeric/Boolean recipes: each operand and intermediate is at most 16 and
recipe cost at most 16. Unknown scalar computations, large operands or hidden
large intermediates, byte/Unicode paths and worker operations retain their
existing selection. A surface-head check keeps unrelated syntax out of the
estimate. This is advisory scheduling, not runtime fuel; existing source
normalization assumptions and all actual carrier, typing, context and operation
validation remain. No typing/conversion verdict is cached, and no proof is
reduced by the estimator. There are no new axioms or termination assumptions.

The separately extracted final evaluator checks the same original body in
7.517836 seconds. Its instrumented variant performs 24 context validations
(98.1% fewer), spending 4.701874 seconds and 180,883 inference constructions in
them. These isolated checks import dependency views without replaying their
proofs; they are not full closure acceptance. Whole/incremental computed-scalar
and forged-small-operation tests pass, including changed actual function bodies
and false result rejection. All 29 primitive-string checks pass. Scheduling
proofs cover callback-free decline and cost/value boundaries. The normal
production library checks the original body in 7.263222 seconds (19.519050
seconds including import), about 24x faster than baseline, with peak sampled
RSS 81,154,048 bytes under a 4 GiB address-space/3 GiB RSS stop. There are no
diagnostic linking adapters or skipped proofs. The complete pipeline all/test
target passed with zero main-suite failures: 421 streaming differential cases,
71 incremental Lean cases, 119 incremental Rocq cases and the 13/65/128-parameter
universe and genuine mutual telescope controls. Computed-scalar, Unicode,
worker-equation and forged-function controls all passed. The separate
polynomial CPU blocker did not finish within a
240-second diagnostic bound and is not claimed fixed. Evidence:
`/home/rocq4lean/cslib-baginter-perf-20261119`.

## Recheck earlier slow CSLib declarations (2026-11-19)

Paired isolated checks of eight earlier slow declarations use identical
re-exported inputs and the same current native runtime. The baseline restores
only the archived pre-scheduling-fix WorkerBackend module; all other native
sources are byte-identical. Original type/body terms are checked against
canonical dependency views; dependency proofs are not replayed, and this is
not a complete CSLib acceptance result. There are no proof substitutions or
compatibility flags. Each case has a 240-second diagnostic deadline, each
process a 4 GiB address-space cap and 3 GiB RSS stop. All eight bodies passed.

| Declaration | Baseline body (s) | Current body (s) | Ratio |
| --- | ---: | ---: | ---: |
| `List.Perm.bagInter_right._proof_1_3` | 181.522 | 8.135 | 22.31x |
| `Finset.card_union_add_card_inter._proof_1_1` | 159.752 | 8.789 | 18.18x |
| `Nat.instLocallyFiniteOrder._proof_8` | 91.115 | 21.398 | 4.26x |
| `Nat.instLocallyFiniteOrder._proof_2` | 86.608 | 19.292 | 4.49x |
| `Nat.instLocallyFiniteOrder._proof_4` | 59.545 | 12.860 | 4.63x |
| `Nat.instLocallyFiniteOrder._proof_6` | 59.795 | 13.450 | 4.45x |
| `Generated long string literal` | 34.879 | 36.630 | 0.95x |
| `PPoly.natAbs_coeff_le._proof_1_3` | 145.682 | 158.504 | 0.92x |

The string/Kronecker rows use a repeated paired run with identical target
ordering and fresh processes. They are about 5%/9% slower, so the scheduling
change is not a universal speedup. The six arithmetic-heavy cases improve by
4.3--22.3x. Peak sampled RSS stayed below 140 MiB per process. No production
implementation was changed for this measurement. The full CSLib run remains
stopped at the separate MvPolynomial CPU blocker. Detailed inputs, hashes,
per-case limits and both measurement sets are in
`/home/rocq4lean/cslib-slow-recheck-20261119/report.json`.

## Prefer demanded projection and dependency unfolding (2026-11-19)

Adapt the projection/dependency scheduling idea from theostos/rocq commit
44740af89de678610705d8bd0433dc99e38bba8c to our existing Template machine.
Read-only head-spine and projected dictionary-field observations prefer a direct
head dependency or transparent projection wrapper over an unrelated higher-height
head. Matching projection wrappers (including one transparent alias) defer the
independent argument probe, allowing actual unfolding to discard unused arguments.
Marked height-zero definitions remain deferred; unknown/symmetric observations
keep height ordering. Every selected step unfolds the original body. Existing
unfolding soundness, demanded head-work progress and optional-probe readiness
proofs establish the new strategy without new conversion rules, axioms,
normalization assumptions, proof reduction or typing/conversion verdict caches.

Pure scheduling certificates cover misleading heights, direction/symmetry,
projection contexts, alias observation and marked-definition protection. The
original `ProjectionOrder` Lean fixture checks discarded arguments, retagged
records, required marked-definition fallback and changed relevant payloads in
whole/incremental modes with raw replay.

Paired isolated original `MvPolynomial.optionEquivLeft._proof_1` diagnostics infer
the declared type in 20.977949 seconds with the baseline and 0.176531 seconds with
the final separately extracted strategy. Its original body still exceeds the
300-second total diagnostic bound. Both retain original dependency views without
replaying their proofs, and neither uses proof substitution or compatibility.
Previously repaired controls still accept: `List.Perm.bagInter_right._proof_1_3`
8.312844 seconds and `Finset.card_union_add_card_inter._proof_1_1` 9.118087 seconds
for their original bodies in the same union import. Diagnostic processes have
4 GiB address-space and 3 GiB RSS-stop limits; the polynomial profile peaks below
212 MiB. The full original CSLib run remains stopped at its prior polynomial CPU
limit. Evidence: `/home/rocq4lean/cslib-delta-scheduling-20261119`.

The normal production library (no diagnostic linking adapters) confirms declared-
type inference at 0.179464 seconds, approximately 117 times faster than the paired
baseline. The original body did not finish in the 650-second total diagnostic
bound, with peak sampled RSS 197,648,384 bytes (about189 MiB). Its CPU blocker
remains unresolved; no complete dependency/kernel acceptance is claimed here.

Complete all-plus-test validation passed (exit0): core/downstream correctness and
execution proofs, new strategy certificates, genuine projection/irreducibility
regressions, arithmetic/Unicode/forgery/worker controls, zero main-suite failures,
421 exact streaming comparisons, 71 incremental Lean cases with raw replay,
119 incremental Rocq cases with exact outputs/raw replay, and unbounded-universe
controls13/65/128 including the genuine mutual telescope. The archived build/test
log and SHA256 are in the evidence report. No full CSLib replay was restarted.

### Preserve Lean reducibility hints in checked environments

Lean imports now retain each definition's exported reducibility hint. Regular
heights are stored as `h + 1`, abbreviations have a separate marker and positive
height, and opaque-hinted or irreducible declarations retain zero-height
speculative deferral. Bodies are still translated and kernel checked. Ordinary
Rocq quotations and generated declarations default to a non-abbreviation marker.
The optional raw `abbrev` field defaults to false, and checked-output replay
preserves it alongside height. The extra constant-record field requires fresh
native extraction and regeneration of old complete-environment Marshal snapshots.

Focused delta comparison gives an eligible abbreviation priority over a regular
head. Two abbreviation heads proceed to unfolding rather than first performing
argument congruence; ordinary heads retain that probe. Zero-height eligibility
and the retained reference comparison are unchanged. The soundness and progress
proofs use the existing generic focused-unfolding lemmas. Neither the PCUIC
conversion calculus nor kernel typing rules are broadened by these attributes.

Operational metadata is copied through erasure, nameless conversion, Template
translation, primitive typing witnesses and checked declaration views. Source
Lean normalization/read-back deliberately retains its previous canonical policy
(regular-zero definitions, opaque axioms/theorems): its semantic equivalence
contract ignores scheduling hints. Exact raw replay retains the actual metadata.

A genuine nightly fixture checks regular, abbreviation and irreducibility
metadata, an enormous shared-body alias example, both importers, exact raw replay
and rejection of an ill-typed abbreviation body. Six kernel-checked finite
scheduling examples cover both directions, two abbreviations, regular ordering,
zero-height deferral and argument-probe scheduling. Eight normal-kernel audits
cover focused soundness, argument probes, typed totality, recursive soundness and
completeness, normalization equivalence, read-back and reference translation;
primitive names and full types agree with the existing reference controls.

A same-fresh-backend control restores only the old imported dependency heights
and false abbreviation markers. Its captured polynomial dictionary comparison
succeeds in 9.934/9.947 seconds, versus 0.054/0.045 seconds with preserved hints.
The captured equality comparison exceeds the control's 60-second comparison
alarm, while the new scheduler succeeds in 0.019/0.010 seconds. These are isolated
judgments against body-preserving structural dependency views, not a proof of
full CSLib acceptance or dependency-proof replay.

Final validation compiled Common/Template, PCUIC, export/read-back, production
checker proofs and the set model normally. The complete runtime suite passed
with `R4A_TIMEOUT=300`, including 425 exact streaming comparisons, 71 Lean and
119 Rocq incremental/replay cases; the extracted-environment smoke compiled
447 OCaml files. All 1,436 source hashes were unchanged during validation.
The optional broader proof-test sweep retains four unchanged unfolding-order
fixture failures; its dependent DeltaFocus fixture is blocked by DeltaHeights,
and the unrelated optional quotient fixture was stopped after 619 CPU seconds.
Coverage reports these six artifacts as unavailable rather than successful.
The original polynomial proof still exceeds its 180-second declaration budget;
the captured conversion improvements do not establish full-proof acceptance.

The publication rebase also retains the concurrently added demanded projection
and dependency preferences. An eligible explicit Lean abbreviation takes
priority; otherwise those preferences still guide delta unfolding. Either
policy can defer argument congruence. Two additional operational examples check
both directions of this composition, and the upstream preference tests retain
their original assertions with the new default metadata field.

## Incremental verdicts without unused serialization (2026-11-19)

The no-output incremental CLI now uses separate Lean and Rocq finalizers that
return a verdict without constructing `print_env checked`. Requested output
continues through the original printing entry point. The scanners, actual
universe validation, declaration checks, progress observation, EOF acceptance
and late-error precedence are retained. The ordinary nonincremental CLI is
unchanged.

`TemplateIncrementalVerdict` proves bidirectional execution correspondence to
the existing incremental pipelines, preserving every outcome and diagnostic
while discarding only an accepted payload. Acceptance corollaries reuse the
existing kernel certificates and assumptions. The Driver dispatch has the
same correspondence. This adds no checker rule, extraction override, cache,
resource-policy change or new assumption.

The public regression corpus compares output-requested and verdict-only
runs for exact verdict/stdout/stderr and actual per-declaration progress,
including both source dialects/sort modes, malformed and late records, genuine
nightly arithmetic/strings/fixpoint proofs, mutual blocks and forged bodies.
Requested checked output remains nonempty and selected accepted outputs are
independently replayed through the raw no-output kernel path.

Normal compilation checked the correspondence theorems and both acceptance
corollaries; seven audited assumption maps match the original checked
pipelines (five new targets and two controls). Final targeted validation
passed 182 output/verdict/diagnostic/progress comparisons, 71 Lean and 119 Rocq
incremental/replay cases, 425 exact streaming comparisons, the downstream-arena
and strict-harness units, and the 447-file extracted-environment smoke. All
1,443 source hashes were unchanged during validation. Coverage still lists
only the six previously documented unavailable proof-test artifacts.

Matched no-output benchmarks use the same checker backend before/after, with
identical complete per-declaration event sequences (timing fields excluded).
On the historical 1,000-record fixture, ABBA means were 10.663843 to 6.675919
seconds; the 2,000-record single pair was 88.446790 to 79.254106 seconds.
A genuine downstream b0acc7a5 prefix of 2,534 source records, SHA256
`4d5f6b0d8087932de8285a7cad483b83a1c21fec64eb420bbd1bff4fcf1f4fc8`,
accepted in 105.397449 versus 86.972610 seconds; observed peak RSS fell from
3,195,992 to 136,508 KiB. This prefix completed 4,206 observed attempts and
returned 3,235 checked target declarations in both runs. Requested-output
controls remain byte-identical: 23,508,861 bytes, SHA256
`22e8a7de56f60164390a5367f3fcb3b023287b0ec31d12b4c9e9cac6770e88c1`.

The larger historical and downstream 3,000-record baseline attempts were
stopped while checking `Nat.Internal.Linear.Expr.denote_toPoly_go`, before
serialization; neither has a completed verdict or a claimed speedup. The
2,534-record downstream prefix ends immediately before that declaration.
Avoiding unused output does not resolve expensive individual proof checks or
establish full CSLib acceptance.

### Keep nested argument comparisons lazy (2026-11-20)

The original `MvPolynomial.optionEquivLeft._proof_1` body entered a weaker
independent argument oracle that expanded polynomial/algebra dictionaries in the
reference reducer. Its captured equality completes in the outer lazy comparator,
but not in that weaker frontend within the diagnostic deadline. Disabling native
arithmetic, selected backend execution or compact-demand dispatch did not resolve
it; the profile recorded no arithmetic context validation at the stall.

`UntypedOpaqueConversion` now gives argument probes another independent guarded
recursive/structural comparison layer. The composition is finite and acyclic;
none of its oracles calls the public comparator. Positive replay, structural
soundness/readiness and generic recursive completeness prove the integration
under the existing source, normalization, injectivity, guard and positivity
assumptions. No new axiom, admission, fuel parameter, equality rule, verdict cache
or SProp reduction is introduced. An isolated `Print Assumptions` audit exposes
the same primitive assumptions for the new and earlier structural proposals.

The normal production library checks the original polynomial body in 23.174829
seconds (60.060679 seconds including import, peak sampled RSS 176,381,952 bytes),
where the previous fresh runtime exceeded its 180-second diagnostic limit. This
isolated test imports canonical dependency views without checking their proofs;
it uses no source modification, compatibility assumption or linking adapter.
The original bag-intersection and Finset cardinality controls still accept in
8.815477 and 10.962767 seconds. These diagnostics are bounded at 4 GiB address
space with a proactive 3 GiB RSS stop and an 8 GiB host-memory reserve.

The complete original polynomial dependency replay and the full pipeline
regressions are tracked separately in
`/home/rocq4lean/cslib-nested-oracle-20261120`; their final results follow below.

The complete original exported dependency closure returned `ACCEPT`: checked
prefix 7,755, with 8,419 successful attempts including registration rechecks.
An initial 3 GiB RSS guard stopped unused output construction after all kernel
checks; repeating under the 12 GiB address-space / 10 GiB RSS limits completed
with about 8.77 GiB peak RSS. After integrating upstream `d7c06c22b`'s proved
verdict-only incremental path, the same original closure returned `ACCEPT` in
240.899 seconds, the polynomial body took 23.823491 seconds, and peak sampled
RSS fell to 319,248 KiB (about 312 MiB). No proof was skipped or replaced.

The full pipeline regression target completed with zero main-suite failures,
425 exact streaming comparisons, 71 incremental Lean cases, 119 incremental Rocq
cases, and unbounded universe counts 13/65/128. Following integration of the
output change, all affected protocol/streaming/incremental/universe checks were
rerun, including 182 verdict-only cases checking identical verdicts, diagnostics,
progress, requested output and raw replay. Genuine/adversarial computed scalars
and Lean hint preservation were also rerun successfully. The runtime/correctness
sources were byte-identical across that rebase. The full original CSLib replay
is restarted without skips or compatibility assumptions, with a 12 GiB hard
address-space limit, proactive 10 GiB RSS stop, 600 seconds per declaration and
an independent memory/supervisor watchdog.

### Do not schedule computed producers as getters (2026-11-20)

The original full replay exposed a regression at
`Nat.Internal.Linear.Expr.denote_toPoly_go`: previous runs checked it in about
0.12 seconds, while the nested-oracle replay reached the 600-second deadline.
A genuine 477 KiB dependency export reproduces it. In same-runtime controls,
disabling the extra oracle, abbreviation priority, arithmetic proposals or tiny
arithmetic scheduling does not resolve it; disabling matching-head projection
argument deferral does. The profile shows reference reduction through Nat.beq,
not expensive arithmetic context validation.

The captured deferred head is `Nat.mul`. Its body calls `Nat.brecOn`, whose
implementation projects a computed recursion result. The one-alias projection
observer incorrectly classifies this as a dictionary getter and suppresses
ordinary argument congruence. The direct projection observer now accepts only projections of
supplied variables or their projection paths. It does not strip producer-binding
lets; case-encoded getters must scrutinize such a supplied source and return an
actual constructor-bound field rather than an outer parameter. This is only a
scheduling observation: original bodies, irreducibility protection, successful
probe checks and ordinary fallback remain unchanged. Core soundness, progress
and argument-readiness proofs compile with the existing assumptions.

Pure certificates cover computed/let-bound producers, their aliases, preserved
nested getters and constructor versus outer branch variables. A genuine Lean
fixture includes the original Nat theorem and all of its dependency proofs;
whole and incremental checks, raw replay and forged-proof rejection pass. The
complete fixture is now part of the normal pipeline regression suite.

The copied-runtime control checks the original Nat body in 0.109390 seconds and
retains the polynomial body improvement (23.159149 seconds). These isolated body
measurements import canonical dependency views rather than replaying their
proofs. Native diagnostics use 4 GiB address space, a proactive 3 GiB RSS stop,
an 8 GiB host reserve and disabled core dumps. Final integrated timings and
pipeline validation are tracked in
`/home/rocq4lean/cslib-nat-linear-regression-20261120`.

The normal production library confirms 0.096981 seconds for the original Nat
body and 23.270254 seconds for the polynomial body, with original dependency
views and no linking adapters. The restarted full original CSLib run accepts
`Nat.Internal.Linear.Expr.denote_toPoly_go@0` in 0.131509 seconds at the same
checked prefix (3,235 before, 3,236 after) where the previous run timed out.
It continues without skips or compatibility assumptions, with 12 GiB address
space, an independent 10 GiB RSS watchdog and a 600-second declaration limit.

The complete normal pipeline all-plus-test target exits zero. The main suite
reports zero failures, including the new original-proof Nat regression, pure
projection certificates, computed-scalar and tiny-operation forgery controls,
Unicode, division/bitwise/GCD and open worker equations. Post-suite checks pass
425 streaming comparisons with exact verdict/diagnostic/output equality,
71 incremental Lean and 119 incremental Rocq cases with accepted raw replay,
universes 13/65/128 and the genuine mutual telescope, and 182 verdict-only cases
with matching diagnostics/progress, requested output and raw replay. Full logs,
source/binary hashes and original-context timing events are archived in the
evidence directory above. No full CSLib acceptance is claimed while its guarded
original replay remains running.

## Positive argument congruence for shared demanded heads (2026-11-20)

The unchanged nightly `ENNReal.inv_two_add_inv_two` proof exceeded the existing
180-second declaration budget. Its declared type checked in 0.010 seconds, but
body conversion repeatedly unfolded common operator/getter abbreviations such
as `HDiv.hDiv`, `HMul.hMul` and `HAdd.hAdd`. A 90-second body profile placed
79.35% of inclusive CPU samples in arithmetic request selection and 45.23% of
flat samples in kernel-name comparison; inclusive measurements overlap.

`TemplateLazyHead.defer_arguments` now preserves positive argument congruence
when the demanded constant names match, before considering abbreviation/getter
deferral. Actual universe-instance and argument checks remain unchanged. A
negative/unknown argument probe does not reject an application: original
unfolding and retained conversion remain in charge, including noninjective
getters. Different-head abbreviation/dependency priorities, zero-height
restrictions, arithmetic proposals, reference validators and kernel rules are
unchanged. Existing soundness and definedness proof statements are retained.

Operational certificates cover shared abbreviations/getters, declined negative
probes, mismatched universe instances and existing different-head ordering.
The genuine nightly `SameHeadCongruence` fixture checks retained proofs around
an enormous recursive getter, a dependent motive, a binder, unequal discarded
arguments and a forged payload claim through both readers and exact raw replay.
The original large ENNReal and polynomial closures are validated separately;
structurally viewing their original dependencies does not replay their proofs.

Final fresh-runtime validation checked the original `ENNReal.inv_two_add_inv_two`
proof in 0.127993 seconds after 118 seconds of import/structural preparation; the
previous isolated run exceeded 180 seconds of declaration checking. The original
`MvPolynomial.optionEquivLeft._proof_1` still accepts in 24.134016 seconds. These
isolated runs retain dependency bodies but do not replay their proofs. An invalid
ENNReal proof body rejects. Normal production/model builds and six normal-kernel
audits passed with identical 33 primitive assumption names and full types. The
complete runtime pipeline passed with a 300-second regression budget: 429 exact
batch/streaming comparisons, 71 Lean and 119 Rocq incremental/replay cases, and
182 verdict/output/progress equivalence cases. Extracted-environment smoke passed.
The six previously unavailable proof-test artifacts remain explicitly reported by
coverage; this change does not claim a successful build of those fixtures.

## Cache exact literal demand in syntax metadata (2026-11-20)

Pulled the other agent's `ea2a86ae2` same-head positive-congruence update before
this integration. Compact arithmetic dispatch now consults two exact bits packed
in the existing native scope-summary word: literal presence along its actual
App/Proj/Let traversal, and constant-candidate presence along that same path.
Binder types/bodies, case/fix/array payloads and let types are not added to that
traversal. Possible aliases retain the original relevant-constant candidate
lookup. Open terms with closed computations retain the same dispatch result.

`syntax_demand_fast_exact` proves equality with the original callback-based walk
for every callback; the backend's `arithmetic_compact_demand_exact` specializes
it. Its primitive assumptions match the existing `syntax_summary_exact` theorem.
No closedness scheduling gate, new axiom, proof reduction, fuel bound, typing or
conversion verdict cache is introduced. Native accessors and constructor metadata
remain part of the existing trusted extraction/runtime boundary; the representation
uses the same two metadata fields and NDJSON is unchanged.

Native differential tests compare literal/constant flags, original support
metadata and both callback choices with independent recursive references,
including open terms, noncanonical spines, overflow and deeply shared DAGs.
The transformer rewrites only the intended root accessors and rejects changed
accessor schemas before mutation; nested/local name collisions remain untouched.
Five native-transform tool tests pass. Full checker tests and normal production
benchmarks are recorded after completion below. Evidence:
`/home/rocq4lean/cslib-literal-metadata-integration-20261120`.

The normal production checker passes 105,364 syntax-summary/demand/reference/GC
checks and 18,486 exact-sharing checks. In a matched same-executable control
containing the other agent's congruence change on both sides, the original
Kronecker helper body takes 15.136352s with the callback walk versus 12.317842s
with metadata (1.229x). A normal-library original-body check takes 12.313287s;
Nat-linear and polynomial controls take 0.122965s and 21.116579s respectively.
These diagnostics import canonical dependency views without replaying their
proofs; they are not full-library acceptance. Each uses 4GiB address space,
3GiB RSS stop, no core dumps and an 8GiB host reserve. No proof/body replacement
or compatibility flag is involved. Full runtime validation follows below.

The complete pipeline all-plus-test build exits zero, with main suite failures:0.
It includes original-proof Nat-linear, same-head/projection scheduling, literal
hints, computed scalars, Unicode and genuine/forged worker controls; 429 exact
streaming comparisons, 71 incremental Lean and 119 incremental Rocq cases with
accepted raw replay; universe counts 13/65/128 plus genuine mutual telescope;
and 182 verdict-only cases matching verdicts, diagnostics, progress and requested
output/replay. All required checker proofs and new pure scheduling certificates
compiled. The final test log and SHA256 are archived in the evidence report.
The original full CSLib replay is resumed separately under the existing 12GiB
address-space, independent 10GiB RSS/low-host-memory guard and 600s declaration
budget, with unchanged input and no skipped proofs or compatibility assumptions.


## Check closed local data before arithmetic evaluation (2026-11-20)

The original `Polynomial.coeff_mul_X_pow._proof_1_1@0` stopped the full
CSLib replay at its 600-second declaration deadline. Its reflected integer
certificate left a closed local `m₁ := Mon.unit` as `#5` inside
`Mon.code_k 2 #5`. The resulting apparent open operand prevented arithmetic
reification, and ordinary unary Nat reduction encountered magnitudes up to
`2^40`. Disabling arithmetic selection, conversion proposals, abbreviation
priority, projection preferences or the extra oracle layer did not fix it.

A declined Boolean WHNF proposal can now observe closed Relevant local data.
It validates the original context and actual Boolean carrier/functions,
evaluates the candidate, independently type-checks the original expression,
and checks original-to-candidate conversion with the completed non-arithmetic
comparator. Only a successful check may return the computed Boolean. Source
soundness and totality reconstruct the original reference execution, without
assuming candidate construction correct. Irrelevant proofs and open definitions
are not expanded. Unrelated requests use the original proposal directly.
Existing proposals, bodies, fallback, mathematical assumptions and SProp policy
are preserved; no axioms, admissions, fuel or typing/conversion-result cache
were added. The new soundness theorem has the same 33 named primitive
assumptions as the existing Boolean-head proposal.

The final normal production library checks the unchanged original helper body
in 1.516945 seconds. This isolated benchmark imports canonical dependency views;
it does not replay their proofs or establish full-library acceptance. It uses
4 GiB address space, a proactive 3 GiB RSS stop, core dumps disabled and an
8 GiB host reserve. A genuine fixture checks local monomial/numeral data and an
unused opaque proof; whole/incremental modes, raw replay, final-proof-only data
mutations and forged proofs are covered. Pure certificates also cover irrelevant
and open-definition refusal and binder-depth preservation.

Evidence: `/home/rocq4lean/cslib-coeff-mul-x-perf-20261120`.

The preceding full-run timing log was also scanned for possible repeats. Three
other named slow bodies present in this same genuine export were checked with
the baseline and final libraries against identical imported source/tails:
`OfSemiring.mul_helper@0` exceeds the 150-second diagnostic bound in both;
private `KList.denote_eq._proof_1_1@0` takes 25.113869 versus 25.649108 seconds;
private `PPoly.natAbs_coeff_le._proof_1_3@0` takes 117.765202 versus 125.148342
seconds. No further instance of the repaired blocker is confirmed: these
controls do not improve (about 2% and 6% slower, respectively). Generated long
strings and choice-based `Infinite.natEmbeddingAux.eq_def` remain separate
slow-case groups. This is not a claim that all old slow declarations are fixed.
An initial unconditional fallback wrapper added measurable overhead; the final
code adds that wrapper only for Boolean-operation WHNF requests.

The full all-plus-test target completed with exit zero and no main-suite
failures. All required new/downstream checker proofs and fixtures compiled;
local-data tests passed both readers, raw replay and negative mutations.
Existing Unicode, scalar, division/GCD/bitwise, forged-function/context and open
worker-equation controls passed. Post-suite coverage passed 429 exact streaming
comparisons, 71 incremental Lean and 119 incremental Rocq raw-replay cases,
unbounded universes 13/65/128 with genuine 13/14 mutual telescopes, and 182
verdict-only protocol/output/progress/raw-replay cases. Final logs and hashes
are archived with the normal benchmark, named-assumption audit and similar-case
comparison in the evidence directory.


## Reduce exposed projections before native head execution (2026-11-21)

The original full CSLib replay reached `Complex.exp_zero@0`, then exceeded its
600-second declaration budget at checked prefix 60,359. Captured local request
3,281 is a Subtype field projection over constructor-encoded rational
Cauchy-sequence data containing `Nat.factorial 0`. The compact-demand bit alone
selected eager independent backend execution for this non-arithmetic request.
The term is closed, so a closedness guard did not help. An extra argument
oracle, abbreviation/priority changes and getter-deferral controls also timed
out; there was only one cheap context validation.

The worker driver now suppresses only broad compact-demand dispatch for local
WHNF requests satisfying its existing exposed-projection comparison exclusion.
Ordinary reduction exposes the field first unless a dedicated character,
Boolean, string or arithmetic/worker recognizer independently selects it.
Byte-sized projection bounds retain their existing exception and all proposal
validators remain. A first blanket guard caused a wrong-Unicode rejection
timeout; narrowing the rule to the compact bit restores all 29 primitive-string
controls. New certificates preserve dedicated character and string routing.
Backend soundness, totality and completed-source refinement compile under the
same assumptions. There are no new axioms, admissions, conversion rules, fuel,
proof reductions or typing/conversion-result caches.

New scheduling certificates cover an incidental literal in a constructor
record, arbitrary-context retained head execution, comparison fallback,
byte-sized projection acceleration, arithmetic with projection operands, and
blocked sources. A genuine `ProjectionArithmetic` fixture covers ignored large
literals, an opaque proof field, byte arithmetic, requested raw replay and
rejection of a changed relevant result in whole and incremental modes.

The identical-executable diagnostic control with only compact-demand dispatch
omitted checked the original Complex proof body in 0.648551 seconds; its normal
selector exceeded a 90-second total bound. The narrower exposed-projection
prototype checked that body in 0.707946 seconds, the original coefficient helper
in 1.075159 seconds and the Kronecker helper in 12.350001 seconds. These are
original-body checks with imported canonical dependency views, not dependency
proof replay. They retain all original bodies and use no compatibility option.
Native diagnostic limits remain 4 GiB address space, 3 GiB RSS safety stop and
an 8 GiB host-memory reserve, with bounded CPU/wall time and no core dumps.
Evidence: `/home/rocq4lean/cslib-complex-exp-zero-20261121`.

The final normal production library checks the original Complex body in
0.762390 seconds, the coefficient helper in 1.454617 seconds and the Kronecker
helper in 12.511075 seconds. No diagnostic adapters are linked. These timings
retain original bodies and imported canonical dependency views; they do not
claim dependency-proof replay or full CSLib acceptance.

The complete final pipeline all-plus-test target exits zero with main failures
0. It passes the new whole/incremental exposed-projection fixture and all 29
primitive-string bridge checks, including wrong-Unicode rejection; existing
local-data, scalar, division/bitwise/GCD, forged-function and open-worker
controls also pass. Post-suite checks pass 429 exact streaming comparisons,
71 incremental Lean and 119 incremental Rocq cases with raw replay, universe
counts 13/65/128 and the genuine 13-family/14-recursor mutual telescope, plus
182 verdict-only cases with matching diagnostics/progress/output/replay.
All required backend/source proofs and execution fixtures compile. The final
code suppresses only incidental compact demand, preserving dedicated selectors.

An unchanged original full-CSLib replay is restarted after publication, with
no skipped proofs or compatibility assumptions, a 600-second per-declaration
deadline, 12 GiB address-space cap and independent 10 GiB RSS watchdog. Its
results are separate from the isolated original-body timings above.


## Retain lazy unfolding for open dependent prefixes (2026-11-21)

The original `Infinite.natEmbeddingAux.eq_def` had accepted in 23–30 seconds
in older full runs, but the current same-head policy took 433.177442 seconds
at `@0` and 427.301135 seconds at `@1`. Captured argument probes compared
recursive `pmap`/classical-choice packages under `Subtype.val` before unfolding.
Disabling arithmetic, abbreviation priority or one isolated head did not repair
this; globally disabling same-head priority or the stronger nested oracle did,
but would discard benefits needed by other proofs.

Same-head congruence now overrides abbreviation/getter-first scheduling for
closed terms, closed value prefixes, or projected methods whose declaration
returns a function after the getter parameters. Closed type parameters alone
are not a value prefix. The method check preserves multiple open method
arguments and local instances without treating a dependent value projection
as a method merely because its instantiated value can be applied. Other open
dependent abbreviations retain ordinary unfolding-first scheduling. All
observations are advisory syntax inspection; the same independently certified
positive probes, irreducibility guard, demanded unfolding and unrestricted
fallback remain. Existing soundness/readiness proofs compile unchanged, with
no new equality rule, normalization assumption, fuel or verdict cache.

The expanded genuine same-head fixture passes both readers, exact raw replay
and relevant-payload forgery rejection, including huge unary getters, multiple
method arguments, local instances, motive transport and noninjective fallback.
New pure certificates also show that an arbitrary argument callback is not
executed for the open-dependent-abbreviation case, and distinguish function
fields from dependent value fields.

Final copied-runtime original-body checks accepted the embedding equation in
49.954370 seconds at `@0` and 47.500573 seconds at `@1`; the latter export uses
a kernel-checked alias instantiating the original theorem at universe zero,
without changing the original proof. The polynomial control accepted in
20.919135 seconds and ENNReal retained subsecond checking. A matched same-binary
repeat accepted `@0` in 49.116147 seconds; the old policy exceeded the 150-second
total diagnostic bound. These harnesses import canonical dependency views,
not their kernel-proof replay. Native cases use 4 GiB address space, a 3 GiB
RSS stop, an 8 GiB host-memory reserve, bounded wall/CPU time and no core dumps.
Evidence: `/home/rocq4lean/cslib-nat-embedding-fix-20261121`. The existing full
CSLib run and independent watchdog are left untouched. Final normal-runtime
benchmarks and complete pipeline validation are recorded below when complete.


The normal production library (no diagnostic adapters) checks the original
bodies at `@0` in 49.090463 seconds and `@1` in 47.840557 seconds. ENNReal is
0.072431 seconds and the polynomial control 20.495522 seconds. Earlier
bagInter/Finset controls accept in 8.310496/10.250536 seconds. These isolated
measurements still import dependency views rather than replaying their proofs.
Separate ordinary `--incremental --lean` CLI checks replayed both complete
exported dependency closures and returned ACCEPT in 122.614248/182.173411 seconds,
including input preparation and all dependency checks. Peak sampled RSS was
150163456/159227904 bytes under the 4 GiB/3 GiB safeguards. The universe-zero
alias only selects the original `@1` instance; its original proof is checked.
No skipped proof or compatibility assumption is involved. The existing full
CSLib replay remains separate and continues with its frozen earlier checker.


The final complete pipeline all-plus-test target exited zero. Main runtime
failures: zero. Strengthened same-head getter/method/local-instance/motive and
forged-payload controls, all prior arithmetic/Unicode/projection/local-data,
worker-equation and measure-worker groups passed. Post-suite checks passed
429 exact streaming verdict/diagnostic/output comparisons, 71 incremental Lean
and 119 incremental Rocq cases with accepted raw replay, universe parameters
13/65/128 and the genuine 13-family/14-recursor telescope, plus 182 verdict-only
cases preserving diagnostics, progress, requested output and replay. The full
log and SHA256 are archived in the evidence report. There was no broad rollback
of the nested oracle or same-head scheduling. The recovered embedding timings
remain above the historical 23–30-second path; the measured polynomial, ENNReal,
method, bagInter and Finset benefits are retained in the tested controls.

### Check closed reflected certificates (2026-11-21)

The original `Real.sin_pos_of_pos_of_le_one._proof_1_3@0` exceeded its
600-second full-CSLib declaration bound.  A captured Boolean comparison
contained local polynomial data in `Linarith.le_lt_combine_cert`; retained
computation of that same certificate took seconds, while speculative delta
reconstruction grew to nearly one megabyte after 1,000 steps.  Checking the
closed local-data candidate exposed a second missed optimization in
`cancel_var_cert`: integer remainder used a divisor represented by
`Int.natAbs_k (Int.pow_k 6 (Mon.degreeOf_k ...))` rather than a literal six.

The implementation adds read-only integer-magnitude and monomial-degree
candidate observations, followed by the existing original-term numeral,
carrier and function checks.  Existing worker parsers retain priority; a
closed scalar candidate is considered only when those parsers decline.

A new checked Boolean certificate path resolves transitive closed Relevant
local data.  It independently checks the original context, original Boolean
term and closed candidate; checks their conversion using the completed
comparison; and positively checks the candidate's Boolean result using a
frozen preceding arithmetic backend in the empty context.  False is returned
only after a separate positive comparison with `Bool.false`, never merely
because comparison with true failed.  Existing proposal successes retain
priority.  Unrelated and primitive-Boolean requests keep their original path.

Rocq soundness and totality proofs reconstruct execution of the original
request using the existing typed comparison, weakening and Boolean reduction
contracts.  The frozen backend composition is acyclic.  Candidate discovery
is not a correctness assumption.  There are no new axioms, admissions, fuel
limits, typing/conversion verdict caches or SProp proof reductions.  Separate
assumption audits of the preceding local Boolean proposal and new certificate
proposal have the same 33 qualified primitive assumptions.

Genuine `ClosedCertificates` fixtures cover local/transitive data, both
Boolean results, magnitude, remainder and computed-degree operands.  Pure
scope tests cover Irrelevant/open definitions and binder depth; the Python
regression checks both readers, requested raw replay, changed data and forged
proof rejection.  Complete integrated validation and original-proof replay
are recorded below after they finish.  Investigation/provenance artifacts are
in `/home/rocq4lean/cslib-sin-positive-check-20261121`.

Normal production-library original-body checks (without diagnostic linking
adapters) accepted the sine helper in 133.295216 seconds, the coefficient
helper in 1.203736 seconds, the polynomial helper in 20.540050 seconds and
the Kronecker helper in 14.272487 seconds.  These isolated measurements retain
original bodies and canonical dependency views but do not replay dependency
proofs; an ordinary complete exported-dependency replay is tracked separately.
All native measurements use bounded address space and proactive RSS stops.

The complete original exported dependency closure returned ACCEPT, exit 0,
in 871.527714 seconds: 11,256 checked declarations and 12,066 successful
checks including rechecks.  The original sine helper itself took 140.577208
seconds, below the previous 600-second deadline.  Peak sampled RSS was
488,908 KiB (about 477 MiB), below the 3 GiB proactive stop and 4 GiB address
space cap.  Original input and executable hashes remained unchanged.  No
proof was skipped and no compatibility assumption was enabled.

The normal-library regression controls also accepted Nat embedding in
49.811743 seconds, ENNReal in 0.080609 seconds and Complex exponential in
0.807874 seconds.  Complete all-plus-test validation exited 0 with main
failures 0, 429 exact streaming comparisons, 71 incremental Lean and 119
incremental Rocq cases with accepted raw replay, 182 verdict-only cases,
universe counts 13/65/128 and the genuine mutual telescope.  Both new fixture
readers passed genuine true/false certificates, raw replay, changed-data and
forged-proof controls.  Existing arithmetic, Unicode, same-head, local-data,
worker-equation and negative-function/instance tests passed.  The assumption
audit, original-source timing receipts, complete closure receipt and archived
pipeline log are retained with their hashes in the investigation directory.
The full CSLib replay is a separate run and is not claimed accepted here.

### Stage arithmetic context validation (2026-11-22)

Investigated all seven original declarations recorded by the conditional timeout
collector. The subsequence helpers reached a frozen context validator that
unfolded `Nat.beq` on neighboring values near 100,000,000 (`fixedVar`), rather than
using the already certified literal worker. Repeated context validation also
accounted for much of the tree-balancing proof's inference work.

Added a generic arithmetic stage with an explicit typed-context validation
contract, and instantiated it using the preceding certified worker. Its own
context validation remains reference-based, so execution is acyclic. Existing
proposal, carrier, function, context and conversion checks are retained. The
source refinement and completeness proofs compile with the existing assumptions;
no axiom, admission, termination fuel, proof evaluation or verdict cache was
introduced. The old/new constant-check soundness audits have the same 33 named
primitive assumptions. Experimental inference-result memoization and alternative
scalar/scheduling changes were not deployed.

Original-body results under the normal staged driver, with canonical dependency
views imported but not proof-replayed:

| Previous timeout | Body result |
| --- | --- |
| subsequence `_proof_1_4` | accepted, 3.208498s |
| subsequence `_proof_1_5` | accepted, 4.983943s |
| `balanceL._proof_12` | accepted, 268.371316s |
| `balanceL._proof_15` | accepted, 504.121185s |
| `Complex.sin_bound._proof_1_4` | still exceeds 600s |
| `Nat.even_add._proof_1_1` | still exceeds 600s |
| `Nat.odd_add._proof_1_1` | still exceeds 600s |

The complete original exported subsequence dependency closure separately returned
ordinary `ACCEPT` in 83.580223s, peak sampled RSS 135,319,552 bytes, without timeout
assumptions or compatibility transformations. No complete tree-balancing closure
acceptance is claimed from the isolated body measurements. New genuine large-index
context tests pass both readers and raw replay; changing the local family to an
incompatible type is rejected.

The final all-plus-test run exited zero: main suite zero failures, 429 exact
streaming comparisons, 71 incremental Lean and 119 incremental Rocq raw-replay
cases, universe parameters 13/65/128 and genuine 13-family/14-recursor mutual
telescope, and 182 verdict-only/output/progress cases. Earlier proof-routing and
finite-execution fixture failures were repaired; their logs are retained.

Evidence, bounded diagnostics, unresolved-case captures and final test log:
`/home/rocq4lean/cslib-seven-timeouts-20261121`. Original body diagnostics used
4 GiB address-space/3 GiB RSS bounds; sine and parity remained CPU timeouts.
The separate diagnostic timeout collector is rebuilt against this implementation
and retested. Its next run retains only the three unresolved names as initial
unchecked assumptions; it checks the other four again and records any additional
timeouts. Collection remains conditional and never reports certified full CSLib
acceptance. The new collector uses 16 GiB virtual-address space but the same
independent 10 GiB RSS stop and 8 GiB host reserve; the prior collector exhausted
its 12 GiB address space below the RSS threshold. Original input and old results
are preserved.

## Share checked string byte certificates (2026-11-22)

Upstream MetaRocq quotes primitive strings atomically and extracts their payloads
and comparison through Pstring. The Lean bridge already uses that payload, but
must check the original Lean String representation and its UTF-8 byte relation.
An isolated generated LawfulOrderBEq message took35.622557s to check; sampled
stacks included repeated structural views and constructor-telescope instantiation.

The expected byte list is now emitted behind ordinary transparent definitions
with at most16 constructor cells per body. The dependent identity certificate
refers to the root definition. All block bodies, the original String value and
the byte certificate remain kernel-checked. Character lists, the Lean String
carrier/constructors, primitive payload, actual encoder and irrelevant validity
proof treatment are unchanged. This is a conservative bridge optimization, not
a new primitive typing/conversion rule. Sixteen is representation granularity,
not a search limit; construction recurses over the complete payload.

A first experiment also blocked character lists, but it regressed a Unicode
boundary case3.24s to101.65s and timed out an existing string test. That variant
was discarded. Same-executable controls that vary only the generated blocks
accepted a long message in72.878600s with no blocks,45.491791s with byte-only
blocks and71.452114s with character-only blocks. These complete incremental CLI
checks include checking all generated helper declarations.

The final normal checker accepted the same message in45.129833s against the
original checker's72.337084s, and a LawfulOrderOrd message containing Unicode
in28.942065s against53.302207s. The original generated declaration's isolated
body check improved35.622557s to6.130659s, but that benchmark imports canonical
dependency views without replaying their proofs; use complete CLI figures to
assess overall benefit. No original declaration body was replaced or extra mathematical axiom introduced.

Representation certificates cover empty/15/16/17/33-element lists, dependency
order and actual retained bodies. Adversarial raw replay changes a byte-block
payload while preserving its list type and original string certificate, and
separately supplies an ill-typed block body; both reject. Multibyte scalars straddle
16-byte boundaries. All29 original Unicode/forged-helper controls passed on the
byte-only prototype; final normal suite validation follows in the evidence.

Evidence: /home/rocq4lean/cslib-string-perf-20261122. The existing live conditional
CSLib collector and independent memory watchdog were left untouched.

The full export-library and normal pipeline all-plus-test builds finished with
exit0 and zero main-suite failures. All32 primitive-string cases passed, as did
429 exact streaming comparisons,71 incremental Lean and119 incremental Rocq
cases with accepted raw replay,182 verdict-only protocol/output/replay cases,
and universe parameters13/65/128 with the genuine13family/14recursor telescope.
The final15/16/17 pure-boundary examples compiled separately, and the final
multibyte-boundary/changed-payload/ill-typed-block cases were rerun successfully
after their test-only strengthening. Runtime code was unchanged by that amendment.
The archived pipeline log and provenance are in the evidence report. Existing
conditional collection continues on its frozen older executable.

### Compare observed byte data through native strings (2026-11-23)

Added a proved positive conversion shortcut for the byte lists in imported
string certificates. A finite recognizer observes actual relevant constructor
heads through the existing arithmetic-aware backend. It retains original
constructor identities, universe instances and argument observations; it never
identifies Lean's String carrier with Rocq's primitive carrier. Packing the
observed bytes into a primitive string is checked by exact readback. Positive
`PrimString.compare` equality then implies equality of the observed constructor
data and ordinary conversion of the original terms. Unknown data, mismatches
and unsupported shapes retain the original comparator. The recognition bounds
only cause decline; they are not evaluation fuel or termination assumptions.

The reader's original-graph refinement, typed definedness, constructor/head
soundness, positive payload comparison and whole untyped engine soundness and
completeness are proved under the preceding normalization, injectivity and
source contracts. No axiom, admission, conversion rule, typing/conversion
verdict cache or SProp proof reduction was added. The public old/new completeness
assumption audits have the same 33 primitive assumptions. The other agent's
nested-recursive-helper import change (`57c4462f5`) is preserved.

Initial scheduling is deliberately limited to syntactically observed ASCII
expected-byte blocks. The observation inspects retained data, not merely a
literal's name; the name only supplies an attempt hint. Multibyte, unknown or
larger cases use ordinary conversion. Direct codec tests cover UTF-8 bytes,
NUL, 255, unequal values, malformed fields, distinct carriers and checked-pack
refusal at 256. Original UTF-8 validity, character/string interfaces and the
byte certificate are still checked. Existing altered-interface and changed-byte
negative controls remain essential.

Controlled normalizer experiments rejected plain unaccelerated list exposure:
it improved the older regression message but slowed matched-nightly messages
and timed out on multibyte data. The final path uses the preceding checked
arithmetic-aware backend. In the same diagnostic executable the matched-nightly
two-message input took 7.183615s with native comparison disabled and 3.123059s
with this normalization. The final normal production checker takes 3.003431s
for the same input, 2.502961s for the multibyte boundary input (ordinary fallback)
and 42.042s for the older Lean 4.34 regression message. These are complete
ordinary incremental source checks including generated helpers. They are not
isolated-body timings. The original polynomial control also accepts in
20.521482s; its diagnostic imports canonical dependency views rather than
replaying their proofs. Evidence and exact receipts are in
`/home/rocq4lean/cslib-native-byte-compare-20261123`.

Final validation: the required source proofs and finite-execution fixtures
rebuilt, and the complete pipeline all-plus-test run exited zero with no main
suite failures. All 32 primitive-string genuine/negative controls passed,
including wrong ordinary Unicode, forged character/byte/string functions,
multibyte block boundaries and changed/ill-typed certificate blocks. Streaming
passed 429 exact verdict/diagnostic/output comparisons; incremental Lean passed
71 accepted-raw-replay cases, Rocq incremental 119, and verdict-only 182 cases.
Universe counts 13/65/128 and the genuine mutual telescope checks passed.
The sine control retained its original body and accepted in 130.953078s
(imported dependency views, not dependency-proof replay). The existing frozen
conditional CSLib collector and its independent memory watchdog were untouched.

### Reuse established arithmetic-context evidence (2026-11-23)

The list-count timeout profile repeatedly ran the same full context validators.
Added separate equality-bearing reference hooks for the original and preceding-
stage validators. Their Rocq computations remain exactly the original context
checks. The native realizations reuse only successful observations for matching
immutable inputs: declaration prefix, universe comparison, sort/instance
callbacks, and every local name/relevance/type/body field. Base and staged
namespaces are distinct. Failure and interruption never create evidence; a miss
runs the unchanged validator. No term-inference or conversion answers are stored.

The trusted native realization uses weak environment/context keys, at most eight
live environment buckets per layer, four callback namespaces per environment,
and 512 context entries per namespace, with cleanup/eviction. Binder names use
byte-wise slice comparison rather than comparing entire mapped source buffers.
The native transformer rejects additions/changes to the enumerated context and
binder record fields. Mock-runtime tests cover changed fields and namespaces,
stage separation, equivalent name encodings, failure/exception handling, weak
collection (including callback/environment cycles), and capacity eviction. These
mock observations are not synthetic kernel typing witnesses.

The original private `List.count_offDiag_eq_mul_sub_ite._proof_1_3@0` body now
checks in 10.233146 seconds through the normal production library. The unchanged
profiled path exceeded its 60-second body bound; disabling acceleration entirely
had checked it in 2.095526 seconds, so the remaining first-time validation costs
are not eliminated. A same-runtime preliminary experiment measured 44.375439s
with only base evidence reuse and 7.405470s with both layers. Isolated timings
import/canonicalize dependency views rather than checking their proofs. Separately,
the ordinary production CLI checked the complete original exported OffDiag
closure and returned ACCEPT in 197.702946s, peak RSS 208,154,624 bytes, with no
skipped proofs or compatibility options. These are not full CSLib acceptance.
The sampled even-add and tree bodies still exceeded their 60-second bounds;
this is not a repair of all timeout families.

Both modified reference correctness proofs and the downstream checker proof
chain compiled. The old/new named primitive assumption sets match (33 names);
no new mathematical axiom, admission, fuel bound or SProp proof reduction was
introduced. The new runtime extends the existing trusted reference-observation
sharing boundary. During the full test target, normal runtime/native/arithmetic/
string/forgery groups passed; two standalone worker extractions initially failed
to link because their helper omitted the new runtime module. Fixed that helper,
then reran both complete worker-equation and measure-worker-equation suites:
both passed. All post-suite checks passed: 429 exact streaming comparisons,
71 incremental Lean and 119 incremental Rocq cases with accepted raw replay,
182 verdict-only cases, universe counts 13/65/128 and the genuine mutual telescope.
Seven native-transform/schema tests and the new evidence-runtime tests passed.
The initial failed-target log and successful affected-suite/post-suite logs are
archived under `/home/rocq4lean/cslib-context-evidence-20261123` with hashes.

Also published the separate historical timeout inventory at
`tools/benchmarks/cslib-timeouts-20261123`: all 64 recorded specializations,
22 source declarations, raw observed/assumed ledgers, versioned provenance,
classification and an original-proof exporter generator. It explicitly marks
conditional/incomplete collection and representative-profile limitations.
The frozen collector and its memory watchdog were not modified or restarted.

## Reuse exact context prefixes and structural views (2026-11-23)

Successful whole-context validation reuse left parity repeatedly checking
slightly extended prefixes. Native extraction now also shares successful
`direct_context` sort-list observations for an empty outer context. Every actual
execution input is part of the key: declarations, universe comparison,
signature backend, split backend, sort and instance validators, guard and every
raw context field. Failures/exceptions are not retained. Immutable completed
signature closures and driver records are shared only by exact construction
inputs; no functions are compared extensionally. A separate bounded weak cache
reuses pure `direct_cast_view` results. This does not cache term-inference or
conversion answers, change a Rocq typing rule, reduce SProp proofs or add a
mathematical assumption. These realizations remain in the trusted native
extraction boundary.

Native transformation is limited to the enumerated root functions and rejects
unsupported argument schemas. Tests cover all inputs, nonempty outer contexts,
failures/exceptions, weak collection, capacity eviction, hash-bucket dispersion,
changed namespaces and local-name/eta hygiene. The full existing kernel,
arithmetic, Unicode and forged-implementation controls are retained.

Original-body measurements on unchanged grouped exports and their canonical
original dependency views (not dependency-proof replay) were:

| Declaration | Before | After |
| --- | ---: | ---: |
| private `Nat.even_add._proof_1_1@0` | >60s | 23.733s |
| private `Nat.odd_add._proof_1_1@0` | 48.550s | 11.847s |
| `Std.DTreeMap.Internal.Impl.balance!_eq_balanceₘ@0` | 65.323s | 25.343s |
| private `balanceL._proof_12@0` | 132.129s | 133.993s |
| private `balanceL._proof_15@0` | 259.860s | 263.031s |

The two balanceL controls show no meaningful gain. A sampled
`balanced_doubleL._proof_1_1@0` still exceeded600s and a `link2._proof_40@0`
exceeded180s; the remaining tree family is not claimed fixed. Bounded per-root
syntactic-equality sharing did not fix those cases and was not deployed.
A too-small initial view hash caused collisions; final code uses a bounded hash
that includes enough node metadata, with a bucket-dispersion regression test.

An ordinary original parity dependency replay independently accepted the even
helper in26.261s at checked prefix3763, but its600s total diagnostic budget
expired later at the previously expensive `OfSemiring.mul_helper@0`, before the
odd helper. It therefore does not establish ACCEPT for that complete export.
No proof was skipped or replaced. Native body/closure diagnostics used4GiB
address-space and3GiB RSS limits, an8GiB host reserve, disabled core dumps and
bounded CPU/wall time. Evidence is under
`/home/rocq4lean/cslib-parity-tree-20261123`. The existing frozen full-CSLib
collector and memory watchdog were not modified or restarted.

Final all-plus-test target exited0 with main-suite failures0. Exact-input
context/pure-view tests, weak collection/capacity/hash-dispersion tests and nine
native transformation/schema/hygiene tests passed. Existing checked-context,
invalid-local-type, scalar/worker/Unicode/forgery controls passed, followed by
429 exact streaming comparisons,71 incremental Lean and119 incremental Rocq
accepted-raw-replay cases,182 verdict-only cases preserving diagnostics,
progress and requested output/replay, universe counts13/65/128 and the genuine
13-family/14-recursor mutual telescope. Initial unit-test-only API mistakes
(`List.init` qualification and inspecting a hidden functor hash) were repaired
before this successful complete run. No source typing/completeness assumption
was added. Validation and original-body receipts are archived beside the report.

## Share original WHNF work in tree arithmetic (2026-11-24)

After exact context-prefix and cast-view sharing, the remaining rotation and
link2 profiles spent almost no time validating contexts. Actual reference
reduction still dominated: roughly40–49million local steps in90seconds.
Capturing the stopped inner requests found small original
`Lean.Omega.tidyConstraint` computations, including normalization of
`[0,0,-3,-3,4]` and `[-8,1,1,0]`. Their standalone original computations finish,
but repeated head evaluation across the generated proof is costly. Caching
pure telescope/carrier discovery did not fix either body.

A new source sharing hook requires its supplied partial value to equal the
original computational fixed point for the exact request body. Its equality
lemma depends only on the three existing primitive carrier types. Native
extraction reuses successful original WHNF observations within one root force
of that fixed body. Context fields and raw-term identity determine keys; the
body fixes all global/universe/proposal inputs. Inference, sort, neutral and
conversion responses are not cached, nor are WHNF failures or exceptions.
The local table is allocated only when nested head requests occur, has a 32,768
entry cap, and is discarded on return/exception. Eviction continues original
execution rather than bounding search. No Rocq typing/conversion/reduction rule,
mathematical axiom, termination assumption, fuel or proof reduction was added.
This is a trusted native reference-result realization, like the existing exact
syntax/context sharing; the native implementation is covered by differential
and negative tests, not claimed extracted machine-code verification.

A same-executable repeated comparison using the same interpreter and original
inputs accepted link2 in14.060777s and the rotation in67.969027s with reuse;
with reuse disabled both exceeded120s. Final normal-library original-body
checks accepted `link2._proof_40@0` in16.058338s and
`balanced_doubleL._proof_1_1@0` in76.956749s, versus the previous180/600second
bounds. The even-add control remained24.588669s. These body checks preserve
original terms and canonical dependency views but do not replay their proofs.
Native diagnostics use4GiB address-space/3GiB RSS bounds, an8GiB host reserve,
no cores and bounded CPU/wall time. Existing full collector/watchdog unchanged.
Evidence: `/home/rocq4lean/cslib-tree-followup-20261124`.

Complete ordinary checks of the unchanged original grouped exports returned
ACCEPT without skipped proofs or compatibility: operations138.131s/110.4MiB
peak RSS; balancing946.29s/169.7MiB. Their declaration telemetry also records
`link2._proof_40@0`17.414775s and the rotation85.546239s in original checked
prefixes, rather than merely imported views. A final hash refinement makes
semantically equal binder-name representations hash consistently; all names,
relevance, type and body fields remain equality checks. The balancing sampling
supervisor was interrupted by a tool-server restart, so an independent
identity-checked RSS/host/time guard was reattached; hard AS/CPU limits persisted.
Completion was recovered from native progress, exact ACCEPT stdout and the
`/usr/bin/time` exit/resource receipt. No memory stop occurred.

The same server restart interrupted the make parent after the main suite had
passed through complete worker-equation checks, with no FAIL reported. Native
reference/GC/capacity/collision/context/scope tests passed. The remaining full
measure-worker validator and every post-suite script were rerun successfully:
429 exact streaming comparisons,71 incremental Lean/119 incremental Rocq raw
replays,182 verdict-only cases,13/65/128 universe parameters and genuine13/14
mutual telescope. The initial interrupted make is not reported as exit0.
Existing32 string/UTF-8/interface-forgery/byte-block tests and new whole/incremental
Omega constraints, raw replay and false-result rejection passed. Normal original
polynomial, embedding and Complex.exp_zero controls also accepted. The existing
collector was untouched; these exported groups do not establish full CSLib
acceptance. Follow-up results are in the published timeout inventory directory
as `whnf-followup.json`; historical timeout ledgers remain unchanged. The manifest additionally tracks
the updated README and new follow-up receipt.
