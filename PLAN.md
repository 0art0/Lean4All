# Plan toward a certified conversion and type checker

The forward implementation plan is in
[`COMPLETENESS_PLAN.md`](COMPLETENESS_PLAN.md). It targets an independent
comparison-completeness proof while retaining unary normalization,
Property 1, and the explicit conversion-boundary obligation.

## Conversion-completeness bridges (2026-09-18)

[`PCUICNormalComparison.v`](pcuic/theories/Conversion/PCUICNormalComparison.v)
proves `normal_comparison_complete_of_types`: type-comparison completeness
implies term-comparison completeness. Extend the context with
`P : A -> Prop`, compare `P t` and `P u`, extract the normal forms of their
arguments, and cancel weakening with `rename_nf_eqb`. This proof needs only
`wf Σ` and `DeepTypeComparisonComplete Σ`; both normalization derivations
are supplied, so it assumes neither normalization existence nor endpoint
typing.

`neutral_inversion`, `canonical_neutral`, `constructor_inj` and `cofix_inj`
are now proved from unary normalization, conversion boundary, the existing
let-free restrictions and type-comparison completeness. `complete_closed`
and `coincidence` no longer take those four inversion statements as separate
hypotheses. The normal-form decision procedures use the same
`DeepTypeComparisonComplete` premise, instead of an independent
`NormalComparisonComplete` parameter.

**The requested completeness proof is not finished.** The converse theorem
`type_comparison_complete_of_normal` proves that, under unary normalization,
the two completeness statements imply each other. Thus this change removes
redundant premises and proves useful bridges; it does not discharge the
central completeness obligation or weaken it semantically.

The open type-normalization case is a conversion between neutral types.
Property 1 gives neutralness and the original declarative conversion; it
does not supply comparisons of the neutral heads and eliminator arguments.
Using the new `neutral_inversion` there would be circular, because it depends
on type-comparison completeness. The [reference's discussion of neutral
injectivity](https://drops.dagstuhl.de/storage/00lipics/lipics-vol337-fscd2025/html/LIPIcs.FSCD.2025.27/LIPIcs.FSCD.2025.27.html)
treats this as a separate metatheoretic property; a proof of it or a
conversion-preservation proof for normalization is still needed here.

**Validation:** the full Rocq build and safe-checker regressions pass. New
interface tests check both completeness bridges and the reduced
`complete_closed` signature. No axiom, admit, binary normalization field or
additional metatheory premise was introduced. Conversion boundary remains the
separate obligation described below.

## Case-index correction and unfolding typing (2026-09-18)

`cumul_predicate` now compares the complete argument lists
`pparams ++ pindices`, with one explicit type per argument. Consequently
`cumul_Case` no longer permits an unchecked change of stored index. The
three deep case-normalization rules also normalize this full spine, and
`nfCase` retains it. The renaming, substitution, universe substitution,
context transport, soundness and conditional completeness proofs are updated.
No new hypothesis was added to their public interfaces.

[`PCUICCaseIndexTests.v`](pcuic/theories/Conversion/PCUICCaseIndexTests.v)
checks an ordinary empty family indexed by a type. The positive regression
constructs case congruence between indices `Prop` and a beta redex reducing
to `Prop`; the negative regression uses Property 1 to reject `Prop` versus
`Prop -> Prop` at the declared index type. The former checked obstruction
was against the rule before this correction and is replaced by these tests.

[`PCUICFixTyping.v`](pcuic/theories/PCUICFixTyping.v) proves typing of unfolded
fixpoints and cofixpoints, including their application spines, by substituting
the recursive definitions into their typed bodies. `fix_rhs_typing` and its
public alias `deep_fix_rhs` now require only `wf Σ`, beyond the rule's own
premises. They do not assume normalization, Property 1 or conversion boundary.
[`PCUICCoFixTyping.v`](pcuic/theories/Conversion/PCUICCoFixTyping.v) also
proves cofix unfolding under a projection: record eta compares the two
scrutinees, and substitution congruence transports the field type. Its public
wrapper `deep_cofix_proj_rhs` uses `wf Σ`, unary normalization and the two
existing let-free restrictions; it no longer assumes conversion boundary.
`PCUICDeepTypeJoin.whred_sorted` likewise obtains the reduced type's sorting
from the unary normalization certificate instead of conversion boundary.

The full metatheory proof remains incomplete: `CumulTypingStatement` and type
comparison completeness are still explicit hypotheses as listed below. The
completeness bridges above now derive the separate term inversion and
`NormalComparisonComplete` statements from type-comparison completeness. Correcting the case rule removes
the counterexample; it does not establish these separate obligations. In
particular, the existing dependent transport and type-agreement proofs still
consume conversion boundary, so they cannot simply be reused to prove it.

**Validation:** the full Rocq build, including safe-checker tests and the new
case-index regressions, passes. No new axiom, admit or aborted proof was
introduced. Compiled signature and assumption audits verify that
`deep_fix_rhs`, `deep_cofix_proj_rhs` and `whred_sorted` no longer take the
conversion-boundary hypothesis; only the existing guard-checker and Rocq primitive
axioms appear.

## Current assumptions after removing binary normalization (2026-09-18)

`DeepNormalizationIn` now contains only `deep_type_normalization_in` and
`deep_normalization_in`. The `deep_conv_normalization_in` field and every
source use have been removed. Property 1 is the explicit
`DeepTypeCtorInjStatement Σ` hypothesis `hInj`; the previous
`deep_type_ctor_inj` proof has been removed. `type_ctor_inj_closed` only
translates that hypothesis to the equivalent legacy presentation.

This is a partial replacement of the former foundation: **Property 1 alone
has not recovered every consequence of the deleted binary assumption.**
No new axiom or admitted proof fills the gaps. The remaining obligations are
visible parameters of the results that need them:

| Result | Metatheory premises beyond flags and environment |
| --- | --- |
| `deep_normalize`, `deep_nf_unique`, `deep_type_nf_unique` | `wf Σ`, unary `DeepNormalizationIn Σ` |
| `cumulSpec0_typing` and its aliases | `wf Σ`, explicit `CumulTypingStatement Σ` |
| `type_ctor_inj_closed` | `DeepTypeCtorInjStatement Σ` |
| `head_sound_closed`, `sound_closed` | `wf Σ`, unary normalization, both let-free restrictions, conversion boundary, Property 1 |
| `complete_closed`, `coincidence` | All soundness premises, plus `DeepTypeComparisonComplete` |
| `deep_nf_sound`, `normalized_conversion_sound` | `wf Σ`, unary normalization, conversion boundary, both let-free restrictions |
| `normal_comparison_complete_of_types`, `normalized_conversion_complete` | `wf Σ`, explicit `DeepTypeComparisonComplete` |
| `deep_nf_complete` | `wf Σ`, unary normalization, explicit `DeepTypeComparisonComplete` |
| `deep_conv_dec`, `compare_typed_terms`, `compare_normalization_witnesses` | Normal-form soundness premises plus `DeepTypeComparisonComplete` |
| `check_inferred_type` and its witness-based variant | `wf Σ`, unary normalization, conversion boundary, Property 1, both let-free restrictions, `DeepTypeComparisonComplete` |

`NormalComparisonComplete` names the equality consequence of the old field:
supplied normal forms of convertible terms at the same type compare equal.
It is now derived from `DeepTypeComparisonComplete`, which remains an explicit
checker premise. The converse is also proved under unary normalization, so
this is **not** a proof that Property 1 suffices. Both statements supply
neither normalization witnesses nor conversion boundary, and completeness is
absent from normalization and soundness. The checked-telescope wrappers
discharge only the two declaration restrictions.

The first missing proof is conversion boundary. The case-index correction above
removes the known obstruction, and fixpoint reduct typing and cofix projection
typing are now proved independently. The former endpoint proof obtained the
right endpoint's normalization from the binary field and read its typing from
that derivation. Property 1 only relates already-typed weak-head normal types.
The earlier independent conversion-boundary proof still assumed several retyping
obligations. Branch substitution, irrelevant iota, cofix case elimination,
constructor projection and case transport remain, so restoring that proof
would not by itself close this gap.

Completeness also requires more proof work: the neutral case of Property 1
returns neutral conversion, not an inversion into heads and eliminator
arguments. The pre-binary mutual comparator proof explicitly left neutral
and inductive-term cases open. The four term inversion obligations are now
consequences of type-comparison completeness, but using them to prove that
same completeness statement would be circular. The next work is the
independent type-comparison proof and the remaining conversion-boundary proofs.

**Validation:** `PATH=/opt/opam/rocq-dev/bin:$PATH make -j4 all` passed
with Rocq 9.4+alpha, including the checker tests and the explicit Property 1
and soundness-interface checks. Compiled `Check`/`Print` output confirms the
two-field class and the hypotheses listed above. `Print Assumptions` on the
public results reports the existing guard checker assumptions and Rocq
primitive assumptions; no axiom or admitted proof was added. `git diff --check`
passes.

## Historical audit before the binary field was removed

The remainder records the earlier development with the stronger normalization
class. Its claims that conversion boundary, Property 1 and inversion were discharged
do not describe the current theorem signatures; the table above supersedes them.

Initial audit: 2026-09-17, branch `Rocq4Lean-spec-only`, commit `d62bf0ef`.
`git pull --ff-only` reported that the branch was already up to date.
Updated after removing unused legacy source files.
The assumptions below describe the current source and compiled theorem
signatures; older status reports in the development notes are historical.

The source tree now excludes sixteen unused legacy conversion modules and
the old root loop-checking file. The nine retained ones moved from
`Conversion/Legacy` into `Conversion` under names describing their current
role; see [the cleanup notes](DEVELOPMENT-NOTES.md#unused-legacy-sources-removed).

## What is already proved

The main result is
[`coincidence`](pcuic/theories/Conversion/PCUICAlgoConvInversion.v):
declarative `cumulSpec0` and `conv_check` imply each other. Soundness
and completeness of this relation are proved under deep normalization and the
validated declaration restrictions listed below. No cofix type-shape assumption
remains.

| Result | Where to reuse it |
| --- | --- |
| Uniqueness of deep normal forms, weak-head uniqueness and consistency of the irrelevant-case test | [`PCUICNormalDet.v`](pcuic/theories/Conversion/PCUICNormalDet.v), especially `normal_derivation_det` and `irrelevant_case_test_consistent` |
| Typing of the source of a deep normalization derivation | [`PCUICNormalSound.v`](pcuic/theories/Conversion/PCUICNormalSound.v), `deep_normal_typing` |
| Conversion from equal normal forms, soundness and completeness of deep type comparison | [`PCUICAlgoConvInversion.v`](pcuic/theories/Conversion/PCUICAlgoConvInversion.v), `normal_derivation_to_conv`, `deep_type_comparison_sound`, `deep_type_comparison_complete` |
| Movement of weak-head judgments along context conversion | Same file, `weak_head_move` and `irrelevant_test_move` |
| Type-constructor injectivity, derived rather than supplied to coincidence | Same file, `deep_type_ctor_inj` |
| Chain injectivity and type agreement used in the final assembly | [`PCUICChainProdInj.v`](pcuic/theories/Conversion/PCUICChainProdInj.v) and [`PCUICDeepTypeJoin.v`](pcuic/theories/Conversion/PCUICDeepTypeJoin.v) |
| Parameter substitutions read from a normalized inductive spine | [`PCUICNormalSpine.v`](pcuic/theories/Conversion/PCUICNormalSpine.v), `deep_ind_params_subslet` |
| Fix/cofix reduct typing and projection substitution congruence from normalization | [`PCUICNormalCumulTyping.v`](pcuic/theories/Conversion/PCUICNormalCumulTyping.v), `deep_fix_rhs`, `deep_cofix_case_rhs`, `deep_cofix_proj_rhs`, `deep_conv_subst_proj` |
| Sorting and both conversion boundaries of every declarative conversion | `deep_cumulSpec0_sorting` and `deep_cumulSpec0_typing` in the same file; public `cumulSpec0_typing` in [`PCUICCumulTyping.v`](pcuic/theories/PCUICCumulTyping.v) |
| Record parameter and projection telescopes | [`PCUICNormalRecord.v`](pcuic/theories/Conversion/PCUICNormalRecord.v), `deep_ctor_param_telescope` and `deep_record_proj_telescope`, under the existing let-free restrictions |
| conversion soundness | [`PCUICAlgoConvInversion.v`](pcuic/theories/Conversion/PCUICAlgoConvInversion.v), `sound_closed` |

Cofixpoint telescope shape follows from `wf_cofixpoint` via
`wf_cofixpoint_telescopes`. The spine transport and comparison proofs now
traverse lets, including trailing lets in the result type.

These are conditional results where their signatures say so. Reuse the
existing `Chain` development and the current assembly rather than starting
another injectivity or conversion-equivalence development.

The current specification compares universes by equality, including in
`cumul_Sort`. The `pb` parameter and the name `cumulSpec0` do not mean that
general universe or inductive cumulativity has been proved here.

## Exact remaining assumptions

`Check @coincidence` exposes, besides the environment and flags:

1. `wf Σ`;
2. `DeepNormalizationIn Σ`;
3. `ind_telescope_let_free Σ`;
4. `ctor_args_let_free Σ`.

`sound_closed` and `coincidence` have the same four premises.
Neither takes a cofix shape, typing-gap or record-telescope hypothesis.
`coincidence_checked_telescopes` replaces both declaration restrictions
with the proved boolean check.

The normalization class in
[`PCUICNormal.v`](pcuic/theories/Conversion/PCUICNormal.v) supplies both unary
normalization and **binary normalization**: declaratively convertible terms
have comparator-equal normal forms at their common type. This is stronger
than termination alone. Deriving constructor injectivity does not eliminate
that binary assumption. Keep this interface for the next steps; proving
normalization itself remains deferred, as requested.

`Print Assumptions coincidence` also lists `guard_checking`,
`guard_checking_correct`, and Rocq primitive operations and their axioms.
Section parameters above are visible in `Check`, not in that axiom list.
Neither `pcuic_canonicity` nor `pcuic_consistent` appears in the theorem's
assumptions; both remain admitted elsewhere in the repository.

### Conversion conversion boundary

The public theorem in
[`PCUICCumulTyping.v`](pcuic/theories/PCUICCumulTyping.v) now has this interface:

```text
wf Σ -> DeepNormalizationIn Σ ->
cumulSpec0 typing Σ Γ pb t u A -> typing Σ Γ t A × typing Σ Γ u A
```

`Conversion_implies_typing` and `Cumulativity_implies_typing` have the same
metatheory premises. The records `cumul_typing_gaps` and
`deep_cumul_typing_gaps`, their adapters, and the unused proof through the
stronger spine obligations have been removed. This does not prove those
stronger branch-spine, irrelevant-iota, projection-argument, or right-case
transport statements: conversion boundary follows directly from normalization.

[`PCUICCumulTypingCore.v`](pcuic/theories/PCUICCumulTypingCore.v) contains the
shared helpers and `CumulTypingStatement` interface. Lower-level generic
proofs use this interface to avoid importing the normalization proof cyclically.
The final assembly and certified checker supply its proved implementation;
it is not an additional assumption of their public results.

**Verified:** the full `make -j4 all` build and public-interface tests pass.
Compiled signature checks confirm the two premises above; `Print Assumptions`
for conversion boundary, soundness and coincidence adds no axioms to the
previous audit. The removed records are no longer available in the imported API.

## Implementation order

### 1. Make the build reproducible — completed

- Added `PCUICNormalDet.v` and `PCUICNormalCumulTyping.v` to the tracked
  [`pcuic/_RocqProject.in`](pcuic/_RocqProject.in) and regenerated the build files.
- Updated the opening status and normalization-class description in
  [`deep-normalization.md`](deep-normalization.md).
- Checked the compiled theorem interfaces and assumptions. The final
  coincidence signature at this milestone took `deep_cumul_typing_gaps`;
  step 3 subsequently removed that dependency.
- Configured and built a fresh source tree without generated proof files.
  All 146 PCUIC modules and the safe-checker sources compiled successfully.

**Verified:** the clean build includes the determinism file, and the
assumption inventory agrees with the compiled signatures.

### 2. Integrate the four available typing facts — completed

`PCUICNormalCumulTyping.deep_conv_right_typing` has the following type:

```text
wf Σ -> DeepNormalizationIn Σ ->
typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A -> typing Σ Γ u A
```

The proof obtains the sort of `A` from `validity_sort_full`, applies
`deep_conv_normalization_in`, and reads the typing of `u` from
`deep_normal_typing`. It uses no `cumul_typing_gaps`, injectivity, or
`coincidence`.

Each unfolding statement already supplies the source typing and the
premises of its declarative conversion rule. The proofs apply the lemma to
`cumul_fix`, `cumul_cofix_case`, and `cumul_cofix_proj`. Projection substitution
congruence composes `conv_subst_proj_of_ind_params` with
`deep_ind_params_subslet`.

These results stay downstream of `PCUICNormal`. The earlier adapter to the
gap record has now been removed; its individual proved facts remain available.

The four individual proofs have only `wf Σ` and `DeepNormalizationIn Σ`
as metatheory premises. Step 3 subsequently removed the gap-record dependency
altogether.

### 3. Close the remaining typing and record-telescope dependencies — completed

Completed: `deep_cumulSpec0_sorting` proves sorting of the comparison type
by induction on declarative conversion. Binary normalization then gives both
conversion boundaries, without either gap record. Generic consumers now use
`CumulTypingStatement`; the public `cumulSpec0_typing` theorem supplies it
from well-formedness and deep normalization. The obsolete gap-based route
has been removed.

Completed: `deep_ctor_param_telescope` constructs the parameter walk from
`deep_ind_params_subslet` and the declared constructor shape, under the existing
let-free parameter restriction. The final assembly supplies it from `hIndLF`.

Completed: `deep_record_proj_telescope` reconstructs the field walk from
`on_projections`, with the exact stored projection domains after universe and
term substitution. It preserves the order of dependent projections and proves
that the telescope ends at the record type. The final assembly supplies both
record facts internally.

The stronger branch, irrelevant-iota and right-case transport statements in
the removed gap record are optional future work; active soundness and completeness
use their conversion-boundary consequence, which is proved. They must not be
listed as remaining dependencies of the final theorem.

**Verified:** the active soundness/completeness assembly takes neither gap
record nor either record-telescope statement. Fragment restrictions remain
explicit.

### 4. Resolve the supported fragment — completed

[`PCUICConversionFragment.v`](safechecker/theories/PCUICConversionFragment.v)
implements `check_conversion_telescopes`. Its soundness and completeness proofs
identify acceptance exactly with `ind_telescope_let_free` and
`ctor_args_let_free`; a failed check refutes their conjunction. These proofs
need no environment well-formedness assumption. `sound_checked_telescopes`
uses the boolean certificate in place of both external telescope premises.

`wf_cofixpoint` allows products and lets ending in an applied coinductive.
`wf_cofixpoint_telescopes` derives this shape directly from its boolean checks.
The cofix spine proofs now preserve this shape under substitution, unfold
leading lets, transport comparisons across convertible telescopes, and normalize
the residual type before comparing it with the expected type. The former
`CoFixTypesPiStatement` restriction is removed.

The shared `conv_spine.cs_let` rule now carries typing of the let and its
unfolding. `typed_zeta` proves the associated conversion; this deterministic
step needs no recursive comparison of the telescope with itself. The generic
spine mapping, renaming and soundness proofs use the revised rule.

`ind_telescope_let_free` still excludes definitions in parameter/index telescopes;
`ctor_args_let_free` excludes them in constructor arguments. The boolean
declaration check validates these two restrictions. Broader support for those
declarations remains a separate extension; cofixpoint types need no such check.

**Verified:** both directions of conversion use the same validated
fragment, without an additional cofix term restriction.

### 5. Implement a terminating conversion procedure — certified finite stage completed

[`PCUICConversionDecision.v`](safechecker/theories/PCUICConversionDecision.v)
implements `compare_normalization_witnesses`. Its boolean result carries a
squashed declarative conversion proof on acceptance and a refutation on rejection.
`check_normalized_conversion` first validates the declaration telescopes;
`None` means unsupported declarations, whereas `Some false` means non-conversion.
`compare_typed_terms` obtains witnesses from the supplied normalization instance.
Both directions of this comparison are proved without `CoFixTypesPiStatement`.

This is a certified reference comparison stage. It does not implement the
normalizer or the requested weak-head-first machine.

[`conv_check`](pcuic/theories/Conversion/PCUICAlgoConv.v) is an
inductive relation, not an executable decision procedure. The normal-form
comparator and local irrelevant-case decision already compute, but they
consume normalization witnesses or a normalization instance.

- Define an executable reducer and comparison procedure for well-typed inputs.
  Retain ordinary weak-head comparison, invoking deep normalization for the
  irrelevant-case return/branch test. Preserve function eta, record eta, and
  proof erasure.
- Justify recursive calls, including calls under binders and the nested
  irrelevant-case test. Existence of a positive relational derivation does
  not by itself specify a terminating search procedure.
- Prove both success correctness and rejection correctness, then identify
  the procedure with `conv_check` and use `coincidence`.
- Make computational dependencies explicit. `DeepNormalizationIn` contains
  witnesses in `Type`; an abstract instance is not a runnable normalizer.
  Separate any proof-only termination argument from the code needed at runtime.

**Done when:** conversion returns a justified positive or negative answer
on every input covered by its typing and environment preconditions.

### 6. Replace the checker placeholder — expected-type checking completed

[`PCUICCheckInferredType.v`](safechecker/theories/PCUICCheckInferredType.v)
implements `check_inferred_type_from_normals`: given a term's inferred typing
and normalization witnesses for its inferred and expected types, it returns a
certified typing verdict. Rejection refutes *any* typing of that term at the
expected type, using the proved uniqueness of types. The two types may have
independent sorting levels. `check_inferred_type` calls the supplied type
normalizer to obtain those witnesses. Type inference remains an input to these
functions, not an implemented operation.

[`PCUICSafeChecker.v`](safechecker/theories/PCUICSafeChecker.v) still declares
`Parameter check_type`, with the older `NormalizationIn` interface. Implement
inference/checking around the conversion procedure, maintaining the typing
preconditions needed by normalization at every recursive call. Align the
normalization interface explicitly; no bridge from the old accessibility
assumption to `DeepNormalizationIn` has been established by this audit.

Provide an executable treatment of declaration checks and universes. Require a
caller-supplied certified decision procedure for fix/cofix guards, using the
existing `PCUICWfEnv.abstract_env_impl` interface: `abstract_env_guard` computes
the boolean answer, and `abstract_env_guard_correct` proves its equivalence to
the specification's `guard` predicate for the represented environment. The
certificate must justify both acceptance and rejection. Defining concrete guard
semantics or implementing the supplied procedure is outside this plan; the
environment implementation must expose it through this interface.

Prove successful checking sound and valid inputs accepted, with errors for
inputs outside the supported fragment.

**Done when:** a concrete checker replaces `Parameter check_type`, runs on
examples, and has correctness theorems exposing all remaining assumptions.

## Validation and deferred work

At each proof milestone, build the affected modules and their consumers and
recheck the final theorem signatures. Extend the existing normalization and
-conversion examples for positive and negative irrelevant-case tests,
dependent singleton branches, function/record eta, erased proof bodies,
relevant and irrelevant recursive arguments, and the declared telescope
restrictions. At the executable stage, test both acceptance and rejection.

Defer the full normalization/logical-relation proof, canonicity and consistency
to the later metatheory step. A formal account of how the intended Lean
fragment maps into this theory is also needed before claiming coverage of
Lean. These are distinct from finishing the present conditional checker.

The remaining implementation work is:

1. Implement normalization and comparison with an erased termination proof;
   do not treat the `Type`-valued normalization fields as proof-only inputs.
2. Implement inference and declaration checking around the certified comparison
   and expected-type checking components, then replace `Parameter check_type`.
3. Instantiate the environment with a supplied certified guard decision procedure
   and run complete programs.
4. Resolve extraction compatibility with the installed Rocq development version.

The proof and fragment milestones above are complete. Executable normalization,
the comparison machine and type inference remain to be implemented.

Implementation validation: `opam exec --switch=rocq-dev -- make -j4 all`
passed both incrementally and in a fresh source tree configured with
`./configure.sh local`. A compiled audit checked the reduced coincidence
interface explicitly. The subsequent conversion-boundary and constructor-parameter
telescope changes passed the full incremental build, including all 147 PCUIC
modules, and a fresh compiled signature/axiom audit. `Check` confirms that
conversion boundary requires only well-formedness and deep normalization, and
`coincidence` at that milestone had six hypotheses. The projection
telescope proof removed the sixth, and the cofix proof subsequently removed
the fifth.
`Print Assumptions` lists the existing guard and Rocq primitive axioms.

The record-telescope milestone passed the full incremental build and a compiled
signature audit. At that milestone the audit checked `sound_closed` with
exactly four premises and `coincidence` with exactly five; neither accepted
a record hypothesis. No new axiom or admission was added.

Checker-stage validation: the full incremental build passed, including the new
regression proofs for erased proof bodies, proposition separation, refutation
of an incorrect expected type, and unsupported declarations. A compiled audit
checks the public interfaces and their existing guard/primitive assumptions.

An OCaml extraction audit currently fails on sort-polymorphic inductives
instantiated in `Prop` (`prod`; the pre-existing `normal_form_eqb` also fails on
`ssrfun.wrapped`). This reproduces without the new checker functions. It is an
additional extraction/toolchain issue, not a Rocq proof-checking failure; no
standalone extracted checker is claimed.

The final checker-stage source snapshot also passed a fresh `./configure.sh local`
and `make -j4 all` build: 147 PCUIC modules and all seven safe-checker modules.
The compiled interface/assumption audit produced the same output in the clean
and incremental trees. Haskell extraction of the four comparison/checking entry
points succeeds, but its primitive type implementations remain external and
that generated code was not compiled or run.

Cofix completeness validation: the full incremental build and a fresh
`./configure.sh local` / `make -j4 all` build passed. Regression proofs cover
cofix declaration types containing lets, spine zeta steps and coincidence for
applied cofixpoints. A compiled interface audit checks soundness and coincidence
with exactly the four premises listed above; the axiom inventory is unchanged.
The clean and incremental theorem audits produce identical output.
