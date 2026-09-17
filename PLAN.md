# Plan toward a certified conversion and type checker

Initial audit: 2026-09-17, branch `Rocq4Lean-spec-only`, commit `d62bf0ef`.
`git pull --ff-only` reported that the branch was already up to date.
Updated after closing the proof dependencies and adding certified checking components.
The assumptions below describe the current source and compiled theorem
signatures; older status reports in the development notes are historical.

## What is already proved

The main result is
[`hybrid_coincidence`](pcuic/theories/Conversion/PCUICAlgoConvHybridInversion.v):
declarative `cumulSpec0` and `hybrid_conv_check` imply each other. Soundness
and completeness of this relation are assembled, subject to the hypotheses
listed below. The next proof task is to discharge those hypotheses.

| Result | Where to reuse it |
| --- | --- |
| Uniqueness of deep normal forms, weak-head uniqueness and consistency of the irrelevant-case test | [`PCUICNormalDet.v`](pcuic/theories/Conversion/PCUICNormalDet.v), especially `normal_derivation_det` and `irrelevant_case_test_consistent` |
| Typing of the source of a deep normalization derivation | [`PCUICNormalSound.v`](pcuic/theories/Conversion/PCUICNormalSound.v), `deep_normal_typing` |
| Conversion from equal normal forms, soundness and completeness of deep type comparison | [`PCUICAlgoConvHybridInversion.v`](pcuic/theories/Conversion/PCUICAlgoConvHybridInversion.v), `normal_derivation_to_conv`, `deep_type_comparison_sound`, `deep_type_comparison_complete` |
| Movement of weak-head judgments along context conversion | Same file, `weak_head_move` and `irrelevant_test_move` |
| Type-constructor injectivity, derived rather than supplied to coincidence | Same file, `deep_type_ctor_inj` |
| Chain injectivity and type agreement used in the final assembly | [`PCUICChainProdInj.v`](pcuic/theories/Conversion/PCUICChainProdInj.v) and [`PCUICDeepTypeJoin.v`](pcuic/theories/Conversion/PCUICDeepTypeJoin.v) |
| Parameter substitutions read from a normalized inductive spine | [`PCUICNormalSpine.v`](pcuic/theories/Conversion/PCUICNormalSpine.v), `deep_ind_params_subslet` |
| Fix/cofix reduct typing and projection substitution congruence from normalization | [`PCUICNormalCumulTyping.v`](pcuic/theories/Conversion/PCUICNormalCumulTyping.v), `deep_fix_rhs`, `deep_cofix_case_rhs`, `deep_cofix_proj_rhs`, `deep_conv_subst_proj` |
| Sorting and both endpoint typings of every declarative conversion | Same file, `deep_cumulSpec0_sorting` and `deep_cumulSpec0_typing` |
| Record parameter and projection telescopes | [`PCUICNormalRecord.v`](pcuic/theories/Conversion/PCUICNormalRecord.v), `deep_ctor_param_telescope` and `deep_record_proj_telescope`, under the existing let-free restrictions |
| Hybrid conversion soundness without the cofix shape hypothesis | [`PCUICAlgoConvHybridInversion.v`](pcuic/theories/Conversion/PCUICAlgoConvHybridInversion.v), `hybrid_sound_closed` |

These are conditional results where their signatures say so. Reuse the
existing `Chain` development and the current assembly rather than starting
another injectivity or conversion-equivalence development.

The current specification compares universes by equality, including in
`cumul_Sort`. The `pb` parameter and the name `cumulSpec0` do not mean that
general universe or inductive cumulativity has been proved here.

## Exact remaining assumptions

`Check @hybrid_coincidence` exposes, besides the environment and flags:

1. `wf Σ`;
2. `DeepNormalizationIn Σ`;
3. `ind_telescope_let_free Σ`;
4. `ctor_args_let_free Σ`;
5. `CoFixTypesPiStatement Σ`.

`hybrid_sound_closed` needs only the first four: the cofix shape hypothesis
is used by completeness. Neither theorem takes a typing-gap or record-telescope
hypothesis.

The normalization class in
[`PCUICNormal.v`](pcuic/theories/Conversion/PCUICNormal.v) supplies both unary
normalization and **binary normalization**: declaratively convertible terms
have comparator-equal normal forms at their common type. This is stronger
than termination alone. Deriving constructor injectivity does not eliminate
that binary assumption. Keep this interface for the next steps; proving
normalization itself remains deferred, as requested.

`Print Assumptions hybrid_coincidence` also lists `guard_checking`,
`guard_checking_correct`, and Rocq primitive operations and their axioms.
Section parameters above are visible in `Check`, not in that axiom list.
Neither `pcuic_canonicity` nor `pcuic_consistent` appears in the theorem's
assumptions; both remain admitted elsewhere in the repository.

### The eight fields of `cumul_typing_gaps`

The generic record remains in
[`PCUICCumulTyping.v`](pcuic/theories/PCUICCumulTyping.v).
`cumul_typing_gaps_of_deep` constructs it from the four-field
`deep_cumul_typing_gaps` record and normalization. The active conversion
assembly now bypasses both records: its consumers take the weaker
`CumulTypingStatement`, proved by `deep_cumulSpec0_typing`.

| Field | Status / remaining work |
| --- | --- |
| `gaps_conv_subst_proj` | Proved as `deep_conv_subst_proj`, composing `conv_subst_proj_of_ind_params` and `deep_ind_params_subslet`. |
| `gaps_fix_rhs` | Proved as `deep_fix_rhs`, using binary normalization and `cumul_fix`. |
| `gaps_cofix_case_rhs` | Proved as `deep_cofix_case_rhs`, using binary normalization and `cumul_cofix_case`. |
| `gaps_cofix_proj_rhs` | Proved as `deep_cofix_proj_rhs`, using binary normalization and `cumul_cofix_proj`. |
| `gaps_branch_spine` | Recover the constructor substitution into the instantiated branch context and conversion of the substituted branch type to the case result, at the required sort. |
| `gaps_iota_irrel_spine` | Type the generated projection substitution into the singleton branch context and recover the return-type sorting. |
| `gaps_proj_arg` | Relate a constructor's selected argument to the declared projection type instantiated at the actual record and parameters. |
| `gaps_Case_right` | Retype the right scrutinee at the right parameter/index spine and convert the right motive application to the left result type. |

The first four are integrated and require only `wf Σ` and
`DeepNormalizationIn Σ`. The stronger statements in the other four fields
remain unproved, but are no longer assumptions of the active assembly.
Their required consequence, conversion endpoint typing, is proved directly.
Validity and one-hole substitution congruence are also already theorems.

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
`hybrid_coincidence`.

Each unfolding statement already supplies the source typing and the
premises of its declarative conversion rule. The proofs apply the lemma to
`cumul_fix`, `cumul_cofix_case`, and `cumul_cofix_proj`. Projection substitution
congruence composes `conv_subst_proj_of_ind_params` with
`deep_ind_params_subslet`.

These results stay downstream of `PCUICNormal`.
`cumul_typing_gaps_of_deep` fills four fields from normalization and asks only
for the remaining fields; the generic record is preserved for its other clients.

The four individual proofs have only `wf Σ` and `DeepNormalizationIn Σ`
as metatheory premises. Step 3 subsequently removed the gap-record dependency
altogether.

### 3. Close the remaining typing and record-telescope dependencies — completed

Completed: `deep_cumulSpec0_sorting` proves sorting of the comparison type
by induction on declarative conversion. Binary normalization then gives both
endpoint typings, without either gap record. Generic consumers now use
`CumulTypingStatement`; `cumulSpec0_typing_of_gaps` preserves the earlier
spine-based proof for legacy callers.

Completed: `deep_ctor_param_telescope` constructs the parameter walk from
`deep_ind_params_subslet` and the declared constructor shape, under the existing
let-free parameter restriction. The final assembly supplies it from `hIndLF`.

Completed: `deep_record_proj_telescope` reconstructs the field walk from
`on_projections`, with the exact stored projection domains after universe and
term substitution. It preserves the order of dependent projections and proves
that the telescope ends at the record type. The final assembly supplies both
record facts internally.

The stronger branch, irrelevant-iota and right-case transport statements in
the older gap record are optional future work; active soundness and completeness
use their endpoint-typing consequence, which is proved. They must not be
listed as remaining dependencies of the final theorem.

**Verified:** the active soundness/completeness assembly takes neither gap
record nor either record-telescope statement. Fragment restrictions remain
explicit.

### 4. Resolve the supported fragment — declaration checks completed

[`PCUICConversionFragment.v`](safechecker/theories/PCUICConversionFragment.v)
implements `check_conversion_telescopes`. Its soundness and completeness proofs
identify acceptance exactly with `ind_telescope_let_free` and
`ctor_args_let_free`; a failed check refutes their conjunction. These proofs
need no environment well-formedness assumption. `hybrid_sound_checked_telescopes`
uses the boolean certificate in place of both external telescope premises.

The cofixpoint restriction of hybrid completeness is still unresolved.
`wf_cofixpoint` checks the output inductive after `decompose_prod_assum`, which
also traverses lets. This does not imply `rigid_pi_telescope`, which rejects
lets. A concrete next proof step is to extend the cofix spine transport and
walk to those let-containing telescopes, using the existing `cs_let` rule.

`ind_telescope_let_free` excludes definitions in parameter/index telescopes;
`ctor_args_let_free` excludes them in constructor arguments.
`CoFixTypesPiStatement` requires each cofix type to be a syntactically rigid
product telescope ending in a sort or applied inductive.

For the first checker, state the accepted fragment explicitly and check its
declarations. A restriction is not a theorem of `wf Σ` merely because the
intended input language usually satisfies it. For broader support, generalize
the affected conversion spines and context proofs using the existing
`smash_context`/let-expansion infrastructure. Any exclusion of cofixpoints
must also constrain terms and have a corresponding preservation argument.

**Done when:** the checker accepts exactly the fragment covered by its
correctness theorem, with no unvalidated telescope/term restrictions.

### 5. Implement a terminating conversion procedure — certified finite stage completed

[`PCUICConversionDecision.v`](safechecker/theories/PCUICConversionDecision.v)
implements `compare_normalization_witnesses`. Its boolean result carries a
squashed declarative conversion proof on acceptance and a refutation on rejection.
`check_normalized_conversion` first validates the declaration telescopes;
`None` means unsupported declarations, whereas `Some false` means non-conversion.
`compare_typed_terms` obtains witnesses from the supplied normalization instance.
Both directions of this comparison are proved without `CoFixTypesPiStatement`.

This is a certified reference comparison stage. It does not implement the
normalizer or the requested weak-head-first hybrid machine.

[`hybrid_conv_check`](pcuic/theories/Conversion/PCUICAlgoConvHybrid.v) is an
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
  the procedure with `hybrid_conv_check` and use `hybrid_coincidence`.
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
hybrid-conversion examples for positive and negative irrelevant-case tests,
dependent singleton branches, function/record eta, erased proof bodies,
relevant and irrelevant recursive arguments, and the declared telescope
restrictions. At the executable stage, test both acceptance and rejection.

Defer the full normalization/logical-relation proof, canonicity and consistency
to the later metatheory step. A formal account of how the intended Lean
fragment maps into this theory is also needed before claiming coverage of
Lean. These are distinct from finishing the present conditional checker.

The remaining implementation work is:

1. Resolve the cofixpoint shape restriction for completeness of the hybrid relation.
2. Implement normalization and hybrid comparison with an erased termination proof;
   do not treat the `Type`-valued normalization fields as proof-only inputs.
3. Implement inference and declaration checking around the certified comparison
   and expected-type checking components, then replace `Parameter check_type`.
4. Instantiate the environment with a supplied certified guard decision procedure
   and run complete programs.
5. Resolve extraction compatibility with the installed Rocq development version.

The proof-dependency work in steps 1–3 is complete. The full executable-checker
roadmap in steps 4–6 is not yet complete.

Implementation validation: `opam exec --switch=rocq-dev -- make -j4 all`
passed both incrementally and in a fresh source tree configured with
`./configure.sh local`. A compiled audit checked the reduced coincidence
interface explicitly. The subsequent endpoint-typing and constructor-parameter
telescope changes passed the full incremental build, including all 147 PCUIC
modules, and a fresh compiled signature/axiom audit. `Check` confirms that
endpoint typing requires only well-formedness and deep normalization, and
`hybrid_coincidence` at that milestone had six hypotheses. The projection
telescope proof removes the sixth; the current list above has five.
`Print Assumptions` lists the existing guard and Rocq primitive axioms.

The record-telescope milestone passed the full incremental build and a compiled
signature audit. The audit checks `hybrid_sound_closed` with exactly four
premises and `hybrid_coincidence` with exactly five; neither accepts a record
hypothesis. No new axiom or admission was added.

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
