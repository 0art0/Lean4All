# Spec changes awaiting review

PCUIC now uses the mode-free conversion relation `convSpec0`. Historical
discussions of conversion modes below describe the earlier interface.

## Persistent algebraic universe states (`efficient-algebraic-universe`)

The second pass shares one prepared checking model across each constant or
mutual block's conversion, instance, arity, constructor, and sort-bound checks.
Declaration admissibility retains its independently extended global model.
Complete-check benchmarks and their limitations are recorded in the safechecker
README and `tools/benchmarks/universe-environments.json`. The branch integrates
`fully-annotated-syntax` through `2e4dbc319`; both checker builds and the universe
and environment extraction suites pass without new theorem assumptions.

Added a certified persistent model interface in `common/theories/UniverseState.v`
and wired it into the curried universe decisions, Template comparison callbacks,
instance checking, constructor bounds and declaration-universe validation.
The environment walk shares its prepared global universe checker; each declaration
extends that state independently. Equality issues one `Eq` query instead of
preparing separate models for both inequalities. Runtime proof fields erase.

New state/decision theorem audits are closed under the global context. The
standalone extracted regression and differential suite is
`python3 tools/test-universe-state.py`; `--benchmark` compares model reuse with
the previous implementation, including preparation costs. No result cache or
restricted graph solver has been introduced. The full safechecker build and all
13 extracted environment regressions (`python3 tools/test-direct-environment.py`)
also pass.

## Current implementation: direct checker only (2026-10-22)

The older annotated recovery checker, bounded normalization/positivity
evaluators, and budget-search wrappers have been retired at the user’s request.
The direct Template and staged checkers and the one-context UntypedSafeChecker
remain, with their existing soundness and completeness contracts. Shared
metadata, typing, and certificate lemmas are retained even where their filenames
originate in the older development. See [the SafeChecker README](safechecker/theories/README.md)
for the supported entry points. Historical entries below may refer to retired
modules. This retirement adds no standalone axiom or admission.

This is a review document for the specification (`convSpec0`, `typing`, the
declarations' well-formedness), organised by theme rather than by date:

1. what still needs your ruling;
2. decisions taken without you;
3. the changes themselves, grouped by what they change;
4. where the development stands and what it still assumes.

Each entry gives the counterexample or the reason and stops. The detailed
narrative is in git:

- the dated work log this file replaced: `git show 6a9cc119f:TO_REVIEW.md`;
- the older 193-section log: `git show eb88a8f0:TO_REVIEW.md`. The comments
  in `pcuic/theories` that cite "section N of TO_REVIEW.md" use those numbers,
  and so do the bracketed numbers `(N)` below;
- a commit hash next to an entry is the commit that introduced it; read the
  entry in full with `git show <hash>:TO_REVIEW.md`.

Guiding principle for the spec: a `convSpec0` rule carries the premises of its
`type_*` rule, and a node carries every variable its rule speaks about, with
duplicated data COMPARED (never forced equal) at the types the typing rule
gives it. The shape reference for the typed conversion is logrel-mltt, branch
`impredicativity-cast-compute-refl`, `Definition/Typed.agda`.

---

## 1. What needs your ruling

### 1.0 Note 117 (RULED 2026-11-11: option B): strict covariance of an inductive type in a level it stores

Ruling (user, 2026-11-11): "For 117, you need to do similar to the tUpA work"

The ruling was relayed by the coordinating agent. Not implemented yet: option
B (the explicit coercion node) comes after phase 1 (note 116) is green, as its
own series, with its design written first as a new note (decided, to review).
The design note is note 148 (2026-11-12); no phase 2 code exists.

The irrelevant fragment itself is designed (note 116) but not implemented
yet beyond its declaration check; see the state paragraph at the top of
note 116.

Also for your eye first: note 116.1. The type equation of the irrelevant
fragment forces a new case in `deep_type_ctor_agree`, the relation concluded
by the open assumption `DeepTypeCtorInjStatement`. The statement keeps its
text; the old cases are refutable once two instances of `list` are
convertible up to a lift. Old and new text are in 116.1. And 116.2: the
irrelevance condition missed the bodies of let bound parameters, with a
counterexample.

**The example.** `Inductive Box@{u} : Type@{u+1} := box (A : Type@{u}).`
The level occurs in a constructor argument, so it is not irrelevant:
`Box@{0}` is `{ box A | A : Type@{0} }`, a strict subset of `Box@{1}`. Rocq
with `Polymorphic Cumulative` declares `u` covariant and accepts
`b : Box@{0}` where `Box@{1}` is expected, and converts `box@{0} A` with
`box@{1} A`.

**Why it is not phase 1.** In the irrelevant fragment the two instances have
the same elements, so the move is an EQUATION between codes,
`tUp s s' (I@{u} as) = I@{u'} as'`, and terms move by the existing
`type_Raise` and `type_Lower`. Here `tUp 1 2 Box@{0}` and `Box@{1}` are both
in `Type@{2}` and are different sets: the lift of the smaller is still the
smaller. No equation between codes is valid in the set model. What exists is
an inclusion, and an inclusion is a new way for a term to change its type.

**Effect on unicity of typing and on `Raise` and `Chain`.** Today a term has
one type up to `Chain` (conversion steps, `chain_raise`, `chain_lower`), and
`chain_lower` is sound because a lift has the same elements as its source.
An inclusion `Box@{0} <= Box@{1}` cannot be a `Chain` step as `Chain` is: it
is not symmetric, and `chain_sym` and `type_Lower` would turn it into
`Box@{1} <= Box@{0}`, which is false (`box@{1} Type@{0}` is not in
`Box@{0}`). So either `Chain` becomes a directed relation, and every use of
`chain_sym` in the unicity proof and in the checker's `Raise` comparison is
revisited, or the inclusion is carried by a term former and `Chain` stays as
it is.

**Options.**

A. One way silent raise: a typing rule `t : Box@{u} -> u <= u' ->
   t : Box@{u'}` with no mark on the term. Unicity up to `Chain` fails as
   stated (the term has two types that no symmetric chain relates); it would
   have to be restated up to a directed relation, and `type_Lower` restricted
   so that it does not cross such a step. This is implicit subtyping coming
   back for one type former, which the explicit lift design was built to
   remove.

B. An explicit coercion node, say `tUpI i u u' args t`, typed
   `t : I@{u} args -> covariant_le u u' -> tUpI .. t : I@{u'} args'`, with a
   computation rule on constructors,
   `tUpI .. (c@{u} ps fields) = c@{u'} ps' fields'` where each field is
   coerced at its own type (identity on a field of type `Type@{u}`, which is
   moved by `tUp u u'`; recursive on a field of the block's own type), and a
   stuck form on neutrals. Unicity up to `Chain` is kept, because the term
   changes when the type does. Cost: a term former with its typing rule,
   congruence, computation rule, normal form cases, set model case (the
   inclusion map, which is the identity on the encoding, so it is cheap
   there), Template elaboration inserting it, and the commutation of two
   coercions. It is the same amount of work as `tUpA` was (notes 96 to 109).

C. Leave it out. A covariant level is compared as invariant, as phase 1
   does. Rocq developments that rely on strict covariance of a universe
   polymorphic cumulative inductive are rejected at the first use; the
   standard library's template polymorphic types (`list`, `prod`, `option`,
   `sum`, `sigT`) are all in the irrelevant fragment and are not affected.

**Does it come almost for free?** No. Nothing of phase 1 is reused except
the instance comparison: phase 1 adds no term former and no typing rule,
option B adds both, and option A changes the statement of unicity.

**Recommendation.** C now, B later if a real development needs it. The
request's accepted examples (`list`, `prod`, `option`, nesting, a
constructor at the lower instance, a match on it) are all phase 1. I would
not take A: it reverses the design decision that a term changes when its
type does.

### 1.1 The large-elimination test for SProp subsingletons (`e75a09764`, 2026-10-20)

In `check_ind_sorts` (`common/theories/EnvironmentTyping.v`), an SProp
inductive with one constructor may eliminate into any sort when every relevant
field occurs literally as an index of the constructor's conclusion
(`constructor_indices_cover`, positions counting lets). With no constructor it
always may; with several it never may. This is Lean's subsingleton rule. It
subsumes the old rule (all fields are proofs) and gives `Eq`, `HEq` and `Acc`
large elimination. Decidability of conversion is kept by the existing ban on
unfolding fixpoints over proofs, not by this rule.

The singleton reduction (the irrelevant iota rules) gains
`constructor_fields_are_proofs cdecl = true`. It rebuilds every field as an
irrelevant projection, so an inductive with an index-determined data field
eliminates by ordinary iota only. Lean's K-like reduction is narrower still: it
needs a constructor with no fields.

**Question:** is the literal occurrence test `In (tRel k) cstr_indices` (what
Lean checks) the right one?

### 1.2 Matches and fixpoints on records are ruled out (`8571bf412`, `f7999a5c1`)

Record eta relates a stuck record `x` to the constructor applied to its
projections. So `match x with mk a => 0` is declaratively `0`, and a
fixpoint recursing on a record unfolds whatever `x` is. Weak head reduction
does not eta expand a stuck scrutinee, so no syntax-directed algorithm can be
complete with these terms in the language. There are two repairs:

- **rule them out (implemented).** `case_side_conditions` has
  `no_eta : eta_record idecl = false`, and `wf_fixpoint` has
  `check_no_projections` (which tests the same criterion) on the recursive
  block. Nothing becomes inexpressible: by eta, a match on a record equals its
  branch instantiated with the projections. For a unit record the branch takes
  no arguments.
- **reduce them**, as Lean's kernel (`toCtorWhenStructure`) and Rocq's
  (`eta_expand_ind_stack`) do. This means a weak head rule that projects out
  of a non-constructor scrutinee of record type, with its determinism,
  soundness and normalization consequences.

The first is much smaller. The second is closer to Lean, and is needed if a
translation from Lean should keep `casesOn` on structures as a match.

### 1.3 Structure-like inductives without projections are not records (`f7999a5c1`, 2026-09-29)

Record eta is keyed on `eta_record` (`PCUICCumulativitySpec.v`): one
constructor, no indices, and `#|ind_projs|` equal to the number of the
constructor's non-let arguments. This covers the zero-field case (eta for
unit, which used to be missing from the spec itself).

**Deliberate divergence from Lean:** Lean treats every one-constructor,
non-indexed inductive as structure-like, including one that declares no
projections but has fields. Here such an inductive is not a record, so it has
no eta, and matching on it stays allowed (it is the only way to eliminate it).
Closing the gap needs the eta-expanding weak head rule of 1.2.

### 1.4 `dn_neutral_proj` carries `consistent_instance_ext` (`fe8c0340c`, 2026-09-30)

When `conv_Proj` started comparing the projection's universe instance instead
of sharing it, `type_Proj` and the normalization rule `dn_neutral_proj` (in
`Conversion/PCUICDeepNormal.v`) gained the premise that the recorded instance
is declared. There were two options:

- the premise on the rule (chosen). This makes the normalization ASSUMPTION
  ask for more, although the fact follows from the typing it presupposes;
- letting `PCUICDeepNormal.v` derive it through the typing boundary. That
  would make `normal_derivation_typing`, today `wf`-free, depend on `wf Σ`,
  and would pull the typing boundary under the normalization layer.

The criterion behind the choice is the one `type_Ind`, `type_Construct` and
`type_Const` follow: a rule states that the instance its node records is
declared.

### 1.5 Property 1 is assumed in its SORTED form (`c3a271b26`, 2026-09-23)

`DeepTypeCtorInjStatement` (`DeepTypeCtorInjStatement`, `Conversion/PCUICNormalInjectivity.v`)
relates two weak head normal types, EACH typed at a sort, that are related by
`convSpec0` at a sort. Its product case returns the domain comparison with
its endpoints typed at the comparison's sort, the relevance agreement of the
two codomain sorts, and the codomains related by `Chain pb` under the
binder (conversion steps at `pb` interleaved with lift insertions and
removals; see 1.12 note 23: with explicit lifts the codomain sorts need not
agree, `tProd na sA sB A B ≡ tProd na sA S A (tUp sB S B) : tSort S`). Its
neutral case types both sides at the conversion's own sort.

The reason: the unsorted form returns conversions at existential sorts, with
nothing typing the components there. Bridging that gap is the conversion
boundary applied to a conversion that injectivity produced. Such a conversion
is not a sub-derivation of anything, so the size-bounded boundary available
inside `conv_typing` does not reach it.

**This is a strengthening.** It is equivalent to the unsorted form only under
the conversion boundary. Arguing for it: the semantics (a logical relation at a
product) gives typed components.

### 1.6 `ind_type_sort` may be removable (`85c004e63`, `f75562469`)

`one_inductive_body.ind_type_sort` records the sort of the arity. It was added
because `arities_context` built a `vass` from `ind_type` alone, and that
context is now gone. Its only remaining reader is `idecl_binder`
(`Syntax/PCUICCases.v`), where only the binder NAME matters to `wf_predicate`.
It is pinned by `ind_type_sort_eq`. It is kept for now. **Question:** remove it,
or keep it as recorded data?

### 1.7 `destArity_spec` holds only under `sorted_arity` (`edd37e7b3`)

`destArity` keeps each binder's domain sort but forgets the codomain sort a
node records, while `it_mkProd_or_LetIn` recomputes those sorts. So the old
`destArity_spec` is false: a `tProd` whose recorded codomain sort is not the
computed one refutes it. It is now stated under `sorted_arity T u`
(`Syntax/PCUICLiftSubst.v`); a well-typed arity satisfies the predicate.
**Alternative:** make `destArity` check the recorded sorts and fail on a
mismatch, which turns a syntactic function into one that tests sorts.

### 1.8 Two strengthenings of the guard contract (`ef2dfeb4e`, `4c7a14c16`)

The guard condition is abstract. Like `checker_flags`, the guard checker
(`PCUICGuard.GuardChecker`) is a parameter of the whole
development, passed as a class argument `{gc : GuardChecker}`, and its
contract (`PCUICGuardSpecification.GuardCheckerCorrect`) is a hypothesis
`{gcc : GuardCheckerCorrect}` of the theorems that use it. Nothing about the
guard is postulated. Besides the guard, a checker gives the obligations
`type_Fix` asks to be typed (`guard_obligations`); their laws are the class
`PCUICGuardObligations.GuardObligationsCorrect`, the third field of
`GuardCheckerCorrect` next to the `Fix` and `CoFix` records. Two instances: `accept_all_guard`
(`PCUICUncheckedGuard`, every block accepted, no obligations, every law
trivial) and the recursor-shaped guard `structural_guard_checker`
(`PCUICStructuralGuard`, in `safechecker/theories/template-typechecker/GuardChecker/` like every concrete
guard: PCUIC depends only on the interface), whose contract is
`PCUICStructuralGuardCorrect.structural_guard_checker_correct`. It runs its
check on the nameless annotation skeleton of the block and of the inductive
block it looks up (`FixShape.skeleton_accepted`), so it reads neither
annotations nor binder names and accepts alpha-equivalent blocks alike
(`guard_eq_term`, `PCUICFixShapeAlpha.skeleton_accepted_upto_names`). The annotation checks the guard used to make
are made by the obligations, which are the unsatisfiable `annotation_mismatch`
when they fail; `type_Fix` accepts the same blocks as before
(`PCUICFixShapeSkeletonCheck.fix_obligations_skeleton` and its corollary
`fix_guard_premises`). Stability of the fixpoint guard under universe
instantiation and renaming is upstream's, with `wf Σ` added to
`guard_inst_condition` and `guard_rename_condition` (the looked-up inductive
declarations must be closed), and the typed obligations of a guarded block
move with it (`PCUICFixObligationSubst`, for every guard). Two fields make the
contract stronger:

- `guard_extends` asks for `lookup_agree Σ Σ'` instead of `extends Σ Σ'`. The
  four conditions are: universes grow, retroknowledge grows, lookups agree,
  and containment is preserved. This is forced by `arities_env` (3b), which
  is not well formed and is not an `extends` of the prefix. Every concrete
  checker satisfies it, because a guard reads the environment only by lookup.
- `guard_term_reannotation` and `guard_environment_reannotation` (2026-10-21):
  acceptance survives equal computational skeletons of the recursive
  definitions and matching global lookups modulo declaration skeletons. A
  verified guard must prove both; the current one does.

Since the obligations read annotations, the Fix case of the retired
annotation-recovery completeness needed the obligations of a reconstructed
block to validate; that layer is gone with the annotated checker, and nothing
in the remaining development assumes it.

The axiom `guard_red1` (guard preserved by a one-step reduction) was dropped.
**Please confirm** that these are acceptable shapes for the guard contract.

### 1.9 The Template guard and its coincidence with PCUIC's (2026-10-22)

`TemplateGuardSpecification.v` declares a decidable guard on Template recursive
blocks (the class `TemplateGuardChecker`, a parameter `{tgc}` like
`checker_flags`), seen in a staged Template environment, and states as the
class `TemplateGuardCoincide` (a hypothesis `{tgco}`) that for every PCUIC
block `mfix` in `Γ` over `Σ`, and every staged translation `ds` of `Σ`'s
declarations:

    template_guard ... ds is_cofix (trans_local Γ) (map template_erased_definition mfix) = true
    <-> fix_guard Σ Γ mfix      (cofix_guard for cofixpoints)

The kernel's syntactic restrictions `wf_fixpoint`/`wf_cofixpoint` (every body
a lambda, each recursive argument or conclusion an inductive of one completed
block of the right finiteness, no eta record) are not part of the coincidence:
`TemplateRecursiveWellformed.v` decides them on the Template block
(`direct_wf_fixpoint`, `direct_wf_cofixpoint`, reading the staged
environment) and proves them sound (`direct_wf_fixpoint_sound`, under
`DeepTypeCtorInjStatement`: `trans` flattens an inductive node's spine, and only typing
excludes a node applied further) and complete (`direct_wf_fixpoint_complete`,
syntactic except that the kernel's verdict concerns a declared block, which
has a body, so its staged entry is completed) for every block whose
definition types are typed; `direct_wf_fixpoint_agrees` is the equivalence.
`template_recursive_guard` conjoins the Template guard with these checks;
`template_guard_sound` and `template_guard_complete` are its specification,
and `check_template_kernel_environment` runs it. Its certificate
`direct_kernel_environment_certificate` has the two guard checkers as
parameters and carries the flags, `GuardCheckerCorrect`,
`TemplateGuardCoincide` and `TemplateGuardObligations` (which depend on the
flags) as fields. Soundness yields `∑ cf Σ, @wf cf gc Σ * ...`; completeness
takes all four classes as arguments. One choice to check:

- The coincidence is stated for every block, typed or not. The previous
  interface (`direct_recursive_guard_spec`) only asked it of well-typed
  blocks, which is weaker and would suffice.

With obligations in `type_Fix`, a separate class `TemplateGuardObligations`
(a hypothesis `{tgob}` of `template_guard_sound`, `template_guard_resources`,
the certificate and the completeness theorem) states
`template_guard_obligations`: an accepted block of fixpoints with typed
definitions has typed obligations.  Every Template guard satisfies it at a
PCUIC guard without obligations (`template_guard_obligations_none`).

Extraction passes `direct_unguarded_template_guard`
(`TemplateDirectUnguardedGuard.v`) at `accept_all_guard`: the Template guard
accepts every block, as `accept_all_guard` does, so it satisfies
`TemplateGuardCoincide` (`direct_unguarded_guard_coincide`) and
`TemplateGuardObligations` (`direct_unguarded_guard_obligations`), and
`template_recursive_guard` then runs exactly the oracle `direct_unguarded_guard`
(`direct_unguarded_recursive_guard`), whose own specification is
`direct_unguarded_guard_spec`.

### 1.10 Lean's quotient types as declarations and a reduction (2026-10-23)

Lean's `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` are constants without a
body. `constant_body` (`Environment.v`) has a field `cst_quot : option
quot_kind` with `quot_kind := QuotType | QuotMk | QuotLift | QuotInd`;
ordinary constants carry `None`. The well-formedness of a constant
declaration (`on_constant_decl`) keeps the typing of its type and body and
adds `on_quot_decl`: a constant with `cst_quot = Some k` has no body, a
polymorphic `cst_universes` with the right number of levels (one, two for
`Quot.lift`) and no constraints, and a type syntactically equal to the schema
`quot_type quot quot_mk eq k`. The schema is built from `tProd`, `tSort`,
`tRel`, `mkApps (tConst ...)` and the fully applied `tInd (mkInd eq 0)`,
with `Prop` read as `sSProp` and the levels as `Level.lvar 0` and
`Level.lvar 1`. Choices to check:

- The kernel names of `Quot`, `Quot.mk` and `Eq` that the schema mentions
  come from three new `Retroknowledge` fields `retro_quot`, `retro_quot_mk`
  and `retro_eq : option kername`, as for the primitive types. A missing
  name makes every quotient declaration ill-formed (`quot_schema` is `None`).
  The schema needs `tConst` in the `Term` signature, which was added. The
  shape of `Eq` is checked syntactically for `Quot.lift` (`quot_eq_shape`,
  the third conjunct of `quot_names_kinds` at `QuotLift`, 2026-10-23): the
  name `retro_eq` is an inductive block with one level and no constraints,
  two parameters, one body in `sSProp` with one constructor, whose
  parameters and indices are the three assumptions `α : Sort u`, `a : α`,
  `b : α` (as `[tRel 1; tRel 0; tSort (sType u)]`, latest first). This is
  Lean's `check_eq_type` and what the direct checker needs to type the
  `tInd eq` node of the schema (`PCUICQuotSchemaTyping.eq_ind_typed`); the
  schema is checked against the declared type, not typed again. Since
  2026-10-24 the predicate also pins the shape of the constructor, as
  `check_eq_type` does for `Eq.refl : Eq α a a`: `cstr_args = []` and
  `cstr_indices = [tRel 0]` (the index is the parameter `a`). Without this
  an `Eq'` whose constructor is `forall α a b, Eq' α a b` would pass the
  shape check, every `respect_ty` would be inhabited, and the reduction
  of `Quot.lift f h (Quot.mk r a)` to `f a` would be unsound for the
  intended semantics (nothing would tie `f` to the relation). The model's
  `eq_shape` (`setmodel/theories/ConsistencySpec.v`) pins the same
  constructor. The Template check (`direct_eq_shape`) reads the index on
  the declaration as stored, open over the block's arity below the
  parameters; its soundness and completeness use the well-formedness of the
  environment to know the block has two parameters, so the stored index is
  `tRel 0` as well.
- The retroknowledge names are tied to the declared constants (2026-10-23):
  `quot_names_kinds` asks that a constant of kind `QuotType` be the one
  `retro_quot` names and a constant of kind `QuotMk` the one `retro_quot_mk`
  names, so there is exactly one `Quot` and one `Quot.mk`, as in Lean. The
  conversion rules still key on the kinds. See 1.11 for why.
- The four constants are not required to be declared in order; the typing
  of the schema already forces `Quot` to be declared before `Quot.mk`, and
  `Quot.mk` and `Eq` before `Quot.lift` and `Quot.ind`.
- The reductions are the two rules `conv_quot_lift` and `conv_quot_ind` of
  `convSpec0`, in the style of `conv_fix` and `conv_proj`: the redex is a
  spine of six (five) nodes and further arguments on the constant of kind
  `QuotLift` (`QuotInd`), typed as a whole at `T`; the sixth (fifth) node's
  argument is a spine of three nodes on the constant of kind `QuotMk`; the
  reduct `mkApps f (fa :: args)` is typed at the same `T`, where `f` is the
  fourth node's argument and `fa` is any annotation whose argument is
  `Quot.mk`'s third argument. Typing the reduct is a premise, as at
  `conv_proj`, because reading `f`'s type off the schema instantiated by the
  spine would need injectivity; the rule compares nothing else and forces no
  annotation. Both sides are typed by the premises, so the boundary lemma is
  `conv_boundary_quot`.
- Rocq's quoter never produces a quotient constant and leaves the three
  retroknowledge names empty. The Lean importer (`export/theories/LeanTranslate.v`,
  2026-10-24) emits Lean's `quotInfo` declarations at sort mask 0 as
  quotient declarations: `ConstantDecl` without a body, `cst_quot = Some k`,
  Lean's universe parameters without constraints, the type
  `LeanQuotient.quot_prim_type k` (the Template rendering of the schema,
  checked against `trans (quot_type ...)` in `TemplateExportPipelineTests`),
  and the relevance of the schema's sort; the environment's retroknowledge
  sets `retro_quot`, `retro_quot_mk` and `retro_eq` to the kernel names of
  `Quot@0`, `Quot.mk@0` and `Eq@0` when they are declared, and `Eq@0` is
  translated with no universe constraint (`quot_eq_shape`). The exported
  types are still checked by conversion through the certificate constants.
  The specialisations with the quotiented type in `SProp` are definitions
  (the quotient of a proposition is itself; `Quot.lift@2` is `Quot.ind@0`
  at a constant motive), as the schema has no `SProp` instance.
  `Quot.sound` is now imported as an ordinary axiom (see 1.11, last item).
- The Template direct checker accepts a declaration with `cst_quot = Some
  k` (`direct_quot_declaration`, 2026-10-23) when the three retroknowledge
  names are set and the boolean `direct_quot_checks` holds: no body;
  `quot_universesb` (the polymorphic context has `quot_nlevels k` levels and
  no constraints); the declared relevance is that of the schema's sort
  `quot_sort k` (`Relevant` except for `Quot.ind`, whose type is in
  `SProp`); the sorts the schema mentions are in scope (`SProp`, the level
  `lvar 0`, and `lvar 1` for `Quot.lift`); the name ties
  (`direct_quot_names`: `retro_quot = Some kn` for `QuotType`,
  `retro_quot_mk = Some kn` and `retro_quot` a declared `QuotType` constant
  for `QuotMk`, both names declared with their kinds for the eliminators,
  plus the `Eq` shape above for `QuotLift`); and the declared type, with its
  casts stripped, equal (`eqb` on Template terms) to the translation of the
  PCUIC schema `quot_type`. The type is not inferred: the returned sort is
  `quot_sort k`, and soundness types the schema in PCUIC
  (`PCUICQuotSchemaTyping.quot_schema_typed`, from the name ties, the
  retroknowledge and the sorts in scope). Completeness uses the typing of
  the declared type only for its universes (`typing_wf_universes`) and its
  relevance (`sort_relevance_unique`). The completeness theorems of
  `TemplateDirectEnvCheck` and `TemplateDirectKernelCompleteness` have no
  `quot_free` hypothesis any more. While typing the schema, the sort
  annotations `s_L1`..`s_L5` of `Quot.lift` and `s_I0`..`s_I3` of `Quot.ind`
  were found off by one binder (each used the next outer binder's domain)
  and corrected to what `type_Prod` computes; the `Quot.ind` ones were all
  convertible to `sSProp`, the `Quot.lift` ones were not typable.

### 1.11 The quotient reductions in the normal forms (2026-10-23)

The weak head step relations (`normal_derivation` in `PCUICDeepNormal.v`,
`certified_derivation` in `PCUICNormalCertificate.v`) reduce `Quot.lift`
and `Quot.ind` applied to `Quot.mk`, and the neutral judgment knows that an
eliminator spine is stuck only on a stuck argument. Choices to check:

- The matched argument must be relevant. `conv_quot_lift` and
  `conv_quot_ind` now carry `typing n6.(aa_arg) Tq` and `is_relevant Tq`
  (`n5` for `Quot.ind`), as `conv_fix` does for its recursive argument.
  Without it a `Quot.mk` in `SProp` is convertible to any proof of the same
  type, so `Quot.lift f h p` would be convertible to `f a` for every
  irrelevant `p`, and no normal form could witness that. Lean reduces a
  quotient in `Prop` as well; this is a divergence, in the direction of
  the fixpoint rules.
- The lift reduction also asks the stored codomain of the node `a` of the
  `Quot.mk r a` spine not to be propositional: `conv_quot_lift`,
  `dn_quot_lift` (both the deep and the certified one) carry
  `Sort.is_propositional m3.(aa_scod) = false` (`mk3` in the normal forms), and the typed checker's quotient
  step tests that annotation before contracting. `Quot.ind` has no such
  premise. This is a second divergence from Lean, which ignores
  annotations. The set model (`setmodel/`) needs it: it reads the
  annotations of a term directly and cannot recover them without product
  injectivity (`DeepTypeCtorInjStatement`), so a `Quot.mk` node annotated with a
  propositional codomain would denote the empty set there and the argument
  `a` would be lost. On a well-annotated spine the codomain is the sort of
  `Quot α r`, a `Type` sort, so the premise only excludes spines whose
  annotations disagree with the schema. The Template step and the Lean
  importer's `step_whnf` work on unannotated terms, whose translated
  annotations are computed from the schema, so they need no test. The
  premise asks for a non-propositional sort rather than a relevant one
  because the impredicative `Prop` is relevant but denotes a proof in the
  set model; under `use_sprop` the two coincide on well-formed sorts.
- The step rules are `dn_quot_lift` and `dn_quot_ind` (the redex is exactly
  the six-node (five-node) spine, further arguments go through the
  application congruence `dn_step_app`) and `dn_quot_lift_arg`,
  `dn_quot_ind_arg` (a step of the matched argument, as `dn_fix_arg`). The
  reduct is `tApp na sA sB A B f a` with the node `tProd na sA sB A B`
  computed by `quot_function_domain` from the declared type of the
  eliminator instantiated by the first three nodes, so the step is
  deterministic; the certified rule carries the typing of both sides at the
  same `T`, as `conv_proj` and `conv_fix` do.
- A `Quot.mk` spine stays neutral (it is a bodyless constant application);
  it is not a value former. The neutral rules `dn_whne_quot_lift_stuck` and
  `dn_whne_quot_ind_stuck` ask the matched argument to be neutral and not a
  three-node spine on a constant of kind `QuotMk` (`quot_mk_spineb`);
  `dn_whne_quot_lift_irrel` and `dn_whne_quot_ind_irrel` cover an
  irrelevant matched argument. `dn_whne_app` excludes a head that is an
  eliminator applied to exactly five (four) nodes (`quot_eliminator_headb`),
  so a six-node (five-node) spine is neutral only through the quot rules;
  under-applied eliminators are neutral through `dn_whne_app` as before.
- `on_quot_decl` now also asks that `retro_quot` names a constant of kind
  `QuotType` and `retro_quot_mk` one of kind `QuotMk` when a `QuotMk`,
  `QuotLift` or `QuotInd` constant is declared (`quot_names_kinds`). The
  neutral bridge of `PCUICNormalComparisonInduction.v` transports a stuck
  eliminator across contexts by transporting its matched argument, whose
  type is the spine `Quot α r`; that it is neutral needs `Quot` to be a
  bodyless constant, which this requirement gives.
- Typing the reduct of a quot step from the typing of its redex needs more
  than Property 1: the matched argument is typed at `Quot α' r'` by
  `Quot.mk`'s schema and at `Quot α r` by the eliminator's, and `f a`
  needs `α' ≡ α`, which is the injectivity of a neutral spine. The
  statement is `QuotReductRetyping` in `PCUICNormalInjectivity.v`, proved
  (2026-10-23) as `quot_reduct_retyping` in
  `PCUICQuotReductRetyping.v` from `wf Σ`, `DeepTypeCtorInjStatement Σ` and
  `DeclarativeNeutralInjectivity Σ`: the eliminator spine is walked node by
  node (`spine_step_subst`, Property 1 relates each stored annotation to
  the schema binder), the two `Quot` spines are compared by
  `declarative_neutral_app_left` (`quot_spine_injective`), and for
  `Quot.ind` the schema's `Quot.mk` spine is converted to the matched one
  (`conv_Const` on the instance, `conv_app_step` on the nodes, `conv_App`
  on the motive). The consumers (`computational_derivation_certification`,
  `computational_normal_certification`, `ComputationalComparison`,
  `normal_derivation_elementary`) now take `hHeads :
  DeclarativeNeutralInjectivity Σ` and derive the retyping.
- The `Quot.ind` half needs `Quot.mk` to be unique: the reduct's type
  mentions the schema's `Quot.mk`, the one `retro_quot_mk` names, while the
  redex matched a spine on any constant of kind `QuotMk`; with two such
  constants the two types are distinct neutrals and the statement is false.
  Hence well-formedness now ties the kinds `QuotType` and `QuotMk` to the
  retroknowledge names (`quot_names_kinds Σ kn k`, `on_quot_decl` and
  `on_constant_decl` take the kername). This matches Lean, which has
  exactly one `Quot` and one `Quot.mk`; the eliminators are not made
  unique, nothing needs it.
- `observer_whne_mkApps` and the observer field lemmas of
  `PCUICNormalComparisonSteps.v` take `quot_kind_of Σ (head handler) = None`:
  a spine on a handler is neutral for every argument list only when the
  handler is not a quotient eliminator. The handlers used are `tRel 0`.
- The safechecker carries `hHeads : DeclarativeNeutralInjectivity Σ` next
  to `hInj` everywhere the computational certification or comparison
  soundness is used; the assumption bundles have no field for it, the
  value is the `comparison_neutral_injectivity` component of their
  comparison field (`direct_model_heads` for `direct_check_model`). No
  theorem, record field, certificate or section assumes
  `QuotReductRetyping`.
- The typed checker performs the quot reductions: `quot_computational_step`
  (contraction when the matched argument is a `Quot.mk` spine
  (`quot_mk_spine_view`), otherwise a step of the matched argument) in the
  computational head step, and `guarded_quot_argument_step` in the guarded
  head search. The guard positions (`retained_guard_position`) gained
  `rgp_quot`: a guard inside the relevant matched argument of an eliminator
  spine is a position of the spine, as `rgp_fix` does for the recursive
  argument of a fixpoint.
- The Template weak head step performs the quot reductions. In
  `TemplateConversionPartial.v`, `p_application_step` dispatches a constant
  head on the `cst_quot` of its looked-up declaration to `p_quot_step`,
  which mirrors the certificate rules: with `matched` the index of the
  matched node (5 for `QuotLift`, 4 for `QuotInd`), an under-applied
  eliminator stops; otherwise the relevance of the matched binder is read
  off the eliminator's declared type (`template_quot_relevance`, through
  `template_telescope_binder`, as `template_fix_relevance` does for
  fixpoints); an irrelevant node stops; a relevant node is weak-head
  reduced by the local whnf request, and if the result is a three-argument
  spine on a constant of kind `QuotMk` (`p_quot_mk_spine`) the step
  continues with `mkApps f (m3 :: rest)` (`f` the fourth argument, `rest`
  the arguments after the matched node), else it stops with the reduced
  node in place. Soundness of the read relevance is
  `template_quot_relevance_typed` (TemplateConversionPartialProofs,
  section `QuotSpines`): the eliminator's type is the schema
  (`quot_eliminator_schema`), whose matched binder is `nq`, relevant, so
  `spine_binder_relevance` compares it with the sort of the node's type.
- The completeness proofs follow that step. The four quot cases of
  `template_partial_head_step` and `staged_head_step` use
  `template_partial_constructor_quot` (the matched node is a `Quot.mk`
  spine, which the Template step reduces to itself and recognizes) and
  `template_partial_reducing_quot_argument` (the matched node reduces
  first; its task is smaller by `template_quot_argument_smaller`, the
  twin of `template_fix_argument_smaller` in TemplateConversionHeadRanks).
  The neutral endpoint theorems treat a stuck eliminator spine as the
  certificate does: `template_partial_endpoint_quot_stuck` (the node is
  neutral and no `Quot.mk` spine, `template_quot_mk_spine_none`) and
  `template_partial_endpoint_quot_irrelevant`. Since a five (four) node
  eliminator spine is no longer an endpoint for every continuation, the
  second component of `template_partial_neutral_endpoint` now excludes the
  continuations completing such a spine (`template_spine_completes`); the
  only consumers are the application case of the same theorem and
  `template_partial_certified_whnf_endpoint`, which uses the first
  component. The environment facts both routes need are packaged as
  `template_constants_translated` (TemplateConversionFoundations), proved
  by `template_constants_of_translation` for translated environments and
  `staged_constants_translated` (TemplateStagedReaders) for staged ones.
- The direct checker accepts quotient constants (ruling 1.10, 2026-10-23):
  `on_quot_decl` is decided syntactically by `direct_quot_checks`
  (`TemplateDirectDeclarationCheck`), and the typing half of
  `on_constant_decl` comes from `PCUICQuotSchemaTyping`, which types every
  schema instance from the environment facts the checks establish, so the
  completeness theorems of `TemplateDirectEnvCheck` and
  `TemplateDirectKernelCompleteness` no longer need `quot_free`.
- `Quot.sound` (2026-10-25). The set model now interprets quotients
  genuinely: `Quot α r` is the set of classes of `α` under the equivalence
  closure of `r` (the least equivalence containing it, defined
  impredicatively by the saturated subsets of `α`, no choice), `Quot.mk`
  is the class of its argument, `Quot.lift f h q` is the union of the
  values of `f` on the class `q` (equal to `f a` on the class of `a`, since
  `h` makes `f` constant on classes, read off `Eq` by `eq_elim`), and
  `Quot.ind` is a proof (`ModelSets` quotient section, `ModelSound.quot_val`,
  `ModelBlocks.quot_lift_facts`). In that model `Quot.sound` holds, so it
  is a safe axiom: `ConsistencySpec.quot_sound_type` recognises exactly
  `forall α r a b, r a b -> Quot.mk α r a = Quot.mk α r b` with both
  `Quot.mk` the constant of kind `QuotMk` at the same instance and `Eq` of
  `eq_shape`; `ModelAxioms.quot_sound_valid` proves it. The importer no
  longer declines `Quot.sound`: it is an ordinary bodyless constant, and
  the fixtures `quot_sound_axiom`, `quot_sound_def` and `QuotImport` are
  accepted. Choice to check: the importer also emits the specialisation
  `Quot.sound@1` at `α : SProp`, where `Quot@1` and `Quot.mk@1` are
  definitions (the quotient of a proposition is itself). Its type is not of
  the `quot_sound_type` shape, so a second shape `sprop_eq_type` was added:
  a telescope of propositional products ending in `@eq A x y` with `Eq` of
  `eq_shape` and its type parameter in a propositional sort (Lean's `Eq`
  specialised to `SProp`); it holds in the model since `x` and `y` are
  proofs of the proposition `A` (`ModelAxioms.sprop_eq_valid`). It is
  also provable in the kernel by definitional proof irrelevance, so it adds
  no strength. The match against the importer's exact output is checked on
  hand-written terms in `AxiomExamples` (`lean_quot_sound`,
  `lean_quot_sound_sprop`), not on the importer's output itself: no
  executable test runs `safe_axiom_type` on an imported environment.

### 1.12 Explicit universe lifts (design, 2026-11-02)

Design only, nothing is implemented. Rocq text of every rule:
`pcuic/PCUICLiftDesign.txt` (historical, noncompiling design sketch). Goal: accept
Rocq's universe cumulativity (`Definition d_simple : Type := nat`) without
making PCUIC typing implicitly cumulative. Reference: Assaf, "A calculus of
constructions with explicit subtyping" (TYPES 2014); Tarski universes after
Martin-Löf and Palmgren, where a lift between universes is a function on
codes with `El (lift A) = El A`; the same coherence is the one Sterling and
Kovács use for cumulative Tarski universes.

**Rules.**
- Term former `tUp s s' A` (named `tUp` because `lift`, `lift0`,
  `lift_typing` and `conv_quot_lift` are taken). It carries both sorts, as
  the fully annotated discipline asks. `type_Up`: `A : tSort s`,
  `wf_sort s'`, `leq_sort s s'` give `tUp s s' A : tSort s'`.
- Coherence `El (tUp s s' A) = El A` as two typing rules that move a term
  between the two types without changing it: `type_Raise` (`t : A`,
  `A : tSort s`, `leq_sort s s'` give `t : tUp s s' A`) and `type_Lower`
  (`t : tUp s s' A`, `A : tSort s` give `t : A`). `type_Conv` is unchanged.
- convSpec0 gains `conv_Raise` / `conv_Lower` (mirrors, next to
  `conv_Conv`), the congruence `conv_Up`, and three computation rules at
  `tSort s'`: `tUp s s' A ≡ A` when `s = s'`; `tUp s' s'' (tUp s s' A) ≡
  tUp s s'' A`; `tUp (sort_of_product sA sB) s' (tProd na sA sB A B) ≡
  tProd na sA s' A (tUp sB s' B)` (codomain only, domain untouched, as in
  Assaf and in the Template checker's product cumulativity).
- Stuck: on neutrals (whne), on `tInd`, and on `tSort` (see below).
- Normal form `nfUp s s' n`, canonical (not nested, `s ≠ s'`, `n` neutral,
  inductive or sort); the weak-head steps reduce the code first, then drop,
  compose, or push into a product.

**Key formulation decision: coherence as typing rules, not an erasure.**
The ruling suggested `type_Conv` comparing `erase_lift A ≡ erase_lift B`.
I propose instead `type_Raise` / `type_Lower`, so that "types equal up to
lifts" is the closure of `type_Conv`, `type_Raise`, `type_Lower`. Reasons:
(1) erasing a lift is not type preserving in annotated syntax:
`tProd na sA s' A (tUp sB s' B)` erases to `tProd na sA s' A B`, whose
codomain annotation is wrong, and convSpec0's premises are typed, so the
erased comparison has no typed home; (2) uniqueness already speaks of
`Chain` (`PCUICConversionChain.v:13`), a heterogeneous sequence of
conversions at varying sorts: it gains two step kinds (`chain_raise`,
`chain_lower`), `typing_head_chain` gains two trailing-rule cases, and
`typing_unique` keeps its statement and proof; (3) `conversion_retype`
follows the chain using the mirror rules `conv_Raise` / `conv_Lower`
exactly as it uses `conv_Conv` today; (4) a separate inductive
"convertible up to lift insertion" would duplicate `Chain` and need its own
transitivity and substitution lemmas.

**Deviation from the ruling: no `tUp (tSort k) ≡ tSort k`.** In Russell
style that rule's right side would need `tSort k : tSort s'` above
`Sort.super k`, which is sort cumulativity. A lifted sort is a stuck
canonical code; it is identified with `tSort k` where it matters, as a type
(`t : tSort k` iff `t : tUp _ s' (tSort k)`).

**Restated metatheory.**
- Unicity: two types of a term are related by `Chain` (conversion up to lift
  insertion), as now.
- DeepTypeCtorInjStatement (`DeepTypeCtorInjStatement`): `deep_type_ctor_agree`
  gains `dtca_Up` (two stuck lifts with converted sorts and codes); the
  no-confusion lemmas gain "a stuck lift is not a sort/product/inductive".
  `A` and `tUp s s' A` are never related by convSpec0 (different sorts),
  so DeepTypeCtorInjStatement never sees them. Its product case was later restated (note
  23): codomain sorts agree only in relevance and the codomains are related
  by `Chain pb` under the binder.
- Normal forms: `normal_form_eqb` gets a strict `nfUp` case. The certificate
  sites that compare a STORED type with an INFERRED one (`dn_normal_neutral`,
  `dn_spine_cons`, `dn_normal_construct`, `dn_normal_cofix`) switch to a new
  `normal_type_el_eqb`, which erases lifts at top level and in product
  codomains and compares codomain sorts by relevance only. Term comparisons
  stay strict.
- DeepNormalizationIn: same statement; the normalization assumption now also
  covers `tUp` (new `dn_up_*`, `dn_whne_up`, `dn_whnf_up_*`, `dn_type_up`).
- `conv_boundary`: the computation rules need the lemma
  `sort_of_product_up` (`leq_sort (sort_of_product sA sB) s'` implies
  `leq_sort sB s'` and `sort_of_product sA s' = s'`, by cases, since
  `leq_sort` never mixes Prop, SProp and Type) to type the right sides.
- Weakening, substitution, renaming: the structural `tUp` case. Universe
  substitution: `leq_sort` is preserved by consistent instances, as for
  `conv_Sort`.

**Downstream.**
- `trans` (`PCUICToTemplate.v:32`): `P.tUp _ _ A => trans A`. Both sides of
  every new conversion rule have equal translations.
- Template checker: the final declared-vs-inferred check runs in `Cumul`
  mode (sorts by `leq_sort`, products: domain Conv, codomain Cumul). Soundness
  (elaboration into PCUIC) builds a coercion `coe`: `tUp k k' t` on codes,
  push into a lambda body or eta-expand on functions, identity where the
  types are `Chain`-related. A new `annotate_check_cumul` next to
  `annotate_check` (`TemplateBidirectional.v:257`), and `template_adaptation`
  gains `adapt_up` and `adapt_eta`: the readback is `trans` up to lift
  erasure and eta. Completeness erases the lifts.
- Lean importer: Lean has no cumulativity; nothing to do.
- Rocq quoter: nothing to insert; the checker's soundness builds the lifts.
- Set model: `tUp` is the identity on sets; `erase (tUp s s' A) = erase A`
  in `ModelAbsSyntax.v` makes `El` coherence immediate.

**Open decisions for you.**
- (a) Type equality up to lifts: the proposed `type_Raise`/`type_Lower` plus
  `Chain`, versus an `erase_lift` comparison or a dedicated inductive.
  Related: annotations stored on nodes can differ by lift placement
  (`tApp ... sB B` versus `... s' (tUp sB s' B)`); I propose congruences stay
  homogeneous and the elaborator always stores principal (lowered)
  annotations, rather than comparing annotations up to `Chain`.
- (b) Lifts on inductives: stuck for now. Template polymorphism or
  cumulative inductives with Irrelevant variance positions would add
  `tUp s s' (tInd i u args) ≡ tInd i u' args`; later.
- (c) Lifts on sorts: stuck (deviation above), or a sort-level former
  (`tSort` carrying a lifted level) if you prefer the ruling's rule.
- (d) `leq_sort` excludes Prop ≤ Type (Rocq's `Prop ≤ Set`). The Rocq quoter
  will meet it; including it would make `tUp` change relevance class and
  break `sort_of_product_up`.
- (e) `tUp` carries two sorts (proposed) versus a lift on levels only.

**Size (sites needing a new case).** Exhaustive matches on PCUIC terms
(grep `| tEvar`):
- pcuic, 20 sites: `PCUICAst.v` 356, 397, 435, 480, 508, 545, 626, 671;
  `PCUICWfUniverses.v:448`; `utils/PCUICAstUtils.v:23`;
  `utils/PCUICPretty.v` 42, 189; `utils/PCUICSize.v:41`;
  `PCUICSigmaCalculus.v` 129, 526; `Syntax/PCUICOnFreeVars.v:79`;
  `Syntax/PCUICAnnotationSkeleton.v:19`; `Syntax/PCUICNamelessDef.v` 44, 117;
  `Syntax/PCUICReflect.v:64`; plus `term_forall_list_ind`
  (`Syntax/PCUICInduction.v:27`).
- safechecker, 6: `PCUICNestedPositivityMarkerRestoration.v:25`,
  `PCUICNestedPositivityRenaming.v:49`,
  `PCUICNestedPositivityReductionMetadata.v:28`,
  `PCUICNestedPositivitySaturation.v:18`,
  `GuardChecker/PCUICFixShapeSkeletonCheck.v:388`,
  `GuardChecker/PCUICFixShape.v:361`.
- setmodel 2 (`ModelAbsSyntax.v` 311, 369); template 1
  (`PCUICToTemplate.v:31`); UntypedSafeChecker 3 branches in 2 files;
  export and template: none (Template AST).

Inductives over term shapes needing constructors: typing
(`PCUICTyping.v:80`, plus `typing_ind_env` 1395 and
`typing_ind_env_app_size` 797); convSpec0 (`PCUICCumulativitySpec.v:792`,
`convSpec0_ind_all` and siblings at 1412, 2074, 2636);
`eq_term_upto_univ_napp` (`PCUICEquality.v:356`); `normal_form`
(`Conversion/PCUICNormalForms.v:11`); `normal_derivation`
(`Conversion/PCUICDeepNormal.v:112`); `certified_derivation`
(`Conversion/PCUICNormalCertificate.v:101`); `deep_type_ctor_agree` and
`declarative_neutral_agree` (`Conversion/PCUICNormalInjectivity.v` 44, 164);
`head_type` (`PCUICAnnotatedTypingUnique.v:21`); `Chain`
(`PCUICConversionChain.v:13`); `conversion_view`
(`safechecker/.../PCUICSafeConversionView.v:278`); `annotation_derivation`
(`TemplateBidirectional.v:129`).

Proofs by induction that gain cases (files mentioning the last
constructor): typing, via `type_Conv`: pcuic 37 files, safechecker 28,
UntypedSafeChecker 8, setmodel 1; convSpec0, via `conv_η_record`: pcuic
12, safechecker 2, UntypedSafeChecker 1, setmodel 1; normal derivations, via
`dn_whnf_sort`: 29 files across pcuic, safechecker and UntypedSafeChecker.
Rough total: about 30 mechanical syntax cases, about 12 inductives, and new
cases in about 110 proof files, most of them one-line (the coherence rules
behave like `type_Conv`); the substantive work is the normalization
certificates, `normal_type_el_eqb`, and the Template coercion.

#### Implementation notes (branch `explicit-lift`, 2026-11-02)

Restatements and deviations from the design above, decided during the
implementation; please check.

1. `type_Cumul` was renamed `type_Conv` everywhere (commit `9f087be66`,
   mechanical, all packages and docs).
2. Constructor placement: `tUp` is placed after `tSort` in `term`, but the
   new typing rules come after `type_Conv`, the six convSpec0 rules after
   `conv_η_record`, `eq_Up` after `eq_Prim`, `nfUp` last in `normal_form`,
   the new normal-derivation rules last, and the `term_forall_list_ind`
   hypothesis last. This keeps every bullet-ordered proof in order.
3. `type_Lower` and `conv_Lower` also take `wf_sort Σ s'` and
   `leq_sort s s'` (redundant by validity). Without them `chain_sym` cannot
   reverse a lowering step into a raising one, and `typing_head_chain` has
   no inversion for `tUp` at hand.
4. FALSE with lifts: `chain_sort_indices`
   (`Conversion/PCUICNormalComplete.v`): a chain between two types makes
   their sorts compare. Counterexample: `A : tSort s` and the one-step chain
   `A ~> tUp s s' A` with `s < s'`. It is used in `PCUICNormalAppInjectivity`
   and `PCUICNormalComparisonSteps`. The proposed restatement is relevance
   agreement (`leq_sort` preserves the sort kind). `chain_sorts` (a chain
   between two sorts) is expected to survive. Not yet restated.
5. Normal derivations: a lift is never weak-head neutral (the design had
   `dn_whne_up`). Instead `dn_whnf_up_ne` makes `tUp s s' A` with `A`
   neutral a whnf, so `dn_type_neutral` never applies to a lift and
   `dn_type_up` is the only type rule for one. The step rules are
   deterministic: `dn_up_refl` (equal sorts), `dn_up_up` (outer sorts
   differ, any inner lift), `dn_up_prod` (stored sort equal to
   `sort_of_product sA sB` by `normal_sort_eqb`, not syntactically), and
   `dn_step_up` (sorts differ and the body is not itself a lift).
6. Term level: `dn_normal_up` reads a stuck lift as a term of a sort (as
   `dn_normal_ind`), and `dn_normal_at_up` normalizes a term whose type is a
   stuck lift at the lifted type (it carries `wf_sort s'` and `leq s s'` so
   that the boundary is derivable). `dn_normal_neutral` excludes a lifted
   stored type, so the two never overlap.
7. Stored vs inferred type comparisons (`dn_normal_neutral`,
   `dn_normal_cofix`, `dn_spine_cons`) use `normal_type_el_eqb`, and the
   accompanying sort equalities (`normal_sort_eqb s s'`, `s sT`, and the
   spine's `sT` vs `sort_of_product`) are weakened to equality of
   `relevance_of_sort`: a lifted inferred type has a larger sort. The
   constructor node keeps `normal_form_eqb` (its inferred type is a bare
   `tInd`).
8. `annotation_skeleton` erases `tUp` (as `trans` does).

9. (2026-11-02) `dn_normal_at_up` breaks the term-level shape lemmas of
   `Conversion/PCUICNormalSound.v` (`deep_normal_whnf_product_shape` ~1735,
   and by the same pattern `_ind_shape`, `_construct_positive_shape`,
   `_lambda_inv`, `_ind_as_type`): a product, inductive or constructor may
   now be normalized at a lifted type, e.g. `tProd ... : tUp s s' (tSort k)`,
   so "the type is `tSort S`" is false. Planned restatement (not yet done):
   an inductive `raises Γ A B` (B is A under zero or more `tUp`, each step
   carrying the `type_Raise` premises), with `convSpec0` and typing
   transported along it by `conv_Raise` / `type_Raise`; the shape lemmas
   are proved by `depind` (the `dn_normal_at_up` case by the IH) and
   conclude `raises Γ (tSort S) A` plus the inner derivation at `tSort S`;
   the reduction certificates (`deep_normal_product_reduction_certificate`,
   `deep_normal_ind_reduction_certificate`) return the reduct of `A` with a
   `raises` from `tSort S`, and the context comparisons build the middle
   conversion at `tSort S` and raise it to the reduct, since
   `deep_normal_context_conversion_of_reducts` is generic in that type.
   Optionally `dn_normal_at_up` should also require `tUp s s' A` to be a
   whnf (note 6 says "stuck lift" but the rule does not check it); then a
   lambda can never sit under it and `_lambda_inv` keeps its statement.
   Nested lifts merge definitionally (`dn_up_up`, `PCUICDeepNormal.v:740`),
   so with the whnf premise of note 10 a stuck lift has depth one: one `tUp`
   over a non-lift whnf (`dn_whnf_up_ne`, `_up_ind`, `_up_sort`). `tUp` is
   not a smart constructor; merging stays a reduction rule.

10. (2026-11-03, user ruling) `dn_normal_at_up` requires the lifted type to
   be a whnf, in both copies: `normal_derivation (nj_whnf Γ (tUp s s' A))`
   in `PCUICDeepNormal.v` and `certified_derivation (nj_whnf ...)` in
   `PCUICNormalCertificate.v`, placed after the `leq_sort` premise. Done.
   Internal restatements in `Conversion/PCUICNormalSound.v` (all proved):
   - `raises Σ Γ A B` (zero or more lifts) with `raises_typing`,
     `raises_conv`, `deep_normal_whnf_peel` (strip the `dn_normal_at_up`
     steps). By the depth-one remark of note 9 a `raises` has at most one
     step; the inductive was kept because it was already written and is no
     more complex than the two-case sum.
   - `deep_normal_whnf_product_shape`, `_ind_shape`, `_record_shape`
     conclude `raises Γ (tSort S) A` (resp. `raises Γ (tInd ..) A`) plus
     the derivation at `tSort S` (resp. the record facts at `tInd`);
     `_construct_positive_shape`, `_construct_nonrecord_shape`,
     `_cofix_shape`, the four `_prim_*_shape` keep their statements.
   - `deep_normal_product_reduction_certificate`,
     `deep_normal_ind_reduction_certificate`, `deep_normal_record_certificate`
     return the reduct `A'` of the type with a `raises` into it.
   - `deep_normal_whnf_neutral_certificate`, `neutral_certificate_prop`,
     `deep_normal_neutral_reduction_certificate` drop the unused
     `normal_form_eqb nA nA'` conjunct (the neutral rule now compares with
     `normal_type_el_eqb`).
   - `deep_normal_whnf_lambda_inv` keeps its statement; the `at_up` case is
     refuted by `whnf_up_not_intro` (a whnf `tUp s s' X` has `X` neither a
     product nor a lift) and `certified_whnf_up_body` (its body is a whnf
     and not a lift).
   - New: `deep_type_up_context_comparison` and
     `deep_normal_up_context_comparison` (the `nfUp` cases of the
     comparison soundness), via `conv_Up` and `deep_type_whnf_up_inv`.
   - `PCUICNormalRenaming.v`: `rename_normal_type_el_eqb`.
11. (2026-11-03) FALSE with lifts: `types_comparison`
   (`Conversion/PCUICQuotReductRetyping.v:83`, two types of one term compare
   at the sort of the first) and its computational twin
   `typing_types_comparison` (`PCUICComputationalNormalSound.v`, used by
   `PCUICNormalComplete.v` 2584, 2606, 4197). Counterexample: `t : A` with
   `A : tSort s`, and `t : tUp s s' A` by `type_Raise`; `tUp s s' A` is not
   typed at `tSort s` when `s <> s'`. Even with both types products the
   statement fails, since a lifted product computes to a product of lifted
   components at another sort. The callers (`spine_step` and the Quot
   reduct lemmas) only need typing facts (an argument typed at a domain),
   which survive by transport along `Chain` (`type_Raise`/`type_Lower` per
   lift step, `conversion_retype` per conversion step), but the product
   injectivity they apply is stated for a conversion at one sort. This is
   the unicity phase; not yet restated.
   (2026-11-03, follow-up) STOPPED: the Quot.ind half of
   `QuotReductRetyping` (`Conversion/PCUICNormalInjectivity.v:126`, proved
   by `quot_ind_reduct_retyping`) is FALSE with lifts, so the Chain
   restatement of `types_comparison` cannot save it. `type_App` lets a node
   store any product type of its head, so the matched `Quot.mk` spine can
   store lifted annotations: `tConst mk u'` has its declared type
   `tProd α _ sB (Sort u) B1`, `type_Raise` then `type_Conv` along
   `conv_up_Prod` give it `tProd α _ s' (Sort u) (tUp sB s' B1)` with
   `sB < s'`, and the same at nodes 2 and 3; the spine `n5` then has type
   `tUp _ s' (Quot α r)` and `type_Lower` types it at `Quot α r`, so the
   redex `Quot.ind n1 .. n5` is typed at `T`, which is `β n5` up to
   `Chain`. The reduct `n4 mk3` has its annotations fixed by
   `quot_function_domain`, hence type `β (Quot.mk_schema r mk3)` with the
   schema's unlifted annotations. Under homogeneous congruences (decision
   (a)) `n5` and the schema spine are not convertible (`conv_App` would
   compare `B1` with `tUp sB s' B1` at one sort), so `β n5` and
   `β (schema spine)` are not `Chain`-related and the reduct is not typed
   at `T`. The spec rule `conv_quot_ind` stays sound (it carries the
   reduct's typing), but the computational step, whose soundness is what
   `QuotReductRetyping` provides, fires on this redex. The `Quot.lift`
   half survives (its reduct type `β` does not mention the spine), modulo
   collapsing a `Chain` between `Quot α r` and `tUp _ _ (Quot α' r')` for
   `quot_spine_injective`. A rule change is needed; options: (i) the
   computational and normal-derivation `Quot.ind` steps check that the
   `Quot.mk` spine's stored annotations are the schema's (as the iota rules
   require `cstr_node_type` to BE the eliminator's type), and
   `QuotReductRetyping` gains that premise; (ii) typing forbids lifted
   (non principal) product annotations on application nodes; (iii) node
   congruences compare annotations up to `Chain` (reverses decision (a)).
   (2026-11-03, ruling) Option (i) chosen: the computational and
   certificate `Quot.ind` steps get the premise that the `Quot.mk` spine's
   stored annotations are the principal ones (read off the declared type of
   `Quot.mk` at its own instance and arguments, as `cstr_node_type` is for
   iota), and `QuotReductRetyping` gains it; `conv_quot_ind` is unchanged.
   A redex with deliberately lifted spine annotations stays stuck for the
   checker while the spec still converts it (the importer never produces
   such annotations); the stuck rule `dn_whne_quot_ind_stuck` must then also
   accept a non principal spine, or the normalization assumption fails on
   it. This is harmless for the injectivity assumptions because `Quot.ind`
   proves an SProp motive, and positive types exclude proof irrelevance.
   `Quot.lift` must NOT get the premise: its reduct type does not mention the
   spine, so the spec converts a lifted-spine `Quot.lift` redex to `f mk3`
   at a relevant (possibly positive) type, and a stuck checker would
   contradict `DeclarativeNeutralInjectivity`.
   NOT YET IMPLEMENTED, blocked: both halves still need `quot_spine_injective`,
   i.e. two `Quot` spines typing one term compare at a sort. The two types
   are lift free (the spine walk returns the declared codomains), but the
   `Chain` between them may pass through `tUp` (raise, convert at the larger
   sort, lower). Collapsing it needs `tUp a b Y ≡ tUp c b X` (or `≡ X`) to
   give `Y ≡ X` up to one lift, which is `dtca_Up` only after taking the
   whnf of `Y` (a product code computes by `up_Prod`, a nested lift merges).
   That needs the normalization assumption `DeepNormalizationIn`, which
   `quot_reduct_retyping` and its callers (`PCUICComputationalNormalCertification.v:47`,
   `PCUICComputationalNormalComparison.v:40`) do not take today; awaiting a
   ruling on threading it (or another route).
   (2026-11-03, ruling 2) Approved: `quot_reduct_retyping` takes
   `hNorm : DeepNormalizationIn Σ` (existing assumption), threaded through
   the sections of `PCUICComputationalNormalCertification.v` and
   `PCUICComputationalNormalComparison.v`. Both refinements accepted
   (`Quot.lift` gets no principal premise; `dn_whne_quot_ind_stuck` also
   accepts a non principal `Quot.mk` spine).
   Implementation plan (not yet done):
   - Premise. In `PCUICNormalSyntax.v`, `principal_annotsb ty args`: walk
     `ty` (`decl'.(cst_type)@[u']`) along `args`; at `tProd na sA sB A B`
     check `eqb (tProd na sA sB A B) (tProd na n.(aa_sdom) n.(aa_scod)
     n.(aa_dom) n.(aa_cod))` (schema's binder name, so names on the spine
     node are not compared) and continue at `B {0 := n.(aa_arg)}`.
     `quot_mk_principal_spineb Σ t := quot_mk_spineb Σ t && (head constant's
     declared type, at its instance, is principal for the spine)`.
     `dn_quot_ind` (computational and certificate) gains
     `principal_annotsb decl'.(cst_type)@[u'] [mk1; mk2; mk3] = true`; the
     two `dn_whne_quot_ind_stuck` rules take
     `quot_mk_principal_spineb Σ n5.(aa_arg) = false`.
   - Cost found: the stuck premise is a negated syntactic comparison of
     argument-dependent terms, so `ren_whne_quot_ind_stuck`
     (`PCUICNormalCertificateRename.v` ~1774) needs injectivity of `rename f`
     on terms for injective `f` (`nren` carries injectivity, as
     `rename_nf_eqb` uses for normal forms). No such lemma exists for terms;
     it is a structural induction (`term_forall_list_ind`, ~18
     constructors). `normal_derivation_step_quot` (used by
     `PCUICDeepNormalDeterminism.v` ~1265, ~1655, ~2030 and the twins in
     `PCUICNormalComplete.v` ~1378, ~1454, ~3257) must return the principal
     fact in its `Quot.ind` case so the step/stuck clash still closes.
   - Collapse plan for `spine_step` / `quot_spine_injective` (only lower
     steps need injectivity): induct on the `Chain` from a product
     `tProd na sA sB A B` with invariant "X : tSort s and X ≡ tProd na' sA'
     sC A' C at tSort s, with A ≡ A' at sA and, for every a : A,
     Chain (B{a}) (C{a})". Conversion step: compose (retype by
     `conversion_retype`). Raise step: `conv_Up` then `conv_up_Prod`
     (needs `s` compared with `sort_of_product sA' sC`, i.e. `chain_sorts`,
     which lives in `PCUICNormalComplete.v`, later in the build: move it,
     with `type_whnf_at` and `whnf_conv_sort`, before
     `PCUICQuotReductRetyping.v`); the codomain gains a raise. Lower step
     `tUp s s' Z`: if `s`, `s'` compare, `conv_up_refl`; otherwise take the
     whnf `W` of `Z` (hNorm); a product `W` gives, via `conv_up_Prod` and
     DeepTypeCtorInjStatement (`dtca_Prod`), the new product with codomain related by a
     conversion and a lower; any other `W` makes `tUp s s' W` (or its merge
     by `conv_up_up`) a stuck lift whnf (`dn_whnf_up_*`), which DeepTypeCtorInjStatement
     cannot relate to a product (`certified_whne_not_up` rules out
     `dtca_ne`), a contradiction. DeepTypeCtorInjStatement is used only at one conversion
     at one sort, so no assumption across a raise step is needed.
   Done (2026-11-03, commit "Quot.ind reduces only on a principal Quot.mk
   spine"): the premise as planned. `quot_mk_principal_spineb` matches the
   head and the kind itself (it does not call `quot_mk_spineb`) and checks
   `(#|args| =? 3) && principal_annotsb d.(cst_type)@[u] args`.
   `QuotReductRetyping`'s `Quot.ind` half gains the same principal premise
   (it is stated for the rule's instances). Internal restatements:
   `quot_step_property` (Determinism and NormalComplete) carries
   `m = 4 -> principal_annotsb decl'.(cst_type)@[u'] [m1; m2; m3] = true` in
   its matched spine case; `quot_ind_contraction_not_whnf` (both files)
   takes the principal premise; new `quot_mk_principal_spineb_eq` (both
   files). New lemmas: `map_injective_All`, `rename_injective` (structural,
   in `PCUICNormalRenaming.v`), `eqb_rename_injective`,
   `principal_annotsb_rename(_closed)`, `quot_mk_principal_spineb_rename`
   (`PCUICNormalCertificateRename.v`). `ren_quot_ind` and
   `ren_whne_quot_ind_stuck` take the new premises.
   Open statement gaining a lift case: `deep_type_ctor_agree` (the body of
   DeepTypeCtorInjStatement) had no case for two lifts, although `pcuic/PCUICLiftDesign.txt`
   proposes `dtca_Up`; without it DeepTypeCtorInjStatement is refutable on a reflexive
   stuck lift (`tUp s s' A ≡ tUp s s' A` with `A` neutral). Added as the last
   constructor: `dtca_Up s s' t t' A A'`, with `compare_sort Conv s t`,
   `wf_sort t`, `compare_sort Conv s' t'`, `wf_sort t'` and
   `sconv Γ A A' s`. New `deep_whne_not_up`; `type_agreement_neutral_right`
   gains the corresponding absurd case.
   Collapse design refined (2026-11-03, not yet implemented). Sort
   uniqueness is needed inside the collapse (to merge `tUp s1 s' (tUp a b R)`
   and to move `tUp s1 s' P` to `tUp (sort_of_product ..) s' P`), and it is
   itself a chain collapse, so it cannot be used. It comes from hNorm
   instead: normalizing a whnf `W : tSort s1` as a term at `tSort s1`, the
   rule `dn_normal_prod` gives `normal_sort_eqb s1 (sort_of_product sA sB)`
   and `dn_normal_up` gives `normal_sort_eqb s1 b` for `W = tUp a b R`. So:
   (M1) certified whnf: `Z : tSort s1` gives `W` whnf, `Z ≡ W` at `s1`, and
   `deep_normal_whnf W n (tSort s1) nA U` (extend `type_whnf_at`, which
   already destructs this certificate), whence those two index facts.
   (lagree) `lagree Γ T U`: either both products with domains converting at
   some sort and `forall x : A_T, Chain B_T{x} B_U{x}`, or both non products
   with `core T ≡ core U` at some sort, `core` stripping one lift.
   (E1) `lagree W0 T`, `T`, `T'` whnf, `T ≡ T'` at a sort gives
   `lagree W0 T'`: DeepTypeCtorInjStatement once, then each constructor (`dtca_Up` gives
   the cores' conversion; `dtca_ne` against a product or a lift is absurd).
   (M2) lift of a whnf: from M1's `W`, `wf s'`, `leq s1 s'`: some whnf `V`
   with `tUp s1 s' Z ≡ V` at `s'`, `lagree W0 W <-> lagree W0 V`. If
   `normal_sort_eqb s1 s'`, `V = W` (`conv_up_refl`); else classify `W` by
   DeepTypeCtorInjStatement on `W ≡ W`: sort/ind/ne gives `V = tUp s1 s' W` (stuck); a
   product gives `V = tProd na sA s' A (tUp sB s' B)` (`conv_Up` to the
   product sort, `conv_up_Prod`; codomain chains gain a raise forward, a
   lower backward); `tUp a b R` gives `conv_up_up` to `tUp a s' R`, which is
   `V` if stuck and `R` (`conv_up_refl`) otherwise.
   Chain induction, invariant `∑ T, whnf T × X ≡ T at a sort × lagree W0 T`:
   conversion steps compose; raise: M1 on `X`, E1, M2; lower: M1 on `Z`, M2,
   E1 on `V`, back through M2. Corollaries: `chain_sorts` (cores are sorts,
   then `whnf_conv_sort`), the product case for `spine_step`, the neutral
   case for `quot_spine_injective` (cores `Q1 ≡ Q2`). DeepTypeCtorInjStatement is used only
   at one conversion at one sort. Planned home: a new file
   `pcuic/theories/Conversion/PCUICChainCollapse.v` before
   `PCUICQuotReductRetyping.v`, section with `hNorm` and `hInj`.

12. (2026-11-03) Chain collapse implemented in
   `Conversion/PCUICChainCollapse.v` (section on `wfΣ hNorm hInj`; M1 as
   `whnf_at_sort`, `lagree`, E1 as `lagree_conv`, M2 as `lift_whnf`,
   `chain_collapse`; corollaries `chain_lagree`, `chain_product_collapse`,
   `chain_neutral_collapse`, `chain_sorts_collapse`). DeepTypeCtorInjStatement is used only
   at one conversion at one sort. `PCUICQuotReductRetyping.v` restated:
   `types_comparison` removed; `spine_step` via the product collapse and
   typing along the codomain chain; `conv_app_step` now takes the product
   conversion as an argument; new helpers `vass_relevance`,
   `prod_cod_conv`, `quot_consistent_transfer`, `principal3`,
   `subst_lift_succ`; `quot_spine_injective` via the neutral collapse;
   `quot_ind_reduct_retyping` takes the principal premise and converts the
   declared type at `u` and `u'` (`conv_boundary_decl_type_conv`), then
   node by node; `quot_reduct_retyping` takes `hNorm`.
   STOPPED at `PCUICComputationalNormalSound.v`: `chain_comparison_at_sort`
   and `typing_types_comparison` are false with lifts (note 11), and they
   have about 30 call sites (this file: 175, 838, 921, 970, 1213, 1403,
   1409, 1848; also ComputationalNormalCertification, ProjectionRetyping,
   NormalAppInjectivity, NormalStructuralComplete, NormalComparisonInduction,
   NormalValueInjectivity, NormalComparisonSteps, NormalComplete). Their
   consequences are false too, e.g. `beta_annotations_product_comparison`
   (line ~174): the lambda's principal type `tProd na' sA' sB' A' B'` and an
   App node storing `tProd na sA' s'' A' (tUp sB' s'' B')` (by `type_Raise`,
   `conv_up_Prod`, `type_Conv`) do not convert at one sort. Each use can be
   rebuilt from the collapse corollaries (domains convert, codomains are
   `Chain`-related, typing transported along the chain), but the collapse
   needs `hNorm` and `hInj`, and `PCUICComputationalNormalSound.v`
   currently assumes neither (its theorems, e.g. `whred_comparison_sound`,
   `iota_step_comparison_injective`, take only `wfΣ`). Decision needed:
   may `hNorm` and `hInj` be threaded into `PCUICComputationalNormalSound.v`
   and the files above (as approved for ComputationalNormalCertification and
   ComputationalNormalComparison)? Uncommitted: `typing_principal` gained
   its `type_Raise`/`type_Lower` cases (compiles).
   (2026-11-03, follow-up) Threading approved. STOPPED again: a rule change
   is needed for beta. `dn_beta` (`PCUICNormalCertificate.v:102`, also
   `PCUICDeepNormal.v:113`) steps `tApp na sA sB A B (tLambda na' sA' sB' A'
   B' b) a` to `b{0 := a}` with no annotation check, and
   `beta_step_comparison_injective` (`PCUICComputationalNormalSound.v:241`,
   used by `whred_comparison_sound` at 1731) claims the spec conversion of
   that step. Counterexample: `λ := tLambda na' sA' sB' A' B' b` has
   principal type `P' := tProd na' sA' sB' A' B'`; by `type_Raise` it has
   type `tUp (sort_of_product sA' sB') s'' P'` with `sB' < s''`, and by
   `type_Conv` along `conv_up_Prod` it has type
   `tProd na' sA' s'' A' (tUp sB' s'' B')`. So `tApp na' sA' s'' A'
   (tUp sB' s'' B') λ a` is well typed. The only spec rules touching a beta
   redex are `conv_beta` (annotations of the node and the lambda identical)
   and the homogeneous `conv_App`/`conv_Lambda` (decision (a)), which would
   compare `tUp sB' s'' B'` with `B'` at one sort; eta only rebuilds the same
   mismatched redex. Hence the redex and `b{0 := a}` are not convertible in
   the spec, while the computational step identifies them. The product
   collapse gives only domain conversion and codomain chains, so it cannot
   supply the premises of `beta_step_comparison_from_annotations`.
   Options: (i) `dn_beta` and the computational beta check that the
   lambda's annotations are the node's (as option (i) for `Quot.ind`; the
   elaborator stores principal annotations); (ii) a spec beta rule whose
   lambda is typed at the node's stored product rather than syntactically
   annotated with it (`tApp P (tLambda P' b) a ≡ b{0 := a} : B{0 := a}`
   when `tLambda P' b : P`), sound in the set model since lifts erase;
   (iii) annotation comparison up to `Chain` in congruences (reopens
   decision (a)). I would pick (ii): it keeps the checker unchanged and
   matches the untyped reading of beta. Other steps of this file use the
   two false lemmas only between inductive or neutral types (lifts on
   `tInd` are stuck), which the core collapse handles without a rule change.
   (2026-11-03, ruling: option (ii)) `conv_beta` relaxed: binders
   `na' A' B' sA' sB'` added after `sB`, the redex is
   `tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a`, and a fifth premise
   `typing Σ Γ (tLambda na' sA' sB' A' B' t) (tProd na sA sB A B)` (the
   node's stored product); the four old premises (binder, codomain sorting,
   `t : B` in `Γ ,, vass na sA A`, `a : A`) stay, so the old rule is the
   case `type_Lambda`. Option (i) is wrong because the Template checker runs
   untyped beta on erasures, so a typed annotation check in the computational
   step has no counterpart there. Decision (a) (homogeneous congruences,
   principal annotations from the elaborator) still stands.
   `beta_step_comparison_injective` must derive `t : B` in `Γ ,, vass na sA A`
   from the lambda's principal typing: chain collapse on the two products
   (domains convert, codomain chain at `tRel 0` after weakening), then
   context conversion and typing along the chain.
13. (2026-11-03) Internal restatements made while threading lifts (no new
   open statement; `hNorm`, `hInj` threaded into
   `PCUICComputationalNormalSound.v` as approved):
   - `conv_boundary_beta` (`PCUICConversionBoundary.v`) takes the relaxed
     beta's binders and fifth premise; `PCUICAnnotatedBeta.v` supplies it
     by `type_Lambda`.
   - `beta_step_comparison_injective` now takes `wfΣ hNorm hInj`. It does
     not use context conversion (which would need sort and relevance
     agreement of the binders): it weakens both typings of the lambda into
     `Γ ,, vass na sA A`, collapses the product chain there, instantiates
     the codomain chain at `tRel 0`, and moves the body over by
     `weakening_typing` plus `substitution0` at `tRel 0`.
     `beta_annotations_product_comparison`,
     `matching_beta_step_comparison_sound` and
     `beta_step_comparison_from_annotations` are deleted (false with lifts,
     no other users).
   - `chain_comparison_at_sort` and `typing_types_comparison` deleted;
     replaced by `chain_core_collapse`, `chain_ind_collapse`,
     `chain_ind_prod_absurd`, `chain_prod_ind_absurd`
     (`PCUICChainCollapse.v`) and `typing_ind_types_comparison`.
   - `arity_concl_prod_peel`, `arity_concl_ind_head`, `mkApps_arity_concl`
     now relate types by `Chain` instead of one conversion at one sort.
   - New `up_refl_step_comparison_sound`, `up_up_step_comparison_sound`,
     `up_prod_step_comparison_sound`, `up_step_comparison_sound`: the lift
     steps of `normal_derivation` are spec conversions (`conv_up_refl`,
     `conv_up_up`, `conv_Up` then `conv_up_Prod`, `conv_Up`).

14. (2026-11-03) `dn_normal_up` gains the premise `nj_whnf Γ (tUp s s' A)`
   (the lift is stuck), as `dn_normal_at_up` already has. This is a premise,
   not recorded data, under the standing licence to strengthen
   `normal_derivation`: without it the term-level lift comparison cannot
   rebuild a `deep_type` for the body (the body of a type-level lift need not
   be whnf, e.g. a product). In `PCUICComputationalNormalComparison.v` the
   whnf inversions (`comp_deep_normal_whnf_{sort,prod,neutral,lambda,ind,
   cofix,construct}_inv`, `comp_whnf_prim_array_inv`) no longer report the
   node's type, since `dn_normal_at_up` may wrap it in a stuck lift; the record
   inversion returns a retyping `t : A -> t : tInd ..` instead of `A = tInd ..`;
   callers rebuild the typings they need (`annotated_ind_node_sort`,
   `type_Prod`, `type_Sort`). New: `comp_whnf_prim_scalar_inv`,
   `comp_up_whnf_inner`, `comp_deep_type_whnf_up_inv`,
   `comp_deep_normal_whnf_up_inv`, `comp_type_up_comparison`,
   `comp_whnf_up_comparison` (both via `conv_Up` and `conversion_retype`).
   The section gains `hNorm`.

15. (2026-11-03) `dn_type_up`, `dn_normal_up` and `dn_normal_at_up` gain the
   premise `wf_sort Σ S` (the stored sort of the lifted type), again a
   premise under the strengthening licence. Without it certification of a
   stuck lift is false: the certificate needs `tUp s s' A : tSort S`, and
   `normal_sort_eqb S s'` does not transfer well-formedness from `s'`.
   `structural_type_chain_comparison` is restated at `sSProp` (its only user
   is the proof-irrelevance case) via the new `chain_sprop_conv`;
   `chain_sort_relevance`, `relevance_irrelevant_sprop` and
   `sort_of_type_compare` are added to `PCUICChainCollapse.v`.
   `projection_retyping_full` is added and `projection_retyping` derived from
   it. In `PCUICComputationalNormalCertification.v` the neutral application's
   product conversion comes from comparison soundness on the head type's
   normal form (`certification_app_compatible`) and the spine step from
   `chain_product_collapse`; the projection site uses `chain_ind_collapse`.

16. (2026-11-03) The certificate-level `dn_normal_up`
   (`PCUICNormalCertificate.v`) gains the premise
   `certified_derivation (nj_whnf Γ (tUp s s' A))`, mirroring note 14: without
   it an unstuck lift is read both through its reduct and as a stuck node, and
   `normal_derivation_normal_whnf_unique` fails. In `PCUICNormalComplete.v`
   (uncommitted, does not compile yet): `chain_sorts` and its `sort_reach`
   helpers are deleted, `sort_of_type_unique` is `sort_of_type_compare`,
   `chain_sort_indices` concludes relevance agreement (approved),
   `prim_not_at_product`/`prim_not_at_ind` go through `chain_lagree` and
   `chain_core_collapse`, `normal_whnf_neutral_unique` excludes `tUp` in its
   type hypothesis, `normal_whnf_prim_unique` takes a not-a-lift hypothesis
   (`prim_type_not_up`), and the lift cases of determinism are ported from
   `PCUICDeepNormalDeterminism.v`.

   RULED (coordinator, 2026-11-03): `deep_normal_whnf_sort_type` (a term
   normalized at `tSort S` has a type normal form at `S`) was false: for
   `x : tUp s s1 (tSort S)` in context, `x` lowered to `tSort S` is read by
   `dn_normal_neutral` (inferred type `tUp s s1 (tSort S)`, forms equal up to
   lifts), but `dn_type_neutral` demanded the neutral be inferred at a sort
   exactly. `dn_type_neutral` (DeepNormal and certificate) is relaxed as
   `dn_normal_neutral` already works: the neutral is inferred at any `A'`
   with `nj_type Γ A' nA' S` and `normal_type_el_eqb (nfSort s) nA' = true`,
   replacing the premises `nj_neutral Γ A nA (tSort s') S`,
   `normal_sort_eqb s s'` and `normal_sort_eqb S (super s')`. This completes
   the design's rule that stored-versus-inferred comparisons are up to lifts
   at every such site; the design list had omitted the type-level neutral.
   Consequences so far: `ren_type_neutral` (CertificateRename) restated with
   the new premises; `deep_type_whnf_neutral_inv` (NormalSound) now gives
   only `∑ A' U, deep_neutral Γ T n A' U`; `normal_conversion_retype`
   (NormalSound, any type) added and used by
   `deep_type_of_neutral_context_sound`.

17. (2026-11-03) Internal restatements and new lemmas for the relaxed
   `dn_type_neutral` (no rule change, no new open statement):
   - Determinism (DeepNormalDeterminism and the certificate copy in
     NormalComplete): new `whnf_sort_type_no_step` /
     `type_whnf_sort_el_no_step` (a whnf type whose normal form is a sort up
     to lifts takes no step), `el_sort_eqb_trans`, `up_core_sort`,
     `type_whnf_sort_el_core`, `neutral_not_sort_property`. Two derivations
     of the relaxed rule reduce their inferred types to one whnf, so the
     recorded sorts agree.
   - `comp_deep_type_whnf_neutral_inv` (ComputationalNormalComparison) gives
     only `∑ A' U, deep_neutral Γ T n A' U`, like its certificate analogue.
   - Certification: `certification_type_whnf_sort_el` and
     `certification_type_sort_el` (a term of a type whose normal form is
     `nfSort s` up to lifts has type `tSort s`, through `type_Lower`).
   - NormalComplete: `deep_normal_whnf_structural_sort` (false with lifts:
     the raise reads a structural form at `tUp s s' X`) is replaced by
     `deep_normal_whnf_structural_type`, which returns the deep type and moves
     typings at the assigned type down to the sort. New
     `deep_normal_whnf_lifted_sort_type`, the same for any assigned type with
     `up_core_sort A <> None`. `deep_normal_typed_at_sort` goes through
     `chain_lagree`, and `comparison_complete_observe` gets `s ≡ s'` from
     `deep_normal_unique` after renormalizing `u` at `B : tSort s`, where
     before it used `chain_sort_indices`.
   - AppInjectivity: `deep_normal_whnf_not_proof` (new), used by
     `deep_normal_proof_sort`.
   OPEN (stopped here): `neutral_app_inj_annotation_agreement` (AppInjectivity
   ~245) and `converted_types_agree` (ValueInjectivity 68) call the deleted
   `chain_comparison_at_sort`. Both conclude a `deep_type_ctor_agree` between
   two whnf types related only by a `Chain`. With lifts this is false for
   products: `dn_up_prod` lifts the codomain, so codomains are related by
   chains and not by `sconv`. The planned fix restates them to return
   `lagree` (from `chain_lagree`) and adapts the call sites
   (ValueInjectivity 103, 123, 196, 237, 310; ComparisonSteps 889, 1179;
   ConstructorObserver 3131). Products then give domain conversion plus
   codomain chains. Call sites that need `sconv` of the codomains (the
   application injectivity route through `NeutralAppInjStatement`) may need an
   open-statement change. Decide before continuing.
18. (2026-11-03) Restatements after the `lagree` ruling (no open statement
   changed):
   - ValueInjectivity: the section also takes `hNorm : DeepNormalizationIn Σ`.
     New `converted_types_chain` (the endpoint types of a conversion are
     chain related). `converted_types_agree` now returns `lagree` through
     `chain_lagree` (and needs only the left sort). New
     `converted_core_types_agree`: if the left type is not a product and
     neither type is a lift (`lift_core X = X`), DeepTypeCtorInjStatement still gives
     `deep_type_ctor_agree`, via `chain_core_collapse`. New
     `positive_type_core`. The inductive call sites use the core version;
     `positive_type_not_product` inverts `lagree`.
     `typed_constructor_inductive_instances` uses `chain_ind_collapse`.
     ConstructorObserver threads `hNorm` through every theorem that took
     `injective`.
   - AppInjectivity: `neutral_app_inj_annotation_agreement` returns `lagree`.
     The application route through `NeutralAppInjStatement`
     (`neutral_app_comparison_from_components` and
     `neutral_app_structural_comparison`, which have no callers in any
     package) is false with lifts. Counterexample: `g = f` stored at
     `tProd na sa s'' A (tUp sb s'' B)`. Neither lemma can be proved from
     `NeutralAppInjStatement` plus chains. Instead of changing `NeutralAppInjStatement`, both
     lemmas now take the product agreement
     `deep_type_ctor_agree Σ Γ Conv (tProd na sa sb A B) (tProd na' sa' sb' A' B')`
     as a premise. To prove them unconditionally, `NeutralAppInjStatement` would have
     to conclude what `dna_app` concludes: `compare_sort sa sa'`,
     `compare_sort sb sb'`, `A ≡ A'` at `sa` and `B ≡ B'` at `sb`.
     `structural_neutral_type_chain_comparison` and
     `structural_neutral_inferred_type_comparison` are now stated at left sort
     `sSProp` (via `chain_sprop_conv`). At a general sort they are false: a
     neutral `A` and `tUp s s' A` are chain related, but their normal forms
     differ.
   - ComparisonSteps: `proof_declarative_comparison_step` uses
     `chain_sprop_conv` and the relevance form of `chain_sort_indices`.
   STOP (rule change needed): `lambda_whnf_declarative_comparison_step`
   (ComparisonSteps ~584) is false with lifts. Take `f = tLambda na sA sB A B b`
   and `g = tLambda na sA s' A (tUp sB s' B) b` with `sB <= s'`, `sB <> s'`.
   `f` is typed at `tProd na sA s' A (tUp sB s' B)` by `type_Raise` plus
   `conv_up_Prod`. `conv_beta` allows the lambda's annotations to differ
   from the application node's ("by lift placement"). So `f x` and `g x` both
   reduce to `b`, and `conv_η_fun` gives `f ≡ g`. But `normal_form_eqb`
   compares nfLambda codomain sorts with `normal_sort_eqb` and codomains with
   `normal_form_eqb`, so `sB` vs `s'` and `nB` vs `nfUp sB s' nB` fail.
   Completeness needs the nfLambda case of `normal_form_eqb` to compare the
   codomain sort by relevance and the codomain by `normal_type_el_eqb`, as for
   products in `normal_type_el_eqb`, or to drop the codomain fields. This is
   an algorithm change; awaiting a ruling.
   RULED (2026-11-03): relax the nfLambda case (codomain sort by relevance,
   codomain by `normal_type_el_eqb`, fields kept). NOT YET APPLIED: the
   relaxation does not make the lambda step true. Take a neutral `n` with
   `n : tProd na sA sB A B` and `n : tProd na sA s' A (tUp sB s' B)`. Normalized
   at each type (`dn_normal_fun`), the eta bodies are the application nodes
   `tApp na sA sB A B n x` and `tApp na sA s' A (tUp sB s' B) n x`, whose
   normal forms are `nfApp` nodes differing in the codomain sort (`sB` vs
   `s'`) and codomain (`nB` vs `nfUp sB s' nB`); `nfApp` compares both
   strictly. Yet the two nodes are declaratively convertible: with
   `h := tLambda na sA sB A B (tApp na sA sB A B n (tRel 0))`, `conv_η_fun`
   plus `conv_beta` give `n ≡ h` at the left product; transported along the
   typed path to the right product, `conv_App` at the right node and the
   relaxed `conv_beta` (lambda annotations differing from the node's) give
   `tApp ..s'.. (tUp B) n a ≡ tApp ..sB.. B n a`. The same derivation shows
   the relaxed nfLambda case is sound. Consequences, awaiting a ruling:
   (a) the `nfApp` case of `normal_form_eqb` must also compare the codomain
   sort by relevance and the codomain by `normal_type_el_eqb`;
   (b) `DeclarativeNeutralInjectivity` is false with lifts: `dna_app`
   concludes `compare_sort sb sb'` and `B ≡ B'` at `sb` for these two nodes.
   It would have to conclude relevance agreement of `sb sb'` and a chain
   between `B` and `B'` (both under the left binder) instead, which is a
   change beyond adding lift cases. `NeutralAppInjStatement` is unaffected.
   APPLIED (2026-11-03): (a) is applied (`normal_form_eqb`'s nfApp case,
   `PCUICNormalForms.v`; soundness in `PCUICNormalSound.v` and
   `PCUICComputationalNormalComparison.v` through `DeepTypeBothAt` /
   `CompTypeBothAt`, the pair of the strict comparison and the el-upper
   comparison; completeness readers in `PCUICNormalComplete.v`,
   `PCUICNormalAppInjectivity.v`, `PCUICNormalCongruenceComplete.v` lift
   their strict codomain equalities with `normal_form_eqb_el`). (b) is
   approved in principle; its consumers are the sites listed in note 19.
   APPLIED (2026-11-03): (b) is applied. `dna_app`
   (`PCUICNormalInjectivity.v`) now has the premises
   `relevance_of_sort sb = relevance_of_sort sb'` and
   `Chain Σ (Γ ,, vass na sa A) B B'` in place of `compare_sort Σ Conv sb sb'`
   and the codomain conversion at `tSort sb`; `declarative_neutral_app_left`
   returns them. The producer `normal_ctx_bridge_declarative_agreement`
   (`PCUICNormalComparisonInduction.v`) moves the chain across the bridge
   with the new `normal_ctx_bridge_chain_app` (a chain under `Δ ,,, Θ` is a
   chain under `Γ ,,, Θ`, by `normal_ctx_bridge_conv_app` on each step and
   `normal_ctx_bridge_typing_app_reverse` on each raise or lower). The
   consumers `neutral_app_comparison_from_declarative_agreement`,
   `neutral_app_comparison_from_full_injectivity` and
   `structural_neutral_agreement_comparison` (`PCUICNormalAppInjectivity.v`)
   take a codomain hypothesis that turns the chain into
   `normal_type_el_eqb Σ sb nB sb' mB = true` (the structural instance uses
   `structural_chain_el_comparison_complete`, note 20); the step
   `neutral_app_declarative_comparison_step` (`PCUICNormalComparisonSteps.v`)
   takes an extra `el_comparison_below Σ bound` hypothesis for the codomain.
   `comp_neutral_app_comparison` and the `PCUICQuotReductRetyping.v`
   destructs do not depend on the changed components.

19. (2026-11-03) RULING (i), recorded: the soundness lambda step
   (`normal_whnf_lambda_context_comparison_step`,
   `comp_whnf_lambda_comparison`) needs a `Chain` between the two products
   built through a common upper sort `U := Sort.sup (sort_of_product sa sb)
   (sort_of_product sa' sb')` (`conv_up_Prod` on each side, `conv_Prod` at
   the lifted codomains in the middle), which needs the core sorts of the
   codomain forms to compare; so `el_gen` carries the sorts of both forms
   (`normal_type_el_eqb Σ s n s' m`) and `DeepTypeElUpperAt` returns a common
   lower bound of the two sorts plus the lifted conversion at every common
   upper sort.
   PROVED (2026-11-03, note 20) the el-completeness lemma: "a `Chain` under
   the left binder between the codomains, with derivations at `sb` and `sb'`,
   gives `normal_type_el_eqb Σ sb nB sb' mB = true`". Original sketch: from the chain
   between the whnf reducts, `chain_lagree` (`PCUICChainCollapse.v`) gives
   `lagree`; the core case compares the stripped forms with
   `type_comparison_below` at the conversion's sort (`el_gen_strip_l`,
   `el_gen_generic`, sort agreement by `sort_of_type_compare`); the product
   case recurses on the codomain after weakening the chain under the left
   binder (a chain weakening lemma is needed; `lagree_prod` gives the
   codomain chains at every instance, instantiate at `tRel 0` and use
   `normal_lift_subst_rel0`); binder relevance agreement comes from the sort
   agreement through `j_vass_s`. Its consumers (all the former
   `chain_comparison_at_sort` uses, removed with note 11):
   `PCUICNormalComparisonSteps.v` 607 and 739 (lambda steps; the body
   conversion then goes through `normal_app_codomain_transport` with the
   codomain chain instead of `normal_eta_app_component_transport`), 984
   (record step: the right whnf type may be a lifted inductive, to check),
   2757 (context declaration types: use the declaration conversion of the
   context comparison, if it carries one, since the chain alone does not give
   a strict `normal_form_eqb`), 3271 and 3292 (irrelevant case tests: a chain
   between the case types does not give the strict comparison of the tests;
   if the tests are compared strictly this is a rule question),
   `PCUICNormalComparisonInduction.v` 361 (spine product agreement through
   `chain_product_collapse`) and 1267 (`comparison_assigned_inductive_head`
   is FALSE as stated with lifts: `t : tUp s s' (tInd i u params)` is whnf
   and `t : tInd i u params` by `conv_Raise`; it must conclude
   `lift_core A = tInd i u' params'`).

20. (2026-11-03) The el-completeness lemma of note 19 is
   `chain_el_comparison_complete_in` in `PCUICNormalStructuralComplete.v`
   (section `StructuralCompleteness`, context `wfΣ hNorm hInj`). It is
   parameterized by a class `P : normal_form -> Type` of left forms with four
   closure hypotheses: `P` passes under `nfUp` and to both children of
   `nfProd`; a whnf transport oracle `whnfP` (a `P`-form with `nf_el_core`
   true, certified whnf under `Γ`, is whnf under any bridged `Δ`); and a
   strict comparison oracle `compP` (`P`-forms compare by `normal_form_eqb`
   from a conversion at a sort, across a bridge). Conclusion: for `P n`,
   `normal_ctx_bridge Σ Γ Δ`, `deep_type Σ Γ A n s`, `deep_type Σ Δ B m s'`,
   `Chain Σ Γ A B` gives `normal_type_el_eqb Σ s n s' m = true`. Proof by
   strong induction on `nf_size n`: reduce both sides (`chain_reducts`); a
   core form uses `chain_bridge_reverse`, `chain_core_right`, the new
   `deep_type_whnf_lift_core` (stripping the right form's lifts certifies
   `lift_core B` at `nf_strip_up m` and `nf_core_sort s' m`), `compP`,
   `conv_sorts_agree` and `el_gen_generic`; `nfUp` lowers the left side with
   `chain_raise` (`deep_type_whnf_up_inv`, `certified_whnf_up_body`);
   `nfProd` uses `chain_product_right`, `deep_type_whnf_product_inv`,
   `chain_product_collapse` (domains), `chain_product_codomains` (codomain
   chain under the left binder), `conv_sorts_agree`, `chain_sort_relevance`
   (codomain relevance from the domain conversion), the new
   `vass_tip_relevance` (binder relevance from the context), and
   `el_gen_prod_intro`. Instances: `structural_chain_el_comparison_complete`
   (`P := structural_type_form`, oracles `deep_type_whnf_structural_head` and
   `structural_type_comparison_complete`), used by
   `structural_neutral_agreement_comparison`; the size-bounded instance
   (`P := fun n => nf_size n < bound`, whnf oracle through
   `certified_neutral_whne_bridge` for neutral cores, sorts and inductives
   being whnf everywhere, comparison oracle `type_comparison_below`) is the
   `el_comparison_below Σ bound` consumed by the lambda and application
   steps; it is still to be built in `PCUICNormalComparisonInduction.v`.

21. (2026-11-03) STOP, rule question, found while recompiling
   `PCUICNormalComparisonSteps.v` after note 18 (b):
   `spine_entry_declarative_agreement` (`PCUICNormalComparisonSteps.v` 61) is
   the per-node content of a `dna_app` chain decomposed into an application
   spine (`declarative_agreement_decompose_app_rec`); it recorded
   `compare_sort Σ Conv aa_scod aa_scod'` and the codomain conversion at
   `tSort aa_scod`, which `dna_app` no longer supplies, and
   `spine_declarative_comparison_step` uses them to close the `nfArg` clause
   of `normal_form_eqb`, which compares codomain sorts with `normal_sort_eqb`
   and codomains with `normal_form_eqb`. The nfApp counterexample of note 18
   applies verbatim with a stuck cofixpoint head: `n := mkApps (tCoFix defs
   idx) args0` typed at `tProd na sA sB A B` and, by `type_Raise` with
   `conv_up_Prod`, at `tProd na sA s' A (tUp sB s' B)`; the nodes
   `tApp na sA sB A B n x` and `tApp na sA s' A (tUp sB s' B) n x` are
   convertible, and their forms `nfCoFix idx nds (nfCons (nfArg r sA sB nA nB
   nx) ..)` and `nfCoFix idx nds (nfCons (nfArg r sA s' nA (nfUp sB s' nB) nx)
   ..)` fail the strict `nfArg` clause. So the comparator is incomplete on
   spine nodes exactly as it was on `nfApp`. Proposed rule: extend ruling (a)
   to `nfArg` (compare the codomain sort by relevance and the codomain by
   `normal_type_el_eqb`, fields kept), with `spine_entry_declarative_agreement`
   restated like `dna_app` (relevance agreement and a `Chain` under the left
   binder) and `spine_declarative_comparison_step` taking
   `el_comparison_below`. Cost: `normal_form_eqb` (`PCUICNormalForms.v`),
   `PCUICNormalFormEquality.v`, `PCUICNormalRenaming.v`, the spine soundness
   in `PCUICNormalSound.v` (`spine_comparison_sound`,
   `deep_spine_comparison`, the `nj_spine` clause of the sound-form table,
   mirroring `DeepTypeBothAt`) and `PCUICComputationalNormalComparison.v`
   (`comp_spine_comparison_sound` and its users), and the fix and cofix
   completeness steps. RULED (2026-11-03): ruling (a) extended to `nfArg`.
   Applied: the `nfArg` clause of `normal_form_eqb` compares the codomain sort
   by relevance and the codomain by `normal_type_el_eqb` (refl/sym/trans and
   renaming unchanged); `spine_comparison_sound` and
   `comp_spine_comparison_sound` carry `DeepTypeElUpperAt` /
   `CompTypeElUpperAt` for the codomain and the spine walks mirror the
   `nfApp` step (`deep_type_el_upper_chain`, `normal_app_codomain_transport`);
   the spine uniqueness clauses (`PCUICDeepNormalDeterminism.v`,
   `PCUICNormalComplete.v`) go through `normal_form_eqb_el`;
   `spine_entry_declarative_agreement` is restated like `dna_app` and
   `spine_declarative_comparison_step`, the four cofix steps and the two
   neutral fix steps take `el_comparison_below`.

23. (2026-11-03) STOP, rule question, found while closing the last two
   `chain_comparison_at_sort` sites of `PCUICNormalComparisonSteps.v`
   (`branches_declarative_comparison_step`, the `nfBranch` type field, and the
   right test of `irrelevant_case_guard_declarative_comparison_step`; the left
   test now closes from a real conversion,
   `declarative_neutral_case_result_types` over
   `case_result_types_assembled` in `PCUICNormalSound.v`). Both sites compare
   the two branch types STRICTLY from a typing-uniqueness `Chain`. A chain does
   not give a conversion, and `el_comparison_below` gives only
   `normal_type_el_eqb`, which the strict `nfProd` clause of
   `normal_form_eqb` (codomain sort by `normal_sort_eqb`, codomain by
   `normal_form_eqb`) does not follow from. The strictness is itself
   incomplete, not only at chains: with `S := sort_of_product sA sB` and
   `sB < S` (say `A : Type1`, `B : Type0`), `conv_up_refl` gives
   `tUp S S (tProd na sA sB A B) ≡ tProd na sA sB A B : tSort S` and
   `conv_up_Prod` (with `s' := S`) gives `tUp S S (tProd na sA sB A B) ≡
   tProd na sA S A (tUp sB S B) : tSort S`, so the two products are
   convertible at `tSort S`, both whnf, and their forms `nfProd r sA sB nA nB`
   and `nfProd r sA S nA (nfUp sB S nB)` fail the strict `nfProd` clause.
   Taking them as the two case returns makes two convertible cases whose
   branch types (and `nfBranch` type fields, and irrelevant right tests) have
   strictly different forms. The same pair refutes the injectivity assumption
   `DeepTypeCtorInjStatement` as stated: `dtca_Prod` demands `compare_sort Σ Conv sB sB'`
   and a codomain conversion at `tSort sB`, which this pair violates, so the
   claim of this file that "`A` and `tUp s s' A` are never related by
   convSpec0" does not protect `dtca_Prod` (the relation is between two
   products at one sort). Proposed rule (the product analogue of rulings (a)
   and (b)): the `nfProd` clause of `normal_form_eqb` compares the codomain
   sort by relevance and the codomain by `normal_type_el_eqb`; `dtca_Prod`
   concludes relevance agreement of the codomain sorts and
   `Chain Σ (Γ ,, vass na sA A) B B'` like `dna_app`;
   `type_product_declarative_comparison_step` takes `el_comparison_below`.
   With that, "el at equal sorts implies strict" holds (`dn_type_up` forbids
   trivial lifts and `dn_step_up` merges nested ones, so a top `nfUp` only
   faces a top `nfUp`), and both sites close from `el_comparison_below` plus
   `normal_sort_eqb` of the two case sorts, with no change to `nfBranch`.
   Alternative without a rule change: a `case_branch_type_conv` lemma
   (branch types of two predicates related by `conv_predicate` convert at
   `tSort ps`, needing the lifted-predicate reading of
   `case_branch_type_gen`, `conv_subslet2` for the instantiated constructor
   indices and the constructor congruence), but it only restores completeness
   relative to the refutable `dtca_Prod`. Not applied: awaiting the ruling.
   State: the working copy of `PCUICNormalComparisonSteps.v` still references
   the removed `chain_comparison_at_sort` at these two sites and does not
   compile; everything before it in the build order compiles.
   RULED (user, 2026-11-03): the proposed rule, including the restatement
   of the open statement `DeepTypeCtorInjStatement` through `dtca_Prod`. Application in
   progress: the `nfProd` clause of `normal_form_eqb` is relaxed and
   `PCUICNormalForms.v`, `PCUICNormalFormEquality.v`,
   `PCUICNormalRenaming.v`, `PCUICDeepNormalDeterminism.v` compile.
   STOP (2026-11-03), found while repairing `PCUICNormalSound.v`: the
   relaxed clause as ruled breaks the ASSUMPTION-FREE soundness of
   telescope spines. `DeepNormalContextComparisonAt n` (strict `eqb` of two
   deep normal forms plus `t : T` gives `t ≡ u : T`) is false at term-level
   products: `t := tProd na sA sB A B : tSort (sort_of_product sA sB)` and
   `u := tProd na sA sB' A (tUp sB sB' B) : tSort (sort_of_product sA sB')`
   with `sB < sB'` of one relevance pass the relaxed clause, and
   `conv_typing` makes any `t ≡ u : T` type `u` at `T`, which fails when
   the two product sorts differ. The sound hypothesis is that the two
   normal types are el-equal (sorts of products then agree); `nfArg` records
   the argument type, so application spines supply it, but `nfCons` of a
   telescope spine (`dn_args_ass`) records no type, and the two telescope
   entries `Ξ_i[a_<i]` and `Ξ'_i[b_<i]` are related only through the
   previous arguments; relating their normal forms (or their sorts, when
   they reduce to sorts) is the completeness direction and needs `hInj`.
   So under the ruling as stated, `deep_normal_comparison_sound` is not
   provable without an assumption (the sort agreement is true but only by
   confluence). Proposed amendment: the `nfProd` clause of `normal_form_eqb`
   ALSO compares the product sorts, `normal_sort_eqb (sort_of_product sa sb)
   (sort_of_product sa' sb')`, keeping the relevance test and the `el_gen`
   codomain; the `nfProd` clause of `el_gen` is unchanged (no product sort
   test, el is up to lifts). Then two term-level products that pass the
   clause sit at one sort `S`, `conv_up_refl` erases both lifts of the
   chain through `U := S` (`deep_type_el_prod_upper`), and soundness is
   assumption-free with the old `DeepNormalContextComparisonAt` and
   `DeepTypeContextComparisonAt`; `el_eqb_strict_at_sort` still holds
   (`dn_type_prod` pins `S ≈ sort_of_product sA sB` on both sides);
   completeness at term level holds since two products convertible at
   `tSort S` are both certified with `S ≈` their product sort.
   RULED (user, 2026-11-03): the amendment is approved. Applied: the
   `nfProd` clause of `normal_form_eqb` tests `eqb r r'`, the domain sorts,
   the two product sorts, the codomain relevances, the domains strictly and
   the codomains by `el_gen` (`PCUICNormalForms.v`); `el_eqb_strict_at_sort`
   (`PCUICNormalStructuralComplete.v`) is proved; `PCUICNormalSound.v` keeps
   `DeepTypeContextComparisonAt`/`DeepNormalContextComparisonAt` unchanged
   and reaches the strict product comparison from `deep_type_el_prod_upper`
   through `deep_type_upper_context_comparison` (collapse at `U := S`, both
   lifts erased by `conv_up_refl`); the dead `normal_product_comparison_step`
   and `deep_type_product_whnf_comparison_step` are removed;
   `PCUICComputationalNormalComparison.v` mirrors this with
   `comp_type_upper_comparison`, `comp_type_product_comparison` and
   `comp_whnf_product_comparison` taking the codomain as `CompTypeElUpperAt`.
   `dtca_Prod` now concludes `relevance_of_sort sB = relevance_of_sort sB'`
   and `Chain pb Σ (Γ ,, vass na sA A) B B'`, where `Chain pb` (defined
   in `PCUICNormalInjectivity.v`) is `Chain` with its conversion steps at
   `pb` (`id : Chain Conv -> Chain`, `id`); the
   codomain is at `pb` because `conv_Prod` compares codomains at `pb`, and
   every external use of `DeepTypeCtorInjStatement` is at `Conv`, where the conclusion is
   the `Chain` of ruling (b). `type_ctor_inj_product_injective` returns the
   relevance agreement and the `Chain`. Consumers: `lagree_conv`
   (`PCUICChainCollapse.v`) substitutes the codomain chain with the new
   `chain_substitution_0`; `obs_products_agree`
   (`PCUICProductSortAgreement.v`); `conv_app_step` and `prod_cod_chain`
   (`PCUICQuotReductRetyping.v`) take and return chains, collapsing with
   `chain_product_collapse`/`chain_product_codomains` and rebuilding the
   application through `normal_app_codomain_transport` (the earlier claim of
   note 18 that the Quot retyping destructs did not depend on the changed
   components no longer holds for products);
   `structural_type_comparison_complete` is now derived from
   `chain_el_comparison_complete_in` (whose comparison oracle `compP` is
   restricted to `nf_el_core` forms, `structural_core_comparison_complete`)
   plus `conv_sorts_agree` and `el_eqb_strict_at_sort`; the determinism
   product cases read the codomain through `normal_form_eqb_el`.
   The two case sites are closed: `branches_declarative_comparison_step`
   takes `normal_sort_eqb Σ p.(psort) p'.(psort) = true` (from `dna_case`
   at the caller), the branch type typings at the predicate sorts on both
   sides, and `el_comparison_below`; the branch types compare up to lifts
   by the el completeness and are made strict by `el_eqb_strict_at_sort`
   at the sorts, which agree by `conv_sorts_agree`; the right test of
   `irrelevant_case_guard_declarative_comparison_step` is closed the same
   way; `nfBranch` stays strict. `type_product_declarative_comparison_step`
   takes `el_comparison_below`.
   Internal restatements in `PCUICNormalComparisonInduction.v` (no exported
   theorem changes): `el_comparison_below_of_type bound` is the size bounded
   instance of `chain_el_comparison_complete_in` (`P := fun n => nf_size n <
   bound`, whnf oracle `certified_neutral_whne_bridge`, comparison oracle the
   strict `type_comparison_below`); it feeds every step that takes
   `el_comparison_below`. `canonical_type_head` gained `cth_up` (a stuck
   lift read as a term of its sort is a canonical type head); its comparison
   step `type_up_declarative_comparison_step` (`PCUICNormalComparisonSteps.v`)
   lowers the lift onto a chain, compares the body up to lifts and makes the
   result strict with `el_eqb_strict_at_sort`. `certified_type_shape` has a
   third alternative for a top `nfUp`. Ruling C: `comparison_assigned_inductive_head`
   concludes `∑ u' params', lift_core A = tInd i u' params'` (the stored
   type may be a stuck lift over the inductive; proof by `chain_lagree`).
   `comparison_spine_product_argument` uses `chain_product_collapse` and
   `type_chain_with_sortings`. The positive type of a neutral, a nonrecord
   constructor (`nonrecord_constructor_positive_reduct`) and the reduct
   lemmas conclude `positive_under_lift Γ A := ∑ T', declarative_positive_type
   Σ Γ T' × Chain Σ Γ A T'` (a stuck lift over a positive type), and the
   no-confusion consumers retype through `positive_under_lift_conv`;
   `comparison_neutral_whnf_positive_core`, `nonrecord_constructor_whnf_positive_type_core`
   and `constructor_whnf_relevance_core` are the `is_up A = false` cores.
   `comparison_proof_form_sort` reads the proof form through a stuck lift
   (the inner sort is a proposition sort and `leq_sort` preserves it).
   `quot_eliminator_stuckb f a` packages the stuck test of the two Quot
   eliminators (`quot_mk_spineb` for `Quot.lift`, `quot_mk_principal_spineb`
   for `Quot.ind`, matching `dn_whne_quot_lift_stuck`/`dn_whne_quot_ind_stuck`);
   the prior working copy tested `quot_mk_spineb` for both. The term and
   constructor shape lemmas and `certified_neutral_whne_bridge` cover
   `dn_normal_up` (never whne) and `dn_normal_at_up` (inherits from the
   inner reading). `PCUICNormalComparisonEquivalence.v`'s
   `certify_computational_projection_step` takes `hNorm`.

22. (2026-11-03) Internal restatements made in `PCUICNormalComparisonSteps.v`
   while rebuilding it with lifts (none changes an exported theorem):
   `normal_whnf_canonical_type_sort` returns a sort `R` with
   `deep_type_whnf Σ Γ t n R` and a retyping `typing u A -> typing u (tSort R)`
   (the stored sort may be lifted); `cofix_whnf_inductive_type` and
   `constructor_whnf_inductive_type` conclude a typing at some `tInd` (through
   lifts) rather than the stored type being that inductive;
   `cofix_whnf_positive_type` (needs `Sort.is_sprop s = false`) and
   `cofix_positive_reduct` return a positive type `A0` the term is typed at;
   `prim_nf_certificate` and `prim_positive_reduct` (in
   `PCUICNormalComparisonInduction.v`) return the primitive's own type with its
   whnf certificate at that type; `proof_form_type_irrelevant` concludes
   `is_irrelevant typing Σ Γ A` (the lifted stored type is still irrelevant);
   `positive_cofix_whnf_form` takes `normalizes` and `injective`; and
   `normalizes : DeepNormalizationIn Σ` is threaded through every step that
   calls these (`/tmp/claude-1004/liftscripts/thread_normalizes.py` did the
   threading to a fixpoint).

24. (2026-11-04) Safechecker port, first files. Internal restatements:
   `compare_normalizations_sound` (`PCUICSafeConversion.v`) takes `hNorm`,
   now a section variable next to `hInj`/`hHeads`, because
   `comp_deep_normal_comparison_sound` does;
   `prod_components_conversion_inverse` (`PCUICConversionCongruence.v`)
   returns, for the codomains, the `Chain Σ (Γ,, vass na sA A) B B'` that
   `type_ctor_inj_product_injective` gives instead of a conversion at
   `tSort sB` (with lifts the codomains need only agree up to `tUp`); the
   `Congruence` section takes `hNorm` (used by `proj_iota_reduct`, through
   `computation_step_sound`, and by the two case-branch lemmas that now call
   `typing_ind_types_comparison` where they called the deleted
   `chain_comparison_at_sort`). `typed_constructor_arguments` gains the
   Raise/Lower cases. Exhaustive matches: the nested positivity marker
   restoration, renaming and saturation, and the fixpoint shape abstraction,
   keep `tUp` around the processed argument; reduction metadata and the
   skeleton check of the fixpoint shape look through it (the skeleton
   erases it).

25. (2026-11-04) STOP, open-statement question: positivity transport is false
   when `annotation_skeleton` erases `tUp` (note 8). The safechecker transports
   positivity across terms with equal skeletons
   (`skeleton_step_simulation`, `skeleton_reduction_simulation` in
   `PCUICPositivitySkeleton.v`, and `positive_argument_annotation_transport`
   and its nested versions in `PCUICPositivityAnnotations.v`,
   `PCUICNestedPositivityAnnotations.v`, ...). Counterexamples: `t = tApp na sA
   sB A B (tLambda ...) a` steps by `pos_beta`, while `t' = tUp s s' t` has the
   same skeleton and no `positivity_step`; `t = tInd I u []` is positive by
   `pos_arg_concl`/`pos_concl`, while `tUp s s' (tInd I u [])` matches no
   positivity rule. Ways out, each touching shared statements:
   (a) the skeleton keeps lifts, `tUp s s' A => tUp s s' (annotation_skeleton
   A)`: this changes the assumed `GuardFixCofixCorrect.guard_term_reannotation_condition`
   (weaker: fewer pairs related) and makes the Template positivity restorations
   (built from `trans`, so lift free) differ in skeleton from a PCUIC source
   with lifts, so the Template positivity completeness proofs need a directional
   simulation (PCUIC source with lifts, lift-free restoration);
   (b) positivity reduction strips lifts (`pos_up : positivity_step Γ (tUp s s' A) A`)
   and the simulation becomes step to reduction: this changes the production
   positivity instance (the declarations accepted) and breaks
   `positivity_step_computational` (`PCUICPositivityTypedReduction.v`), since
   `tUp s s' A ~> A` is not a `whred1` step unless `s = s'`;
   (c) a positivity-only skeleton in the safechecker keeping lifts, with the
   guard skeleton unchanged: same Template consequence as (a), no open
   statement changed. RULED (2026-11-04): option (c). A positivity-only
   skeleton inside the safechecker keeps lifts; `annotation_skeleton` and
   `guard_term_reannotation_condition` stay unchanged; positivity reduction
   gains no lift step; the one-directional simulation (PCUIC source with
   lifts, lift-free restoration) needed by the Template positivity completeness
   proofs is to be proved. SUPERSEDED (2026-11-04) by ruling 27 (a): the
   positivity-only skeleton is retired; `annotation_skeleton` keeps erasing
   `tUp` for both guard and positivity, and positivity now reads through
   lifts (`pos_arg_up`, `anc_up`, `canc_up`, `npa_up`, `cpa_up`). See note 29
   for what the skeleton transports still need.

26. (2026-11-04) STOP, root question: the Template Cumul mode cannot keep both
   Template kernel roots at their present wording.
   (i) Completeness (`check_template_kernel_environment_complete`) is false on
   this branch as soon as a PCUIC declaration uses `type_Up` in an argument
   position, independently of the Cumul mode of the final check: axioms
   `A : Set`, `f : Type@{u} -> Type@{u}` (Set < u), `g := f (tUp Set u A)`.
   `trans` gives `g := f A`, and Template inference checks the argument `A : Set`
   against `Type@{u}` at Conv and rejects; making argument checks Cumul too
   moves the problem to (ii).
   (ii) Soundness with an exact readback (`trans_global_env Σ = Some checked`)
   conflicts with completeness once a codomain is compared at Cumul:
   `h : nat -> nat -> Set := fun y x => F x` and `d : nat -> Type := h 0` is
   accepted at Cumul (`nat -> Set <= nat -> Type`), but `tUp` applies only to
   codes, so every PCUIC elaboration of `d` eta-expands,
   `fun x => tUp Set Type (h 0 x)`, whose `trans` is not `h 0`; the checker
   must also return `h 0` unchanged for completeness, so a readback
   up to lift erasure and eta (the `adapt_up`/`adapt_eta` plan of the Template
   design note) is a restatement of the soundness root. Not done; awaiting a
   decision.
   RULED (2026-11-04), user's wording: "the checker infers the principal type
   (in infer mode) but checks up to cumulativity". Inference keeps computing
   principal types of the erasure. Every check of a term against an expected
   type (application arguments, `direct_check` for declarations, let bodies,
   branch and return checks, constructor arguments) compares at Cumul, with
   `pb` threaded through the comparison functions and requests; at Cumul only
   sorts (`leq_sort`) and products (domain Conv, codomain pb) differ, all else
   Conv; pure conversion checks stay Conv. The soundness root
   `check_template_kernel_environment_sound` is restated to read the checked
   environment back up to lift erasure and eta (the PCUIC environment has
   `tUp` coercions where checking used Cumul, and its `trans` agrees with the
   input up to that relation, defined once). Completeness then holds again
   (counterexample (i) is accepted). Tests to add: `d_simple : Type := nat`
   and `d : nat -> Type := h 0`. `isconv_template_split_total` and
   `isconv_template_iff` keep their Conv wording, with Cumul versions if
   natural. Implementation pending.

27. (2026-11-04) STOP, rule question, found while starting ruling 25 (c):
   with positivity blind to lifts (no positivity rule or step for `tUp`),
   ruling 26's restated soundness root is false. Counterexample (Set < u,
   `list` monomorphic, `list : Type@{u} -> Type@{u}`):
   `Alias : Type@{u} -> Set := fun _ => nat` and
   `Inductive T : Type@{u} := mk : list (Alias T) -> T`.
   The Template checker accepts: the argument `Alias T : Set` is checked
   against `Type@{u}` at Cumul, and nested positivity runs on the lift-free
   source, where `list`'s constructor argument becomes `Alias T`, which
   `cpa_reduction` (delta, beta) brings to `nat`, closed by `cpa_closed`.
   Every PCUIC elaboration must type the argument of `list` at exactly
   `Type@{u}`, so (its erasure being `Alias T`) it is `tUp Set u (Alias T)`
   up to further lifts. The production criterion
   (`comparison_positivity_criterion`, `common/theories/EnvironmentTyping.v`)
   then meets `tUp Set u (Alias T)` as a constructor argument of the
   abstracted `list`: `T` occurs, so `cpa_closed` fails; `cpa_recursive`,
   `cpa_head`, `cpa_nested` need `tInd`; `cpa_product`/`cpa_let` need other
   heads; `cpa_reduction` needs a `positivity_step`, and none applies to or
   under `tUp`. So no elaboration is well formed and the restated root fails.
   Ways out, each a rule change in the positivity specification:
   (a) a positivity rule `cpa_up`/`cpc_up` reading through a lift
   (`comparison_positive_argument Γ A -> comparison_positive_argument Γ (tUp s s' A)`,
   and the container analogue); (b) a positivity step `pos_up : tUp s s' A ~> A`
   (note 25 (b): changes `positivity_step_computational`, since this is not
   a `whred1` step unless `s = s'`); (c) a positivity congruence under `tUp`
   (`A ~> A'` gives `tUp s s' A ~> tUp s s' A'`, a `whred1` step) together
   with (a). With (a) or (b), the erasing `annotation_skeleton` again
   suffices for positivity transport in the PCUIC files (note 25's
   counterexamples disappear: `tUp (tInd I u [])` is positive through the
   lift), so ruling 25 (c) would not be needed.
   A second finding, independent of the counterexample: the Template
   representative users (`nested_typed_restorations_reduction`,
   `TemplateNestedPositivityOpeningRestoration.v` ~395, and the accessibility
   transport `nested_represented_source_accessible`,
   `TemplateNestedPositivityRepresentativeInvariant.v` ~105) simulate steps of
   the lift-free restoration by steps of a typed representative with lifts,
   the opposite of the direction assumed in ruling 25. The representative can
   be stuck where the restoration steps (`tUp s s' (tConst c u)` against
   `tConst c u` by delta), so these need a typed simulation by `whred1`
   (which reduces under `tUp`) and an accessibility argument for that larger
   relation, unless (b) or (c) is chosen.
   RULED (2026-11-04): option (a), applied. In `common/theories/EnvironmentTyping.v`
   each positivity judgment where a lift can occur gained a rule reading
   through it, as its last constructor: `pos_arg_up` (direct arguments),
   `anc_up` and `canc_up` (abstracted nested constructors; `canc_up` keeps the
   `nested_comparison_nonproof` premise of the other structural rules),
   `npa_up` and `cpa_up` (nested and production arguments). The container and
   outer constructor walks only see `it_mkProd` shapes, where a lift never
   occurs, so `cpc_up` and outer rules were not added. The common `Term`
   signature gained `tUp`, instantiated only by PCUIC; Template is unaffected.
   The open statements are generic over `PositivityCriterion` and
   `annotation_skeleton` is unchanged, so no open statement changed wording,
   `GuardFixCofixCorrect` included. The counterexample above is now accepted:
   `cpa_up` peels `tUp Set u`, then `cpa_reduction` and `cpa_closed` apply to
   `Alias T` as in the Template source. Ruling 25 (c) is retired. The
   decision procedure decides the new rules by recursing into the lifted code.


29. (2026-11-04) Finding, after ruling 27 (a): the symmetric skeleton
   simulation `skeleton_step_simulation`
   (`safechecker/theories/PCUICPositivitySkeleton.v` ~409) and the
   accessibility transports built on it (`nested_type_accessibility_skeleton`,
   `PCUICNestedPositivityTypeRestoration.v`, and the source analogue) stay
   false with the erasing skeleton, also for well typed terms: `tConst c u`
   (with a body, typed at `Type@{s}`) and `tUp s s' (tConst c u)` have equal
   skeletons, the first steps by delta and the second has no
   `positivity_step` (no rule at or under `tUp`). Ruling 27 (a) repairs the
   positivity transports (a lift is peeled by `cpa_up`), but not a step by
   step simulation. A second, ill typed, shape: `tApp (tLambda ..) a` steps by
   beta while `tApp (tUp s s' (tLambda ..)) a` is stuck and not positive.
   Planned internal restatement, no rule change: replace skeleton equality in
   the simulation by a directed relation "t' is t with lifts removed"
   (`lift_erasure`), for which steps of the side with more lifts are simulated
   by the side with fewer, untyped (lifts block steps, and substitution
   preserves the relation); the opposite direction is used only inside
   positivity transports, where `cpa_up`/`npa_up` peel lifts and steps occur
   at eliminator heads, never lifted in typed terms, so that direction takes
   typing of the lifted side. Callers to adapt: see the users of
   `skeleton_step_simulation`/`skeleton_reduction_simulation` and of the
   annotation transports (14 safechecker files).
   RULED (2026-11-04): directed `lift_erasure`, untyped where the side with
   more lifts steps, typing of the lifted side allowed in the other
   direction. NOT YET APPLIED, STOP found while starting: the accessibility
   transports `nested_type_accessibility_skeleton` and
   `nested_source_accessibility_skeleton` are used (e.g.
   `TemplateNestedPositivityOpeningRestoration.v` 160, 325, 351, 384,
   `TemplateNestedPositivityRepresentativeInvariant.v` 102, 113,
   `TemplateNestedPositivityRestorationNormalization.v` 157 to 204) to go
   from `Acc` of the typed representative WITH lifts to `Acc` of the
   restored term with fewer lifts. That needs steps of the side with fewer
   lifts simulated by the lifted side, and typing does not suffice: for
   `tConst c u` (with a body, typed at `Type@{s}`) against the typed
   representative `tUp s s' (tConst c u)`, the first steps by delta and the
   second has no `nested_type_descent` edge at all. A way out with no
   specification change: give the internal descent relations
   (`nested_type_descent`, `PCUICNestedPositivityTypeNormalization.v` 23;
   `nested_source_descent`, `TemplateNestedPositivityNormalization.v` 25) an
   edge `(Γ, A) < (Γ, tUp s s' A)`, which the decision procedure for
   `cpa_up`/`npa_up` needs as its recursion measure anyway, reprove the
   typed accessibility theorems (`nested_sorted_type_accessible`,
   `nested_typed_prop_source_accessible`, by deep normal derivations) with
   the `nfUp` case, and transport `Acc` by a simulation that peels the
   lifted side's outer lifts before matching a step (head lifts are
   excluded by typing). RULED: approved (edges `ntd_up`, `nsd_up` and the
   typed Acc transports); implementation in progress.

**Note 28 (internal restatements, WIP).** Two types of one term are related only by a Chain, so the deleted `chain_comparison_at_sort` is replaced by `chain_conversion_at_sort` (pcuic `Conversion/PCUICNormalComparisonInduction.v`, end of section `ComparisonInduction`): a Chain between two types typed at equal sorts gives their conversion, from `el_comparison_below_of_type`, `el_eqb_strict_at_sort` and soundness, under `DeclarativeComparisonInjectivity`. In `PCUICSafeConversionView.v`: `origin_assigned_type_conversion` takes the equality of the two sorts; `origin_function_components` takes `annots sortsA sortsB` and derives that equality through the product sorts; the inductive-type sites use `typing_ind_types_comparison` / `chain_ind_collapse`; the product codomain comparisons use the new `prod_codomains_conversion_inverse`, which needs the equality of BOTH the domain sorts and the codomain sorts (`sortsB`). An earlier version of this note said equal domain sorts suffice; that is false: with `sA = Type3`, `sB = Type1`, `s' = Type3`, `conv_up_Prod` and `conv_up_refl` make `tUp Type3 Type3 (tProd x:A. B)` (codomain at Type1 lifted) convertible to a product whose codomain is stored at Type3, so two convertible products can carry different codomain sorts and their codomains are only related by a Chain; `hNorm` moved before `shallow_step_sound`. Native typing reification and positivity tests gained the `type_Up/Raise/Lower` and six convSpec0 lift constructors.
**Note 30 (spine application codomains, RULED (d), in progress).** pcuic `dna_app` relates two neutral applications whose codomain sorts `sb`, `sb'` agree only in relevance, with codomains related by a Chain. The retained recursive spine of the conversion view issued its codomain request at `tSort sb` and returned no answer when `sb` and `sb'` differ, which breaks the totality behind `isconv_template_split_total`. Counterexample: Γ = [P : Type0; n : nat; x : P], `F` a fixpoint stuck on `n`, `t = tApp _ Type0 Type0 P P (F n) x` and `u = tApp _ Type0 Type1 P (tUp Type0 Type1 P) (F n) x`, both typed at `tUp Type0 Type1 P`; they are convertible, yet the spine refused to compare them. Ruling (a): when the codomain sorts agree in relevance but differ, the codomain request compares `tUp sb sup B` with `tUp sb' sup B'` at `tSort sup`, `sup = Sort.sup sb sb'`; soundness returns to a Chain through `chain_raise`/`chain_lower`, refutation goes through `chain_conversion_at_sort` on the lifted pair, and the request is ranked by a certificate for the lifted problem built from the spine's codomain certificate (`dn_type_up` / `dn_up_prod`). The fallback to the general comparator is not approved; if the measure cannot be made to decrease, the work stops for a new ruling.

Obstacle. The retained order is `comparison_certificate_lt`, plain constructor count (`PCUICCertifiedComparisonOrder.v` 25, 124). A certificate for `tUp sb sup B` must wrap every reduction step of `B` in `dn_step_up` (and push through products with `dn_up_prod`), so it has about `k + m` nodes when `B`'s codomain certificate has `k` nodes and `m` reduction steps, while the spine `dn_neutral_app` has `1 + k + r` nodes, where `r` (head neutral, domain, argument, head type) does not depend on `m`. Counterexample: in the example above, store the left codomain as `B = (fun Y : Type0 => Y) (... ((fun Y : Type0 => Y) P))` with `m` redexes (the head type of `F n` keeps codomain `P`). Then `k = 2m + O(1)`, the lifted certificate has `3m + O(1)` nodes and the spine has `2m + O(1)`, so for large `m` the lifted request is larger than its parent. Possible ways forward, each needing a ruling: (c) weight the codomain child of `dn_neutral_app` (for example three times) in `certified_derivation_size`, a measure-only change that leaves the rules alone, with a pcuic lemma building the lifted certificate and bounding its size; (d) compare the codomains at their own sorts through a new Chain-producing comparison, recursing on the two codomain certificates directly.

Ruling: (d). The view gains a request comparing the two codomains `B` (at `sb`) and `B'` (at `sb'`) at their own sorts, answering whether they are related up to lifts (a Chain under the left binder). It recurses on the existing codomain certificate, so `comparison_certificate_lt` is unchanged, and the spine uses it when `sb` and `sb'` agree in relevance but differ. Implementation plan: the request weak-head normalizes both sides and strips their outer lifts. It compares two products by binder annotation, equal domain sorts, a strict domain request and a recursive request on the codomains, and two cores by equal core sorts and a strict request at that sort; every other pairing is refuted. Soundness builds the Chain by raising, `conv_up_Prod`, `conv_Prod` at the join and lowering, as in pcuic `PCUICComputationalNormalComparison.v`. Refutation goes through the Chain inversions of `PCUICChainCollapse.v` (`chain_product_collapse`, `chain_product_codomains`, `chain_core_collapse`, `chain_prod_ind_absurd`). The right head is retyped at the left product along the product Chain (`type_chain_with_sortings`), and the application conversion closes with `normal_app_codomain_transport`.


**Note 31 (guard queries inside the codomain chain comparison, RULED (b)).** The chain comparison of note 30 reduces and classifies the two codomain types, and doing so meets singleton guard queries (irrelevant singleton case scrutinees) at positions that the parent request never discovers, because the parent's guard protocol only inspects its own left term, right term and types. Options were: (a) discover these guards in the parent before running the comparison; (b) answer them inside the comparison as recursive sub-requests through the parent's `later`; (c) a guard-free fallback. Ruling: (b), with no totality theorem narrowed. Implementation (`PCUICSafeConversionView.v`, section `ElCompare`): every state of the comparison discovers the guard query of each side (`el_state_guards`, `el_discover`); the guard positions now descend under a stuck lift whose core is not itself a lift (new constructor `rgp_up` of `retained_guard_position`), so the query of a stuck lift core is found by the same search, and `guarded_whnf_head_using` now answers the stuck lift whnf forms, answers it by the current guards or else by `later`, and caches the answer (`cached_guard_attempt`). The bound holds: a type certificate of a side bounds the guard queries at its positions (`el_type_guard_bound`, from `retained_singleton_spine_requests`) (this covers `rgp_up` positions, through the stuck lift whnf certificates), and every state lies strictly below the parent forest (`el_below`), so each guard query is strictly below the parent (`el_guard_lower`).

**Note 32 (origin sorts up to relevance, chained extensions and the stuck-lift peel, RULED (i), (p1), (f1+peel); in progress).** The origin record of the typed attempt checker (`view_problem_origin`, `PCUICSafeConversionView.v`) stored the right value's own type and sort and required that sort to EQUAL the request's sort. Once codomains are compared up to lifts (notes 30, 31) that equality fails at legitimate requests: the right value may be typed at a lift of the request type. Rulings: (i) the field `origin_sorts` now only states relevance agreement, `relevance_of_sort p.(problem_sort) = relevance_of_sort origin_sort`; its one consumer is replaced by `origin_assigned_type_chain`, a Chain from the request type to the own type (typing uniqueness); (p1) the own-argument lookup of the spine is sort-checked (telescope sorts still compare by `normal_sort_eqb`); the neutral, product and function extensions are chained: domains are converted, codomains are related by a Chain and compared up to lifts through `el_compare` (`origin_function_components`, `eta_expansion_chained`, `binder_relevance_agree`). (f1+peel) A stuck own-type lift is peeled: when the own type is `tUp s s' Y` in weak-head normal form, the origin becomes `(Y, s)` (`origin_peel_lift`); the right certificate is read through its `dn_normal_at_up` body, strictly smaller (`retained_lift_peel_residual`, `origin_peel_lift_lower`). Counterexample motivating the peel: `t, u : Π(x:Type1). nat` with `u` stored at `Π(x:Type1). tUp Set Type1 nat`; without the peel the function path compares the codomains `nat` and `tUp Set Type1 nat`, whose constructor heads disagree although the values are convertible. Decision taken here (reviewer please check): the same peel is applied to the common type (`origin_peel_common_lift`, `try_origin_peel_common_lift`): when the request type is a stuck `tUp s s' X`, both values are read at `X` at sort `s`, the left certificate decreases through the same residual lemma, and the answer is transported back by `conversion_retype`. Without it the value dispatch had no case for a stuck lift as request type, so its totality (`value_dispatch_not_stopped`) did not hold; with both peels exhausted the two types are lift-free heads (`try_origin_peel_lift_stopped`, `try_origin_peel_common_lift_stopped`), and their head agreement follows from the Chain by `chain_ctor_agree` (`PCUICChainCollapse.v`). No typing, `convSpec0` or positivity rule and no open statement changed.

**Note 33 (guard skeleton reading under lifts, RULED (g1); accepted common-type peel).** The guard checker runs on the annotation skeleton, which erases `tUp`, while `strip_prods` and `def_kn` (`GuardChecker/PCUICFixShape.v`, `PCUICFixShapeSkeleton.v`) do not see through a lift. So `def_kn_skeleton` (`def_kn (skeleton_def d) = def_kn d`) is false: for `rarg = 0` and `dtype = tUp Set Type1 (Π(x:nat). nat)`, `def_kn d = None` but `def_kn (skeleton_def d) = Some nat`. Ruling (g1): no change to `strip_prods`, `def_kn`, the guard checker or any rule; the two lemmas are restated under the hypothesis that the original read succeeds (`strip_prods_skeleton` assumes `strip_prods n t = Some (Δ, T)`, `def_kn_skeleton` and `def_kn_guard_skeleton` assume `def_kn d = Some kn`). No caller needed typing to supply it: `skeleton_accepted_block` now concludes about the skeletons' `def_kn`, and `fix_obligations_lookups` keeps its statement, splitting on whether some definition of the block hides its recursive argument (then `def_shape_lk` fails for it under any lookup, so both obligation lists are `None`). The common-request-type lift peel of note 32 (`origin_peel_common_lift`) is accepted by the user.

**Note 34 (the guard checker reads types through lifts, RULED (h1')).** Positivity accepts a lifted occurrence of the inductive in a constructor argument (`npa_up`), and the annotation skeleton on which the guard is checked erases `tUp`, but the annotated guard checker (`GuardChecker/PCUICFixShape.v`) did not see through a lift. Counterexample: `I (P : Type1)` with one constructor whose argument has type `tUp Type1 Type1 (I P)`. Positivity accepts it through `npa_up`; the annotated checker reads that argument as non-recursive (its type is not headed by `tInd I`), while the skeleton reads it as recursive, so the two runs disagree on the recursive arguments and the skeleton lemmas fail. Ruling (h1'): the guard checker sees through `tUp` exactly as `annotation_skeleton` does. New `strip_up` and `strip_up_s` (the latter also returns the sort under the innermost lift); `strip_prods`, `strip_prods_s`, `proprods`, `relprods`, `decompose_prods`, `def_shape_lk`, `ih_entries_at` and the uniform-prefix check `recarg_prefix_ok` read through lifts. Restatement (K8): `fix_obligations_recargs` and `fix_obligations_kernel_checks` (`PCUICFixShapeInst.v`) now conclude `map strip_up (firstn P args') = firstn P (to_extended_list_k ...)` instead of the equality without `strip_up`. In `PCUICFixShapeSkeletonCheck.v`, `skel_tRel` concludes `strip_up t = tRel n`, `peel_lambdas_skel` assumes the core is not a lift, and the value map `phi` reads a lift applied to arguments as the application of what is under it; this needs the call abstraction to accept further arguments (`branch_call_app`, `find_ih_app`). `fix_guard_premises` keeps its statement, and no obligation typing proof changed (the obligations are a `type_Fix` premise). Consequence for the set model: `setmodel/theories/ModelGlobal.v` (`kernel_fix_checks_ok`, field `fc_recpars`) is restated the same way, with `strip_up` on the parameters; this is sound there because `tUp` is interpreted as the identity. No typing, `convSpec0` or positivity rule and no open statement changed.

**Note 35 (the Template lambda reader is complete as stated; ruling (b) not needed).** The suspected counterexample to `template_lambda_retyping` (`TemplateConversionFoundations.v`) was `A = Type4` (sort `Type5`), `B = nat`, `body = 0`, `C = tUp Type0 Type1 nat`: the claim is that `tLambda na Type5 Type0 A nat 0` has type `tProd na Type5 Type1 A C`, although no lift reaches the codomain sort `Type1` from below `Type5`. It is not a counterexample: raise the lambda's type to `U = sort_of_product Type5 Type1`, push the lift into the codomain (`conv_up_Prod`), compose `tUp Type1 U (tUp Type0 Type1 nat)` back to `tUp Type0 U nat` (`conv_up_up`), pull the outer lift out again and drop the identity lift (`conv_up_refl`), then lower. In general, codomains related by a chain under the binder give products related by a chain whatever the codomain sorts (new `product_codomain_chain`, built from `product_codomain_cstep` and `product_codomain_raise`), and a chain transports typing. So `template_lambda_retyping` keeps its statement and is reproved this way; `template_split_reader_complete` and its consumers are not restated. Finding while compiling: the forward half of `template_products_conversion_iff` was false with lifts. `tProd na Type5 Type0 Type4 nat` and `tProd na Type5 Type1 Type4 (tUp Type0 Type1 nat)` are convertible at `Type5` (identity lift `tUp Type5 Type5`, `conv_up_Prod`, `conv_up_up`), while `nat` and `tUp Type0 Type1 nat` are not convertible (their types `Set` and `Type1` differ). The internal theorem is split into `template_products_conversion_parts` (conversion gives the domain conversion and a Chain of codomains, as `type_ctor_inj_product_injective` does) and `template_products_conversion_of_parts` (the unchanged converse). The Template split comparison of products (`template_split_type_products_agreement`, `TemplateConversionSplitNeutrals.v`) compares the erased codomains, which agree in this example; its codomain child must be stated up to lifts, as in ruling 26. Also `trans_telescope_binder`/`trans_fix_relevance` hold only in the direction where the PCUIC `telescope_binder` finds a binder, since `trans` erases a lift that stops the PCUIC reading; for typed fixpoints this is the case (`fix_argument_binder`). No typing, `convSpec0` or positivity rule and no open statement changed.

**Note 36 (the Template heterogeneous simulation is false with lifts; open).** `template_heterogeneous_conversion Σ Γ t u` (`TemplateConversionSimulations.v`) asks that `t : A` and `u : B` give `t ≡ u : A` for ANY types `A`, `B`. With lifts the base case `template_erasure_structural_coherence` (`trans t = trans u` gives heterogeneous conversion) is false: `t = tUp Set Type1 nat : Type1` and `u = nat : Set` erase to the same term, and `nat` has no type convertible to `Type1` (`type_Raise` lifts the type of a term, never a type to a larger sort), so `t ≡ u : Type1` is not derivable. The roots are not refuted by this: `isconv_template_split_total` compares two terms of the SAME type `A`, and lift towers of one code at one type agree by `conv_up_up`, `conv_up_refl` and `conv_up_Prod` (for example `tUp Type1 Type2 (tUp Set Type1 nat)` and `tUp Set Type2 nat`, or `tUp Set Type1 (tProd Set Set unit nat)` and `tProd Set Type1 unit (tUp Set Type1 nat)`). The repair is internal but large: restate the heterogeneous relation with a hypothesis relating the two types (a `Chain A B`, which excludes the example above), strengthen it for neutral terms to also produce a Chain of their types (needed for application heads, whose node annotations `trans` erases), and prove a lift coherence lemma: well typed terms with equal erasure at Chain-related types are convertible, by pushing lifts outward and merging towers (`conv_up_Prod`, `conv_up_up`, `conv_up_refl`). No typing, `convSpec0` or positivity rule and no open statement changes for this. Already done on the way: the lambda congruence (`template_lambda_heterogeneous_conversion`) no longer needs the codomain caches to convert; it compares the left lambda by `conv_η_fun` (both sides beta reduce) with a lambda carrying the right body and right codomain, which is related to the right lambda by `conv_Lambda`, and is retyped through `product_codomain_chain`.

**Note 37 (the lift coherence lemma and the Template roots are false: lifts in case motives; ruling (d) refuted; RULED (a) with an audit of the erased annotations, see the end of this note).** Take `Σ` declaring `nat`, `Γ = [x : nat]`, and two matches on `x` that differ only in their predicate: `t = tCase ci p x [0; 0]` with `p.(psort) = Type1` and `p.(preturn) = tUp Set Type1 nat`, and `u = tCase ci p' x [0; 0]` with `p'.(psort) = Set` and `p'.(preturn) = nat` (no parameters, no indices, branch bodies typed by `type_Raise` on the `t` side). Both are typed by `type_Case` (`nat` eliminates into any sort): `t : tUp Set Type1 nat` and `u : nat`, hence also `u : tUp Set Type1 nat` by `type_Raise`. `trans` drops `psort` and the lift, so `trans t = trans u`. (1) The lift coherence lemma of note 36 fails on this pair: `t` and `u` are well typed at the Chain related types `tUp Set Type1 nat` and `nat`, with equal erasure, but they are not convertible. Indeed `t ≡ u : tUp Set Type1 nat` would give `t ≡ u : nat` by `conv_Lower`; `nat` is a `declarative_positive_type` (`dpt_ind`), both sides are neutral matches, so the open assumption `DeclarativeNeutralInjectivity` yields `dna_case`, whose premise `compare_sort Σ Conv p.(psort) p'.(psort)` is `Type1 = Set`, false in any consistent `Σ`. (2) The root `isconv_template_split_total` is refuted under its own assumptions: the split checker only sees `trans_local Γ`, `trans A`, `s`, `trans t`, `trans u`, so on `(t, u)` at `A = tUp Set Type1 nat` it returns the same answer as on `(t, t)`, which is `true` since `t ≡ t`; the theorem then claims `t ≡ u : A`, contradicting (1). The same applies to `isconv_template_split_total_iff`, `isconv_template_iff` and the kernel environment soundness/completeness that rest on them. The same mechanism is expected for every erased sort annotation compared by a congruence rule, for example a fixpoint's `dsort` with return type `tUp Set Type1 nat` against `nat` (`conv_Fix` compares `dsort`); this second instance is not checked. Possible rulings: (a) add a `convSpec0` rule moving a lift out of a case motive (a match at `psort = s'` with return `tUp s s' R` is convertible, at the lifted type, to the match at `psort = s` with return `R`), and similarly for fixpoint types, mirroring `conv_up_Prod`; (b) keep lifts visible to the Template checker (do not erase `tUp`, or erase it to a Template term the checker compares), which changes `trans` and the Template side; (c) restrict the roots to inputs without lifts in erased sort positions. Work on note 36 stopped here; no Template file was changed for it beyond the WIP commit `16677daff`. Ruling (c) was proposed (restrict the roots to "lift canonical" inputs: no `tUp` at the top of positions whose sort `trans` erases, that is case `preturn`, fixpoint `dtype`, product, lambda and let type annotations, and application/lambda codomain annotations; lifts allowed at checking positions such as arguments, branch and constant bodies). It does not work, because no predicate on the inputs is closed under beta: `t = (fun A : Type1 => forall x : A, Set) (tUp Set Type1 nat)` and `u = (fun A : Set => forall x : A, Set) nat` are both lift canonical (the only lift is an argument coercion, and every elaboration of the Template term `(fun A : Type1 => forall x : A, Set) nat` needs one there), both have type `Type1`, and they beta reduce to `forall x : tUp Set Type1 nat, Set` and `forall x : nat, Set`, whose erasures are identical but which are not convertible (domain conversion by `DeepTypeCtorInjStatement` would relate `tUp Set Type1 nat : Type1` to `nat : Set`). A checker that reduces erasures and compares them answers `true` on `(trans t, trans u)`, so the root fails on lift canonical inputs; a predicate rejecting `t` rejects every elaboration of a valid Template definition `d : Type1 := (fun A : Type1 => forall x : A, Set) nat`, so kernel completeness would lose its meaning. RULED (d): the Template checker is sound up to elaboration. Soundness of `isconv_template_split_total` / `_iff`, `isconv_template_iff` and of the kernel conversion contract (`direct_model_conversion_total`) becomes existential: an answer `true` on the erasures gives PCUIC terms `t'`, `u'`, `A'`, well typed in the given context, with `trans t' = trans t`, `trans u' = trans u`, `trans A' = trans A` and `t' ≡ u' : A'`. Completeness keeps its form (`t ≡ u : A` gives the answer `true`), so the answer `false` means that the given `t` and `u` are not convertible. Kernel soundness reads the environment back up to lift erasure and eta, as in ruling 26. Why completeness survives: every lift rule (`conv_Raise`, `conv_Lower`, `conv_Up`, `conv_up_refl`, `conv_up_up`, `conv_up_Prod`) and every erased sort annotation compared by a congruence (`psort`, `dsort`, application and binder sorts) erases to reflexivity; `leq_sort` preserves relevance (`Universes.v`, the lemma after `isSortRel`), so the irrelevance decisions of the Template checker, which only sees `s` and Template inferred sorts, agree with PCUIC; and the refutation side of the simulation only uses injectivity of a given conversion, whose premises are transported along Chains by `conv_Raise` and `conv_Lower`. Why soundness must be existential: the case motive example (`t` and `u` above) and the beta example are pairs with Template convertible erasures and no conversion between the given terms. Planned shape of the proof: the soundness side of each simulation lemma is anchored on the left origin and builds the right elaboration, that is, an answer `true` on a subproblem with origins `t : A` and `u : B` gives `u'` with `trans u' = trans u`, `Γ ⊢ u' : A` and `t ≡ u' : A`; congruences rebuild `u'` with the left annotations (application, binder and case annotations are erased, so this keeps the erasure), and the reduction steps of the checker need a lift variant expansion lemma (not yet proved): if `u` reduces to `u1` and `u1'` is well typed at `A` with `trans u1' = trans u1`, then some `u'` well typed at `A` with `trans u' = trans u` is convertible to `u1'` at `A`. For a beta redex `(fun x : T => e) v` this chooses a lift minimal `v'` and puts in `e'` the lifts that each occurrence of `v` carries in `u1'` (for example `e = forall y : x, forall z : x, Set`, `v = nat`, `u1' = forall y : tUp Set Type1 nat, forall z : nat, Set` give `e' = forall y : tUp Set Type1 x, forall z : x, Set`, `v' = nat`); it rests on lift minimal elaborations of arguments and on the agreement of lift towers on one code at one type. Left reductions use the same lemma through symmetry of conversion. The existential root then takes `A' := A`. Ruling (d) fails as well (found while checking the expansion lemma; work stopped, open again): the existential soundness statement itself is false. Take Σ declaring `nat`, the empty context, `A = Type2` (sort `Type3`), `T = tUp Type1 Type2 t` with `t = (fun X : Type1 => forall q : X -> nat, Set) (forall a : nat, Set)`, and `U = (fun B : Type2 => forall q : (forall a : B, Set) -> nat, Set) (tUp Set Type2 nat)`. Both are typed at `Type2`, and both erasures beta reduce to the same Template term `forall q : (forall a : nat, Set) -> nat, Set`, so a checker that reduces and compares answers `true`. Any elaborations `T'`, `U'` (at any `A'` erasing to `Type2`) reduce to products whose `q` domains are, after pushing lifts into codomains with `conv_up_Prod`, `forall a : D, _` with `D` of sort at most `Type1` (the argument of `X : Type1` is a product of sort `Type1`, and lifts never enter a domain) and `forall a : E, _` with `E` a lift tower over `nat` of sort at least `Type2` (`B : Type2` and occurrences of `B` can only be raised). Product injectivity (`DeepTypeCtorInjStatement`, whose `conv_Prod` premise compares the domain sorts with `Conv`) would require these domain sorts to be equal, so no elaborations are convertible. The beta example of ruling (c) is the special case where one side can still be raised; here a binder annotation (`X : Type1`) caps one side and another (`B : Type2`) floors the other. Completeness under (d) is not refuted. What remains: Template conversion of erasures identifies product domains at different sorts, which PCUIC does not; a fix is either (a) a `convSpec0` rule letting a lift cross a product domain (incompatible with the `Conv` domain sort comparison that `DeepTypeCtorInjStatement` returns), or (b) erasing lifts to Template data that the checker compares. Ruling (a) (following Assaf, "A Calculus of Constructions with Explicit Subtyping", TYPES 2014, section on reflecting equality) adds `conv_up_dom`: `tProd na s1' s2 (tUp s1 s1' A) B` is convertible with `tUp (sort_of_product s1 s2) (sort_of_product s1' s2) (tProd na s1 s2 A B)` at `tSort (sort_of_product s1' s2)`, with premises `A : s1`, `B : s2` under both binders, `wf_sort s1'`, `wf_sort (sort_of_product s1' s2)`, `s1 <= s1'`. The rule is typable (`conv_boundary_up_dom`) and pcuic builds with it (commit `741eb4fc9`). Finding: the rule refutes the open assumption `DeclarativeNeutralInjectivity` through `dna_app`, which is a further open statement change beyond the approved `dtca_Prod` one. Take `Γ = [f : tProd x Set Type1 nat Set]`, `u = tApp x Set Type1 nat Set f 0` and `t = tApp x Type1 Type1 (tUp Set Type1 nat) Set f 0`. `t` is typed because `f` gets the product `tProd x Type1 Type1 (tUp Set Type1 nat) Set` through `conv_up_dom` and `conv_up_refl`, and `0 : tUp Set Type1 nat` by `type_Raise`. Then `t` is convertible with `u` at `Set`: eta gives `f` convertible with `g = fun x : nat => tApp x Set Type1 nat Set f x` at the source product, `conv_Conv` moves this to the lifted product, `conv_App` at the node of `t` replaces `f` by `g`, and `conv_beta` (whose lambda only needs the node's product as a type, the body typed under `x : tUp Set Type1 nat` by `type_Lower`) reduces to `u`. Both are opaque heads at the positive type `Set`, so `DeclarativeNeutralInjectivity` yields `dna_app`, which demands `compare_sort Conv Type1 Set`. A consistent version needs `dna_app` (and the algorithmic application comparators) to compare stored domains up to lifts (relevance plus a `Chain`), as codomains already are; `dtca_Prod` needs the same. RULED: `dna_app` compares the stored domains up to lifts (domain sorts by relevance, a `Chain` between the domains), as it compares codomains; `dtca_Prod` likewise; the algorithmic application and lambda comparators and the normal form comparators relax their domain fields the same way where completeness needs it. No further conversion rule change.

RULED (a), with a full audit of the erased annotations (2026-11-05). The case motive counterexample above refutes `isconv_template_split_total` (and with it `isconv_template_split_iff`, `isconv_template_iff` and the kernel environment soundness and completeness) in the tree before this ruling. The fixpoint analogue, now checked, does too: in `Γ = [x : nat]` take the block `F` with one definition of type `tProd n Set Set nat nat` at `dsort = Set` and body `b` (a match on the argument), and the block `F'` that differs only in its type `tProd n Set Type1 nat (tUp Set Type1 nat)` at `dsort = Type1`; the same `b` is a body of both (raise and `conv_up_Prod` on one side, lowering the recursive variable on the other). `tApp n Set Type1 nat (tUp Set Type1 nat) (tFix F' 0) x` and `tApp n Set Set nat nat (tFix F 0) x` have the same erasure, both have type `tUp Set Type1 nat`, both are opaque heads, and `dna_fix` (through `conv_mfixpoint`) demands `compare_sort Conv Type1 Set`.

Audit. For each position that `trans` drops, or that the Template checker otherwise cannot see, either an existing equation makes two well typed terms that differ only there convertible at a common type (i), or a rule is added (ii).

| Position | Status |
| --- | --- |
| `tUp s s' A` itself | (i) `conv_Raise`, `conv_Lower`, `conv_up_refl` (equal sorts), `conv_up_up` (towers). `s` is the sort of `A` and `s'` the sort of the common type, so both are determined up to `Conv`. |
| `tProd` sorts `sA`, `sB` | (i) Determined up to `Conv` by the sorts of `A` and `B` (`chain_sorts_collapse`). A lift in the domain moves out by `conv_up_dom`; a lift in the codomain by `conv_up_Prod`. |
| `tLambda` sorts and codomain `B` | (i) The sorts are determined as for products. A lambda differing in `B` or in a lifted domain is related by `conv_η_fun` at the lifted product and the relaxed `conv_beta` (the lambda only needs the node's product as a type). |
| `tLetIn` sort `sB` and body type `T` | (i) `conv_zeta` removes the node; no neutral or normal form contains a let. |
| `tApp` annotations `na sA sB A B` | (i) Beta for a lambda head; for a neutral head, `dna_app` compares the domain sorts by relevance and the domains and codomains by a `Chain` (approved ruling). |
| `tCase` `psort` and lifts in `preturn` | (ii) `conv_case_up`, below. `dna_case` and the normal form case comparator compare `psort` by relevance and the two returns by a `Chain`. |
| `tCase` `pcontext` and branch `bcontext` types and sorts | (i) Fixed by `conv_pctx` and `brs_ty` (`eq_context_upto_names` against the declaration), so they do not vary. |
| `tCase` `pparams`, `pindices`, `puinst` | Not erased (`pparams`, `pinvert`, `puinst`). Lifts inside are reached by the congruences. |
| `tProj` instance `u`, parameters, sort `s` | (i) The scrutinee's type `tInd p u args` is determined up to a `Chain` by its typing, and `chain_ind_collapse` gives equal instances and convertible parameters; `s` is `Conv` to `proj_sort@[u]` by `type_Proj`. `conv_Proj` relates the two nodes. |
| `tFix`, `tCoFix` `dsort` and lifts in `dtype` | (ii) `conv_fix_up`, `conv_cofix_up`, below. A lift at the root of `dtype` is not typable for a fixpoint (`wf_fixpoint` decomposes `dtype` and needs a product at the recursive argument) and changes the conclusion of a cofixpoint, so the rule compares the types by conversion instead of storing the lift. `dna_fix`, `dna_cofix` and the normal form comparators compare `dsort` by relevance and the types by a `Chain`. The guard is invariant under the change (`guard_term_reannotation`: `annotation_skeleton` erases `tUp` and sorts). |
| `tInd`, `tConstruct` instances and arguments | Not erased. An argument at a sort typed position can only carry a root lift between equal sorts (`conv_up_refl`), since the telescope fixes its sort. |
| primitive array type | Not erased except for lifts inside, which the array type's fixed sort `array_universe` limits to `conv_up_refl`. |
| context declaration sorts (`trans_decl`) | (i) Determined by the declared type; the roots share `Γ`. |

New rules (Assaf style, each with typing premises for both sides, so that `conv_boundary` holds; lifts are the identity in the set model, so both sides of each rule denote the same function):

- `conv_case_up`: for `p'` equal to `p` except `psort p' = s'` and `preturn p' = tUp (psort p) s' (preturn p)` (`lift_predicate p s'`), with `leq_sort (psort p) s'`, `wf_sort s'`, and both matches typed at a common type `T`, `tCase ci p' c brs` is convertible with `tCase ci p c brs` at `T`. The branches are the same terms.
- `conv_fix_up` (and `conv_cofix_up`): two blocks where for every definition the bodies, recursive arguments and names are equal, `leq_sort (dsort d) (dsort d')`, and `dtype d'` is convertible with `tUp (dsort d) (dsort d') (dtype d)` at `tSort (dsort d')` (`conv_mfixpoint_up`); if `tFix mfix' idx` and `tFix mfix idx` are typed at a common type `T`, they are convertible at `T`. The common type premise replaces the typing premises of `conv_Fix`: guardedness transfers by `guard_term_reannotation_condition`, since the two blocks have the same annotation skeleton.

Status (2026-11-05). The three rules are in `convSpec0` and pcuic compiles with them (induction principles, `CumulSize`, `OnFreeVarsSpec`, weakening, completion, renaming, instantiation, context conversion, universe substitution, substitution congruence). Still open, in this order: (1) `DeclarativeNeutralInjectivity` is false with the new rules until `dna_case` compares `psort` by relevance and the two returns by a `Chain` under the predicate context (dropping the return component of `conv_predicate`), and `dna_fix`, `dna_cofix` compare `dsort` by relevance and `dtype` by a `Chain`; (2) `normal_form_eqb` must compare the `nfCase` sort by relevance, the return and the branch and test types by `el_gen` at the two predicate sorts, and the `nfMfix` sort by relevance and type by `el_gen`; (3) soundness of the relaxed comparator goes through a core: a normal type `P : tSort s` with lifts only at stuck positions and in product domains and codomains converts with `tUp s0 s P0` for its lift free core `P0 : tSort s0` (`conv_up_dom`, `conv_up_Prod`, `conv_up_up`), the match (block) at the core is typable because `type_Lower` moves branches (bodies) to the core types without changing syntax, and `conv_case_up` (`conv_fix_up`) joins each side to its core, where `conv_Case` (`conv_Fix`) applies. The annotations of recursive calls inside bodies differ between the two sides; they are related by `conv_η_fun` and the relaxed `conv_beta`, as for `nfApp`.

New open requirement: the guard law for raised blocks (RULED (A), 2026-11-05). The core route of item (3) does not cover blocks, because two blocks compared by `dna_fix` need not be raises of a common block in the same direction. Take `Σ` declaring `nat`, and the left block with `f : forall n : nat, tUp Set Type1 nat` at `Type1` and `g : forall n : nat, nat` at `Set`, the right block with the two types swapped (`f` at `Set`, `g` at `Type1`), bodies equal. `conv_fix_up` relates blocks whose types on one side are all lifts of those on the other, so it relates neither block to the other. Both are, however, raises of their per definition upper bound: the block with every definition at `Type1`. The soundness proof therefore types a third block, built from one side by raising each definition to the upper sort of its two sides, and joins each side to it by `conv_fix_up` (`conv_cofix_up`). Typing that block needs its guard and its obligations, which no existing law gives: `guard_term_reannotation` gives the guard (same skeleton), but `type_Fix` also asks for the obligations of the new block, which are computed from `dtype` and `dsort`. Hence a new field of `GuardObligationsCorrect` (so of `GuardCheckerCorrect`), in `pcuic/theories/PCUICGuardObligations.v`:

- `raise_rarg n s t` lifts the domain of the product of `t` at depth `n` to `s` (`tProd na s sB (tUp sA s A) B`) and sets the codomain sorts of the products around it to `s`; it fails unless those products are in head position and their codomain sorts have the relevance of `s`. The result converts with `tUp (sort of t) s t` by `conv_up_Prod` and `conv_up_dom`. The conclusion keeps its head, so `wf_cofixpoint` holds; `wf_fixpoint` did not, see the ruling below.
- `raise_def s d` raises `dtype` at `rarg` and sets `dsort := s`; `raised_mfix mfix mfix'` says each definition of `mfix'` is the one of `mfix` or a raise of it.
- Law `guard_obligations_raise`: `fix_guard Σ Γ mfix -> raised_mfix mfix mfix' -> guard_obligations Σ mfix' = guard_obligations Σ mfix`. Derived (`PCUICGuardSpecification.v`): `guard_raise`, `fix_guard_raise` (guarded, and obligations typed whenever those of `mfix` are).

The law is stated for this syntactic raise and not for any block whose types convert with lifts of the original ones, because the general form is false for the structural guard: its obligations compare the binders before the recursive argument syntactically (`fs_fixed` equal across the block, `indices_ok` against the declaration), so a block whose types convert with the original ones but spell a binder type differently (a redex, or a lift on one definition only) gets the obligation `annotation_mismatch`, which no derivation types. Proved for every instance: the structural guard (`PCUICStructuralGuardCorrect.v`, `fix_obligation_list_raise`: the shape reads the raised domain through `strip_up_s`, which returns the original domain and its sort, and the changed codomain sorts only through their relevance, in `sorted_prods`), and `accept_all_guard` (no obligations). The set model uses the structural instance. Cofixpoints need no obligation law (`type_CoFix` asks for none). Status of the remaining plan for this note: the soundness of the block comparators in `PCUICNormalSound.v` is to be redone with this third block.

Change to `check_one_fix` and `check_one_cofix` (RULED, 2026-11-05). As first stated, the raise broke `wf_fixpoint`: `check_one_fix` reads the domain of the recursive argument with `destInd`, which accepts only `tInd`, and `raise_rarg` puts that very domain under a `tUp`. On the pair above, raising `g : forall n : nat, nat` (rarg 0) to `Type1` gives `forall n : tUp Set Type1 nat, nat`, whose `check_one_fix` is `None`, so the third block failed `wf_fixpoint` and `type_Fix` could not type it. Raising the codomain instead was tried and refuted (the obligations of the structural guard change), so the domain raise is kept. Ruling: `check_one_fix` strips the lifts at the head of the domain of the recursive argument (`strip_up`, `PCUICCumulativitySpec.v`) before `destInd`, and, for symmetry, `check_one_cofix` strips the lifts at the head of the conclusion. This changes the decidable side conditions `wf_fixpoint` and `wf_cofixpoint`: a block whose recursive argument (conclusion) is a lifted inductive is now accepted, which is sound because the lift of an inductive at a sort is convertible with the inductive itself at the larger sort (`conv_up_dom`), and `trans` to Template erases `tUp`, so the Template side condition is unchanged. Proved: `wf_fixpoint_raised`, `wf_cofixpoint_raised` (`PCUICGuardObligations.v`): a raise keeps both, since `check_one_fix` and `check_one_cofix` return the same inductive on a raised definition. Renaming, instantiation and universe substitution of the side conditions are adapted (the lift commutes with them).

Change to `raise_rarg`: let-ins (RULED, 2026-11-06). `check_one_fix` reads the type through `decompose_prod_assum` and `smash_context`, which cross `tLetIn`, so `wf_fixpoint` accepts a type with a let-in before the recursive argument; `raise_rarg` as first stated matched only `tProd` and failed on it. Counterexample: Σ declares `nat`, Γ = [], the guard accepts every block; `T_up = forall n : nat, let m : nat := n in forall k : nat, tUp Set Type1 nat` at `Type1` and `T_set = forall n : nat, let m : nat := n in forall k : nat, nat` at `Set`, both with rarg 1 (`k`, since the let is smashed away); every body is `fun n => let m := n in fun k => 0`, raised by `type_Raise` on the `T_up` side. The blocks `L = (f : T_up @ Type1, g : T_set @ Set)` and `R = (f : T_set @ Set, g : T_up @ Type1)` compare equal by `normal_form_eqb` (the normal forms drop the let and compare up to lifts), neither is a `conv_fix_up` raise of the other, and the common block needs `raise_rarg 1 Type1 T_set`, which met the `tLetIn` and returned `None`. Ruling: `raise_rarg` crosses a `tLetIn` without counting it, keeps the let (bound term, its type and its sort unchanged), sets the type annotation of the let body to `tSort s`, and raises the body. No relevance check is made at the let, unlike at a product: the let records no codomain sort (its body annotation is a term, not necessarily a syntactic sort), the structural guard stops at a let on both sides, and the typing of the let gives the relevance of its body's sort, so the check would only make the raise fail on typed blocks. Re-proved: `raise_rarg_domain`, `raise_rarg_conclusion`, `check_one_fix_raise`, `check_one_cofix_raise` (`PCUICGuardObligations.v`; `prod_domain` substitutes the let as `smash_context` does), `raise_rarg_skeleton` (`PCUICGuardSpecification.v`; the skeleton erases the let body annotation), and `fix_obligation_list_raise` (`PCUICStructuralGuardCorrect.v`): `def_shape` reads the type with `strip_prods`, which stops at a let, so on a type with a let before the recursive argument the shape is `None` on both sides and the obligations of the structural guard are unchanged.

Change to the raise: a lift at the root of the type (RULED (a), 2026-11-06). The raise of item above (`raise_rarg`, lifting the domain of the recursive argument) cannot build the common upper block in two cases, both accepted by `normal_form_eqb` since `el_gen` ignores lifts at the root of a type and at every domain and codomain. (1) Recursive argument in a proposition. Σ declares `True : Prop` and `nat : Set`, Γ = [], the guard accepts every block. `L = (f : forall h : True, nat @ Set, g : forall h : True, tUp Set Type1 nat @ Type1)` and `R` with the two types swapped, rarg 0, every body `fun h => 0` (raised by `type_Raise` on the lifted side). Neither block is a `conv_fix_up` raise of the other, and `raise_def Type1 f` is `forall h : tUp Prop Type1 True, nat`, ill-typed because `leq_sort` never relates `Prop` to a `Type` sort. Lean's well-founded recursion on `Acc` has this shape. (2) Cofixpoint whose type has no product. Σ declares a coinductive `Str : Set`; `L = (c1 : Str @ Set, c2 : tUp Set Type1 Str @ Type1)` and `R` with the types swapped, bodies equal; `raise_rarg` returns `None` on a type without a product, so no common block exists. Raising the codomain instead was refuted earlier (the shape of the structural guard reads the codomain `fs_B` and its sort `fs_sB` at the recursive argument). Ruling: `raised_mfix mfix mfix'` relates blocks with the same names, bodies and recursive arguments where each definition of `mfix'` is the one of `mfix` or has type `tUp d.(dsort) s d.(dtype)` at sort `s` (a lift at the root of the type). Its `dtype` is then convertible with the lift of the old one by reflexivity, so no conversion lemma for a deep raise is needed. The guard follows from `guard_term_reannotation`, since `annotation_skeleton` erases `tUp`. The obligations of the structural guard do not change: `def_shape` reads the type through `strip_prods`, `strip_up`, `strip_up_s`, `proprods` and `relprods`, all of which strip lifts at the head before each product, so a root lift is invisible to it (with rarg 0, `strip_prods 0` returns the lifted type and `def_shape` strips it before matching the product). To keep `wf_fixpoint` and `wf_cofixpoint`, `check_one_fix` and `check_one_cofix` decompose `strip_up` of the type, so they also strip the lifts at its root; `trans` erases `tUp`, so the Template side condition is unchanged. `raise_rarg` and its lemmas are removed.

Stripping the root in `check_one_fix` and `check_one_cofix` (APPROVED, 2026-11-06). `check_one_fix` now decomposes `strip_up` of the type before reading the recursive argument (whose domain it still reads through `strip_up`), and `check_one_cofix` decomposes `strip_up` of the type and matches the inductive under `strip_up` of the conclusion. Then `check_one_fix (up_def s d) = check_one_fix d` and `check_one_cofix (up_def s d) = check_one_cofix d` hold by reflexivity. Renaming and universe instances commute with `strip_up`. A substitution commutes with it only when the stripped type is not a variable (a substitution may put a lift at a variable); this holds whenever `check_one_fix` or `check_one_cofix` succeeds, which is all `inst_check_one_fix` and `inst_check_one_cofix` need. The argument typing of the fixpoint comparison (`comparison_wf_fixpoint_argument_typing`) now follows the declared telescope of the stripped type: the head of the spine is typed at the declared type, hence at its stripped form by `type_Lower`, and only that typing follows the telescope, while the spine itself may read any type of the head.

**Note 38 (status of the lift coherence lemma, 2026-11-06; open, internal).** `template_heterogeneous_conversion` (`TemplateConversionSimulations.v`) is still the old relation (any `t : A`, `u : B` give `t ≡ u : A`), which is false with lifts (note 36: `tUp Set Type1 nat : Type1` against `nat : Set`). Every Template split soundness lemma rests on its base case `template_erasure_structural_coherence` (`TemplateConversionVerdicts.v`), reached through `template_partial_probe_sound` and `template_erasure_reducts_coherent` (`TemplateConversionSplitNeutrals.v`), and every later safechecker file imports `TemplateConversionVerdicts`, so the whole Template side is blocked here. Restated so far: `trans_literal_inv` now concludes `strip_up t = tPrim q` (a literal under a tower of lifts). The plain Chain-conditional relation (`Chain A B` as an extra hypothesis) is not closed under the structural induction: subterms of related terms need not have Chain-related types. Two examples: `tUp Type1 Type1 (forall x : tUp Set Type1 nat, nat)` against `tUp Set Type1 (forall x : nat, nat)` (cores at `Type1` and `Set`), and application heads `fun x : nat => tUp Set Type1 nat : nat -> Type1` against `fun x : nat => nat : nat -> Set`. A relation that is closed has to be type directed: at a sort, `tUp a m t ≡ tUp b m u : Sort m` for a common upper sort `m`; at a product, related on related arguments (eta and the codomain lift); elsewhere, conversion. This is a logical relation over all constructors, so it is a separate development. A second route uses the existing normal form comparator: show that erasure-equal terms reduce to normal forms that `normal_form_eqb` accepts (a simulation of reduction for "equal up to lifts and erased annotations"), then apply the soundness of the comparator at Chain related types. No counterexample to the Chain-conditional statement is known, and neither route changes a rule or an open statement.

*Update (route B assessed, 2026-11-06).* The coordinator chose the normal form route. Findings:
- The comparator is insensitive to lifts only through `el_gen` (types of binders, applications, branches, the return, fixpoint types): `el_gen` strips `nfUp` on both sides at every depth of a product spine (checked in a scratch file: `el_gen eqf phi sx (nfUp s s' x) sy y = el_gen eqf phi s x sy y`, and symmetrically). At term level `normal_form_eqb` is strict on `nfUp` (`nfUp s s' (nfRel n)` against `nfRel n` is `false`), on `sort_of_product` of a product, on a projection's instance, parameters and field sort, on a match's instance, parameters and predicate context, and on `nfAssum`/`nfDef` sorts. `trans` erases all of these.
- None of this is a gap in the relaxations: each strictly compared erased datum is fixed by the typing once the types are Chain related (Chain between sorts collapses to equality, instances of `tInd` are kept by `trans` and there is no inductive cumulativity, the predicate context is computed from kept data). So no rule or comparator change is needed, and no counterexample was found.
- What route B needs is an erasure version of the determinism development of `PCUICNormalComplete.v` (`determinism_property`, `normal_derivation_determinism`, about 4900 lines over `certified_derivation`): for `E t u := trans t = trans u` in contexts related by `E` with Chain related types, normal derivations of `t` and `u` give `normal_form_eqb` on the terms and `el_gen` on the types. Weak head steps are deterministic (`weak_head_step_unique`), but under `E` one side may take extra lift steps (drop, compose, push) and the two sides of a binder have different, Chain related domains, so every case of the determinism proof must be redone with a step simulation for `E` (including `trans` commuting with substitution and lifting). The template side has no normalizer to reuse. Route A (the type directed logical relation) is of the same order.
- Every safechecker file after `TemplateConversionVerdicts.v` imports it (checked on the dependency graph), including all files of plan steps 2 and 3, so nothing downstream can be compiled before this lemma.

*Update (route B checkpoint: step simulation proved, 2026-11-06).* New file `pcuic/theories/Conversion/PCUICErasureSimulation.v` (after `PCUICDeepNormalDeterminism` in `_RocqProject.in`), no admits, no new assumptions. Contents:
- `erase_annotations` (`ea`): a syntactic erasure on PCUIC terms that mirrors `trans` without the application flattening. It drops every `tUp`, sends every erased sort (binder and application sorts, `psort`, a projection's field sort, `dsort`, `decl_sort`) to `sProp` (chosen because it has no levels, so it commutes with `subst_instance`), sends the lambda codomain, the let type and the application domain and codomain to a fixed placeholder, the application name to a fixed anonymous name, and a projection's instance and parameters to empty. Case contexts keep names, erased types and bodies (`iota_red` reads them through `expand_lets`); this is finer than `trans` (names only), and the bridge from `trans` equality to `ea` equality (contexts fixed by typing, flattened spines ill typed) is left to step 4.
- Commutation laws: `erase_lift`, `erase_subst`, `erase_subst_instance`, `erase_idem`, contexts (`subst_context`, `subst_instance`, `extended_subst`, `expand_lets`, `inst_case_context`), `erase_iota_red`, `erase_make_projections`, `erase_mkApps`, `erase_unfold_fix`/`erase_unfold_cofix`, and the irrelevant iota reduct `erase_ic_reduct_of`.
- `erased_step`: the weak head step on erased terms, with no lift rules and none of the side conditions that read erased data (the relevance of an application node, instance comparisons, the principal annotations of a `Quot.mk` spine, `Sort.is_propositional` of a codomain). The relevance of a matched inductive is kept, since it is read from the declaration.
- `erase_step`: every `whred1` step either keeps the erasure (`dn_up_refl`, `dn_up_up`, `dn_up_prod`, and these under `dn_step_up` and the head congruences) or is matched by an `erased_step` between the erasures, in the erased context.
- `erased_step_unique` (under `wf`): the erased step is deterministic.
- `erasure_step_agreement` (under `wf`): if `t` steps to `t'` in `Γ`, `u` steps to `u'` in `Γ'`, `ea t = ea u` and the erased contexts agree, then `ea t = ea t'`, or `ea u = ea u'`, or `ea t' = ea u'`.

Result: the checkpoint holds for weak head steps; no counterexample. Two things it deliberately leaves to step 2, where the typing of both sides is available: progress (one side steps while the other is weak head normal), and the mismatches that come only from side conditions on erased data: a stuck `Quot.ind` spine whose `Quot.mk` annotations are not principal against a reducing one (already ruled harmless: the motive is a proposition), the irrelevant iota guard, a fixpoint whose recursive argument annotation is irrelevant, and `Quot.lift` at a propositional codomain. In each of these the stuck side is an irrelevant or proof position, so the expected outcome in step 2 is that the comparator meets them at an irrelevant type. Deep reduction needs no separate simulation: deep normal derivations consist of weak head reductions followed by structural congruences, and step 2 compares those congruences directly.

*Update (route B: mismatch settlement started, 2026-11-06).* New file `pcuic/theories/Conversion/PCUICErasureMismatch.v`, placed after `PCUICNormalComparisonInduction` in `_RocqProject.in`. It has no admits and no new assumptions. Contents:
- `quot_ind_spine_irrelevant`: a typed five-argument `Quot.ind` spine has an irrelevant type. The schema's motive returns `SProp`, and `chain_sort_relevance` carries this along the typing uniqueness chain. So an `hm_quot_ind` mismatch always sits in proof position.
- `case_guard_conversion_transport` (uses the existing `DeclarativeComparisonInjectivity`): suppose `Chain lt lu` and `Chain rt ru`, `lu, ru : tSort s'`, and `lt ≡ rt : tSort s`. Then `lu ≡ ru : tSort s'`, by `chain_conversion_at_sort`. This settles the singleton elimination risk: the tested types of two erasure-equal irrelevant cases are related by chains, so one side's guard holds iff the other's does (the guard is a strict `normal_form_eqb`, and it is equivalent to conversion through soundness and completeness). The worrying shape was `tUp Set Type1 (nat -> nat)` against `(tUp Set Type1 nat) -> nat`. These are equal after erasure and strictly different as normal forms. `conv_up_dom` makes them convertible, so they do not give a counterexample.
- Design consequence for the erasure determinism induction: under binders the two sides carry different (Chain related, erasure equal) domains. So the property must be stated for two contexts that are related pointwise by chains, not for one context. No lemma retyping along such contexts exists yet. The variable case is `chain_retype`, but conversions inside derivations must also be transported.

*Update (route B: mismatches settled, 2026-11-06).* Context retyping (step 1) needs no new lemma: `normal_ctx_move` in `PCUICNormalSound.v` already moves typing and `convSpec0` both ways, and `normal_ctx_move_vass_chain` extends it under binders whose domains are Chain related at any sorts. `PCUICFixArgumentRelevance.v` moved from safechecker to `pcuic/theories/Conversion` (all PCUIC imports; safechecker imports updated). `PCUICErasureMismatch.v` now settles every mismatch, with no admits and no new assumptions:
- `fix_argument_relevance_erasure`: two typed fixpoint spines with equal erased definitions agree on the relevance of the recursive argument (it is the relevance of a binder of the declared type, which `ea` keeps). So `hm_fix_irrel` has both sides stuck together.
- `quot_lift_argument_relevant` / `quot_lift_irrelevant_absurd`: the quotient argument of a typed `Quot.lift` spine is relevant (the schema binds it relevantly). So `hm_quot_lift_irrel` never occurs on a typed term.
- `case_guard_conversion`, `case_guard_transport_forms`, `case_guard_transport`: a holding singleton elimination guard gives a conversion of its tested types (`comp_irrelevant_iota_guard_conversion`), chains carry it to the other side, and completeness (`type_comparison_complete_of_conversion` with `joint_steps_certified_neutral_app`) makes the other guard hold. So `hm_case_irrel` cannot separate the two sides.

Design notes for step 3, the erasure determinism theorem: it must be stated on the computational `PCUICDeepNormal.normal_derivation` (the one `whnf_red_agreement` uses), not the certified one; `computational_derivation_certification` bridges when a certified form is needed. Type judgments (`nj_type`, `nj_type_whnf`) need no Chain hypothesis: equal erasure is enough, and the conclusion is `normal_type_el_eqb` (stuck `nfUp` are stripped there). Term judgments need typing on both sides and a Chain between the two types, and conclude `normal_form_eqb` on the terms. Type codes read as terms keep their `nfUp` (`dn_normal_up`), which is consistent only because a Chain between `tSort Set` and `tSort Type` does not exist.


*Update (route B, step 3 started, 2026-11-06).* New file `pcuic/theories/Conversion/PCUICErasureNormalDeterminism.v` (after `PCUICNormalComparisonEquivalence` in `_RocqProject.in`), no admits, no new assumptions. It has `normal_ctx_move_sym`, `computational_type_el_chain` (two computational type forms of types in moved contexts that agree up to lifts give a Chain, by certification and `deep_type_el_upper_chain`), `up_code_typing`, `type_whnf_peel` (a weak head type form in the second context reads, up to lifts, as the form of a non-lift subject of equal erasure), and the statement `erasure_property` of the theorem, still unproved. Two deviations from the plan, both forced: (1) type judgments also take typing of both subjects, because `dn_type_neutral` and the argument rules reach neutrals, whose cases need typing (certification, the mismatch lemmas); (2) `nj_whne` gets a property of its own, "a typed term of equal erasure in the moved context only takes steps erasure does not see", which is what the mismatch branches of `whnf_red_agreement` consume. Term judgments conclude only `normal_form_eqb` on the terms: the type comparison follows from the Chain hypothesis by `type_comparison_complete_of_conversion`.

*Update (route B, step 3, whne clause, 2026-11-06).* The `nj_whne` clause of `erasure_property` as first stated was false, so it now also asks that the neutral's type be relevant (`is_relevant typing Σ Γ T`) and concludes `stuck_at Γ' (ea t)`. Counterexample to the old clause: `t` a `Quot.ind` spine stuck by `dn_whne_quot_ind_stuck` because its `Quot.mk` node annotations are not principal, `u` the same spine with principal annotations (equal erasure, both typed), which steps by `dn_quot_ind` and changes erasure. Such a spine is a proof (`quot_ind_spine_irrelevant`), so relevance excludes it through `term_relevance_unique`. Consumers supply relevance: types live at a sort (relevant), `dn_normal_red` has a non-SProp sort. No new assumption. Proved so far: `stuck_peel` (lifts never applied, `app_head_not_up`; statements about non-lift typed terms extend to all), `app_step_cases`, `app_function_relevant`, and the rule lemmas `whne_rel_stuck`, `whne_const_stuck`, `whne_app_stuck`. Propagating relevance to the scrutinee of `dn_whne_proj` needs a lemma that a projection of an SProp record has an SProp type (SProp records with projections have `IntoAny`, so by `elim_sort_sprop_ind` every field is SProp; `on_proj_sort` and `declared_projection_sorting` then give the sort).

*Update (route B, step 3, whne rule lemmas, 2026-11-06).* `PCUICErasureNormalDeterminism.v` now proves the stuck clause for every `nj_whne` rule except `dn_whne_case_irrel`. No admits and no new assumptions. New lemmas:
- `whne_case_stuck` and `whne_case_empty_stuck`.
- `irrelevant_projection_sort`: a projection of a declared record with `ind_relevance = Irrelevant` has `proj_sort = sSProp`. The proof goes through `irrelevant_constructor_fields_no_indices` and `smash_context_sorts`. `projection_record_relevant` follows from it, and so does `whne_proj_stuck`.
- `erase_fix_spine_inv`, and `fix_step_cases`, which inverts a real step of a fixpoint spine. These give `whne_fix_undef_stuck`, `whne_fix_short_stuck`, `whne_fix_stuck_stuck` and `whne_fix_irrel_stuck`. The last two use `fix_argument_relevance_erasure`.
- `erase_const_spine_inv`, and `quot_lift_step_property_holds`, which inverts a real step of a `Quot.lift` spine. These give `whne_quot_lift_stuck` and `whne_quot_lift_irrel_stuck`.
- `quot_ind_relevant_absurd`: both `Quot.ind` whne rules are vacuous under the relevance hypothesis.

Open point: `dn_whne_case_irrel` (this is not a counterexample). The `t` side is stuck because its guard is false. The `u` side (same erasure, in `Γ'`) fires `dn_iota_irrel` with a true guard. To refute this, the guard must be transported between the two sides, as in `case_guard_transport`. That transport needs four things:
- Chains between the tested types `ic_left d`/`ic_left d'` and `ic_right d`/`ic_right d'`. These come from the `nj_type` IH on the premises `nl`, `nr` and from `computational_type_el_chain`.
- For that IH, an `erasure_move` from `ic_context d` to `ic_context d'`.
- Erasure laws for `case_comparison_left` and `(case_branch_result _).2`, analogous to `erase_ic_reduct_of`. These are routine.
- The `normal_ctx_move` part of the erasure move. This needs the parameters of `p` and `p'` to be convertible, but we only know they have equal erasure. Concluding conversion from equal erasure is the theorem being proved, and the rule carries no derivation of the parameters to apply an IH to.

Proposed resolution, under the standing licence to add premises (not normal form data) to `normal_derivation`: give `dn_whne_case_irrel` the premises `dn_neutral_case_irrel` already carries, namely `nj_args` of `pparams ++ pindices`. Then:
1. The `nj_args` IH gives equal parameter forms.
2. Soundness turns these into conversion.
3. Context conversion of the branch context gives the move.

This changes the computational judgment that `DeepNormalizationIn` asserts. It touches about 31 uses of the rule. Not done yet, pending your review. An alternative is to relocate the clause to `nj_neutral`, whose case rule already has those premises.

Ruling applied (you approved option 1). `dn_whne_case_irrel` now carries, as its last premise, `normal_derivation (nj_args Γ (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams)`, exactly the premise of `dn_neutral_case_irrel`. The certified twin in `PCUICNormalCertificate.v` mirrors it, so the certificate translations stay structural. Reason: refuting the `u` side's `dn_iota_irrel` needs the guard transported between `ic_context d` and `ic_context d'`, which needs a context move, which needs the parameters of the two matches to be convertible. Equal erasure alone does not give that conversion, since it is the theorem being proved. This strengthens `DeepNormalizationIn` (a neutral irrelevant case must now also have normal parameter forms). Repairs:
- `irrelevant_case_guard_decision` (both versions) takes the parameter derivation as an extra argument. It has no users.
- `ren_whne_case_irrel` renames the new premise with `rename_ind_telescope`.
- `irrelevant_case_whne_bridge` (comparison induction) renormalizes the parameters in the target context through the new lemma `comparison_ind_args_normalization`. That lemma normalizes the scrutinee's inductive type and reads the `nj_args` off its `dn_type_ind` form; the reduction part is reflexive because no step starts at `tInd`.
- Normalizer producer `singleton_stuck_certificate` (`PCUICSafeConversionView.v`) builds the parameter forms with the same lemma, from `DeepNormalizationIn`.
- `PCUICCertifiedHeadComputation` takes a second bridge, `CertifiedArgsComputation` (new interface in `PCUICCertifiedTypeComputation.v`, proved as `certified_args_computation` in `PCUICCertifiedNormalComputation.v`). The relevance helpers `computational_decl_relevance`, `computational_lift_relevance`, `computational_context_relevances` moved to `PCUICCertifiedTypeComputation.v` to state it.
- `staged_ranked_singleton_stop` and `template_partial_stuck_guard_lower` take the parameter derivation; the split neutral stop reuses the `dn_neutral_case_irrel` parameter premise.

Open point after the ruling (needs your decision, not done). The ruling gives the parameter forms to the stuck side only. In `whne_case_irrel_stuck` the `t` side is `dn_whne_case_irrel` (now with `nparams`), but the `u` side is a step `whred1 Σ Γ' (tCase ci p' c' brs') _`, and its only irrelevant iota rule, `dn_iota_irrel`, carries the two `nj_type` guard premises and nothing about `p'.(pparams)`. The `nj_args` erasure clause compares two derivations, so it has nothing to compare `nparams` with. Equal erasure of `p.(pparams)` and `p'.(pparams)` does not give their conversion (that is the theorem being proved), so the context move from `ic_context d` to `ic_context d'` is still out of reach. There is no translation from certified to computational derivations that could reuse the renormalized parameters of `comparison_ind_args_normalization` either: the safechecker translation `certified_deep_derivation_computation` is structural on the certified derivation.
Proposed resolution: give `dn_iota_irrel` the same last premise, `normal_derivation (nj_args Γ (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams)`, in both the computational and the certified rule, exactly as for `dn_whne_case_irrel`. Like the ruling, this strengthens `DeepNormalizationIn` (an irrelevant iota step must now also carry normal parameter forms). Users: `PCUICDeepNormal.v` 849, `PCUICComputationalNormalSound.v` 1497/1556, `PCUICComputationalNormalCertification.v` 370, `PCUICNormalCertificateRename.v` 1373, `PCUICNormalCertificate.v` 915, and the producers `PCUICCertifiedHeadComputation.v` 128, `PCUICCertifiedNormalComputation.v` 124, `PCUICSafeConversionView.v` 6655 (renormalize as `singleton_stuck_certificate` does), `TemplateStagedReduction.v` 353/382, `TemplateConversionPartialProofs.v` 232. Alternative without touching the assumption: a computational premise only, which needs the certified to computational translation to renormalize parameters outside its structural induction.

Ruling applied (you approved the proposed resolution). `dn_iota_irrel` now carries, as its last premise, `normal_derivation (nj_args Γ (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams)`, in both the computational rule (`PCUICDeepNormal.v`) and the certified rule (`PCUICNormalCertificate.v`), exactly as `dn_whne_case_irrel`. This strengthens `DeepNormalizationIn` (an irrelevant iota step must now also carry normal parameter forms). Repairs: certification (`PCUICComputationalNormalCertification.v`) translates the new premise through `certification_ind_args`, as for the stuck rule; `ren_iota_irrel` renames it with `rename_ind_telescope`; the soundness and residual matches gain two binders; the certified head and normal computations translate it with their args bridges; the safechecker producer `singleton_contraction_certificate` (`PCUICSafeConversionView.v`) renormalizes the parameters through `comparison_ind_args_normalization`, as `singleton_stuck_certificate` does; `staged_ranked_singleton_step` and `template_partial_step_guard_lower` take the parameter derivation (their size bound gains the parameter certificate on the larger side).

Progress on step 3 of route B (internal restatements, no new assumptions). In `PCUICErasureNormalDeterminism.v`: the inductive `tel_rel Γ Γ' Δ Δ'` relates two telescopes whose heads are chain related and whose tails stay related under any pair of convertible instances; `erasure_property` gained the `nj_args` clause (equal erased arguments, `ctx_inst` on both sides, `tel_rel`, conclude equal forms), proved for all three argument rules; `tel_rel_conv_subslet` produces `tel_rel` from convertible substitutions of one telescope. `irrel_case_move` relates the branch contexts, left types and right types of two irrelevant matches with equal erasures, and `whne_case_irrel_stuck` closes the last stuck lemma (the `u` side `dn_iota_irrel` is refuted by guard transport). Design point for the `nj_context` clause: an identity substitution cannot swap a let declaration's type along a chain, since `usubst` demands type preservation for let variables, so a let analogue of `normal_chain_swap_ids` is false as stated. This does not block the clause: `nj_context` only occurs at case predicate and branch contexts, whose let types are instances of one declared type at one sort, so the clause should take a context relation whose `vdef` step carries conversions at a common sort (as `normal_ctx_move_vdef` needs) and whose `vass` step carries a chain.

Further progress on step 3 of route B (internal restatements, no new assumptions). The context relation planned above was dropped: the `nj_context` clause of `erasure_property` instead takes equal erased contexts, equal declaration sorts (`map decl_sort`) and well formedness on both sides, derives the declaration conversions from the agreeing forms (`context_type_conv`, `context_body_conv` via the comparison soundness), and concludes equal forms together with `erasure_move (Γ ,,, Δ) (Γ' ,,, Δ')`. Equal sorts hold at the call sites, since case branch and predicate contexts with equal erasures share `puinst`. New clauses: `nj_prims` (equal erased values, value typings on both sides, a chain between the element types; strict forms), `nj_branches` (equal erased predicates and branches, `branch_typings` on both sides; conclude `branches_el_gen` at the two predicate sorts), `nj_mfix` (moves of both the outer and the extended context, equal block lengths, equal erased definitions, type and body typings on both sides; strict forms, the types compared by `el_gen` as `nfMfix` demands). All their rule lemmas are proved. `red_track` follows a typed reduction whose erasure is headed for a stuck erasure: it has either reached it or is strictly before it; this is the tool that closes the mismatch branches of `whnf_red_agreement` in the red rules.

Red rules of step 3 of route B (internal restatements, no new assumptions). `whnf_red_agreement` plus `red_track` does not close the mismatch branches: erased reduction may cycle (an irrelevant elimination whose guard fails can unfold forever once erased), so "strictly before" does not contradict "reached later". The red rules instead use a lockstep agreement, `kept_red_agreement`: a reduction in `Γ` each of whose steps satisfies `step_keeps` (a step keeps the erasure when the other side holds a relevant weak head neutral of the same erasure in `Γ'`) and a reduction in `Γ'` from a term of equal erasure, both ending in weak head normal forms, end at equal erasures, given that the `Γ` endpoint is `stuck_at Γ'` whenever its erasure steps. The proof walks both reductions: steps erasure does not see are skipped, two visible steps meet by `erased_step_unique`, a visible `Γ'` step against the `Γ` endpoint is excluded by its stuck property (`red_refl_agreement`), and a visible `Γ` step against the `Γ'` endpoint is excluded by `step_keeps` (`whnf_step_keeps` peels a lift). No Γ'-side induction over whne derivations is needed, which removes the circularity noted above (the stuck property of the irrelevant match needs the type clause). Next: an `nj_step` clause of `erasure_property` (for every `Γ'` with `erasure_move Γ Γ'`, `step_keeps Γ Γ' t t'`), proved per step rule by inverting the `Γ'` whne (the swapped forms of the stuck lemmas, with the step's subderivation IH in place of the whne IH), an `nj_red` clause giving `kept_red`, and `nj_whnf` and `nj_red_type`/`nj_red_term` clauses packaging the agreement.



Route B step 3 update (step clause): the nj_step clause of erasure_property now has one lemma per step rule in PCUICErasureNormalDeterminism.v (beta_keeps, zeta_keeps, rel_keeps, delta_keeps, iota_keeps, iota_irrel_keeps, cofix_proj_keeps, proj_keeps, fix_keeps, fix_arg_keeps, quot_lift_keeps, quot_lift_arg_keeps, quot_ind_keeps (covers dn_quot_ind and dn_quot_ind_arg, since a relevant Quot.ind spine is absurd), step_app_keeps, step_case_keeps (takes the substep derivation), step_proj_keeps, up_refl_keeps, up_up_keeps, up_prod_keeps, step_up_keeps). The other side's leaf neutral kinds reuse the stuck lemmas with the two contexts exchanged (swap_stuck, erasure_move_sym). The congruence kinds use new inversions whne_app_fun (a neutral application has a neutral function, including fixpoint and quotient prefixes, via quot_partial_whne), whne_fix_inv and whne_quot_lift_inv. No extension-spine generalization of step_keeps was needed: whne_app_fun covers a step under an application whose other side is a fixpoint spine stuck at an earlier argument. iota_irrel_keeps mirrors whne_case_irrel_stuck with the guard transported from the step side to the neutral side. No statement changed and nothing new is assumed.

Route B step 3 update (normal rules, internal narrowings recorded). In `PCUICErasureNormalDeterminism.v` every `nj_normal_whnf` rule except `dn_normal_record` is proved (sort, prod, fun, ind, construct, the four primitives, cofix, neutral, up, at_up), as are `dn_normal_red` and `dn_normal_proof`, and the neutral rules `dn_neutral_rel`, `dn_neutral_const` and `dn_neutral_red`. Nothing new is assumed and no rule changed. Internal statement changes, all on our own `erasure_property`:
(1) SProp clause split: the `nj_normal_whnf` clause assumes `Sort.is_sprop s = false`, and in the `nj_normal` clause the other side is either `nj_normal` or `nj_normal_whnf` at a non SProp sort. At SProp the forms are proofs (`dn_normal_proof`), and a Chain cannot relate an SProp type to a relevant one (`chain_sort_relevance`), so no case is lost.
(2) `erasure_move Γ Γ'` now asks that the erased contexts agree on their let bodies only (`erase_bodies`), not on the erased declarations. Under a binder the two sides carry Chain related, not erasure equal, domains (function rule, fixpoint blocks); the erased step relation reads the context only through let bodies (`erased_step_bodies`).
(3) The `nj_mfix` clause is split into a Chain of the declared types and, under any move of the block contexts, equal body forms; `fix_context_erasure_move` builds that move.
(4) The `nj_neutral` clause also gives the stuck property of the neutral, which the neutral normal rule needs; `neutral_of_base` peels the other side's `dn_neutral_red`.
Widening (5), for the record rule: the arguments `params ++ record_projections ...` of the two sides have Chain related, not erasure equal, parameters and convertible instances. The `nj_args` clause of `erasure_property` therefore no longer asks `map ea args = map ea args'`; it asks `All2 (args_agree Γ) args args'`, where `args_agree Γ a a'` is "equal erasure, or convertible at some type". Equal erasure still implies the new premise (`args_agree_of_erase`), so every old user goes through unchanged. The convertible alternative is discharged by comparison completeness (`conv_computational_normal_eq`, through `joint_comparison_induction`). The two telescopes are related across two convertible universe instances by `tel_rel_instances`. With this, `normal_record_erasure` is proved.

---

**Note 39 (the Chain form of the heterogeneous relation does not compose; erased joins, 2026-11-06; open, internal).** The plan restates `template_heterogeneous_conversion Σ Γ t u` as: any `t : A`, `u : B` with `Chain Σ Γ A B` give `t ≡ u : A`. This is a sound final statement, but it cannot be the invariant of the compositional helpers, because a Chain between the types of two composites says nothing about the types of their parts. Counterexample to the product helper in this form: take `A = nat : Set`, `A' = tUp Set Type bool : Type`, `B = B' = Set`. The domain hypothesis holds vacuously (`Sort Set` and `Sort Type` are not Chain related), both products have type `Type`, yet `nat -> Set` and `bool -> Set` are not convertible. The checker is not at fault (it compares `nat` with `bool` and rejects); only the internal invariant is too weak. The same happens for application heads (`λx:Set. x : Set -> Set` against `λx:Set. tUp x : Set -> Type`), case returns at different `psort`, and fixpoint types `T` against `tUp T`.
- Chosen invariant (internal, no new assumption): `TemplateConversionJoin.template_erased_join Σ Γ Γ' t u` in `TemplateConversionSimulations.v`. For any `Γ ⊢ t : A` and `Γ' ⊢ u : B` there are `t'`, `u'` with `t ≡ t' : A`, `u ≡ u' : B` and `ea t' = ea u'`. Equal `trans` gives it with `t' = t`, `u' = u` (`template_erasure_agreement`); a surface step gives it with the reducts as witnesses.
- Bridge, proved: `template_erased_join_conversion` (`TemplateConversionVerdicts.v`, section `Coherence`) turns a one-context join plus `Chain Σ Γ A B` into `t ≡ u : A`, through `erasure_coherence`, `chain_retype` and `conversion_retype`.
- One-sided congruences, proved (section `OneSided`): `join_product_side`, `join_lambda_side`, `join_letin_side`, `join_application_side`. Each converts a node to the same node with converted parts, keeping its own annotations and sorts and taking the other side's binder name, so the two witnesses have equal erasure.
- Open: one-sided congruences for `tCase` (the witness changes parameters, so its predicate and branch contexts must be retyped; no such lemma exists in `pcuic`), `tFix`/`tCoFix` (a witness with converted bodies must still pass the guard; conversion does not preserve it, reduction might), `tInd`/`tConstruct` telescopes, projections and primitive arrays. Until these exist, the shortcut soundness theorem `template_partial_shortcut_sound` (structural recursion with probes at every node) cannot be restated over joins.
- Update: the inductive, constructor, projection and primitive array congruences are proved (`join_inductive`, `join_constructor`, `join_projection`, `join_array`), together with the composites `join_product`, `join_lambda`, `join_letin`, `join_application` and `join_refl`. `template_partial_probe_sound` and `template_partial_shortcut_sound` (`TemplateConversionSplitNeutrals.v`) now conclude `template_erased_join Σ Γ Γ' t u` over two contexts. Matches and recursive blocks are handled by note 40.

**Note 40 (the shortcut no longer descends into matches and recursive blocks, 2026-11-06; checker algorithm change, performance only).** `template_partial_shortcut` (`TemplateConversionPartial.v`) and its mirror `template_partial_structure` (`TemplateConversionSplitNeutrals.v`) lose their `tCase` and `tFix`/`tCoFix` clauses. These nodes are now accepted by the shortcut only through the probe (syntactic equality of the translations, possibly after one surface step on either side); otherwise the shortcut answers false and the full comparison (`case_step`, the fixpoint comparisons) decides.
- Why: a join for a match needs a one-sided witness, the same match with converted parameters, return type, scrutinee and branches, and that witness must be typed by `type_Case` (its predicate and branch contexts depend on the converted parameters). Nothing in `pcuic` types a match after its parts are converted. For recursive blocks the witness's bodies are reducts of the originals, and the guard is only known to be preserved by reannotation (`guard_term_reannotation_condition` needs equal skeletons), renaming, instantiation and similar laws, not by reduction or conversion. Proving the case lemma is possible but large; the fixpoint one would need a new guard law, which is out of scope.
- Effect: none on the root theorems (completeness never relied on the shortcut accepting, since all consumers treat a false shortcut by running the full comparison). The checker may be slower on terms whose matches or fixpoints differ only up to conversion inside.
- To review: whether to restore the descent later with a typed case congruence and a guard law for converted bodies.
- Status: APPROVED by the user (2026-11-07). The descent may still be restored later as above.

**Note 41 (the Template neutral endpoint asks for a relevant type, 2026-11-07; internal restatement, ruled option 2).** `template_partial_certified_neutral_endpoint` (`TemplateConversionPartialProofs.v`) was false as stated. Counterexample: a `Quot.ind` spine stuck in PCUIC by `dn_whne_quot_ind_stuck` because its `Quot.mk` node annotations are not principal, while Template, which does not see the annotations, reduces `trans t` to `h a`. Ruling (option 2): the `nj_whne` clause of `template_partial_neutral_endpoint_statement` now takes `is_relevant typing Σ Γ T` for the neutral's type `T`, and the stuck `Quot.ind` case is vacuous by `quot_ind_relevant_absurd` (such a spine is a proof). Relevance is propagated to subterms by `app_function_relevant`, `projection_record_relevant`, the case declaration's relevance (`template_case_scrutinee_relevant`), the sort of a fixpoint's recursive argument and `quot_lift_argument_relevant`, and transported between two types of one term by `term_relevance_unique` (`template_relevant_transfer`). Consumers: `template_partial_certified_whnf_endpoint` takes the relevance of the type; the head clause of `template_partial_head_call_progress` now reads `forall A, typing t A -> is_relevant A -> ...`, threaded through every head progress proof (`template_partial_head_context_progress` gains `relevant_child`, `template_partial_step_continuation` gains the relevance of the type). This matches the Template algorithm, which reduces a scrutinee, a recursive argument or a quotient argument only when it is relevant. No root theorem changes: the head requests of the comparison are made at types of sorts other than SProp (the comparison skips two SProp sorts), which are relevant. No new assumption.

**Note 42 (closed, internal; the Template head step under a lift, 2026-11-07).** `template_partial_head_step` has one case left, `dn_step_up` (a step `A -> A'` under `tUp s s' A` with `s` and `s'` not equal). The other lift steps (`dn_up_refl`, `dn_up_up`, `dn_up_prod`) are invisible to `trans` and are closed by the step continuation. For `dn_step_up` the continuation gives the Template head normal form of `trans A'`, and the goal is that of `trans A`, so the step of `A` must be simulated. The induction hypothesis for the inner step needs a head task for `A` no larger than the task for `tUp s s' A`. Peeling the lift off the parent's reduction works step by step, except when a reduct of `A` is itself a lift `tUp s0 s B`: then the parent merges the lifts (`dn_up_up`) and continues from `tUp s0 s' B`, while the task for `A` continues from `tUp s0 s B`, and the sizes are comparable only if `s0` and `s` agree whenever `s0` and `s'` do, which needs the typing of every reduct and antisymmetry of `leq_sort` against `normal_sort_eqb` (semantic `eq_sort`). Two routes, neither changes a rule or an assumption: (a) that peeling lemma, with typing carried along the reduction; (b) a one-step Template simulation, `template_generic_prefix (trans t) (trans u)` for every certified head step `t -> u` of a typed term, using the existing contraction prefixes, the typed iota and singleton lemmas (comparisons are smaller tasks), and prefix versions of the case, projection, application, fixpoint and quotient congruences. Route (b) looks shorter. This blocks `TemplateConversionPartialProofs.v` and everything after it.

Resolution of note 42. Neither route was taken. Route (a) is false as a size bound without typing: with `A = (fun x => tUp a s Y) arg` under `tUp s s' A` and `a` equal to `s'`, the parent merges the lifts (`dn_up_up`, then `dn_up_refl`), so the later steps of `Y` are not wrapped, while the task for `A` wraps every step of `Y` in `dn_step_up` at one node each, and is larger than the parent. Route (b) breaks at the spine cases (a head step under a nonempty application spine), which would need compositionality of the Template machine under application. Instead the internal step statement `template_partial_step_statement` was restated with an optional lift frame `w`: the parent task is for `template_wrap w (mkApps t outer)`, where `template_wrap (Some (s, s')) t = tUp s s' t` and `template_wrap None t = t`, under `template_wrap_ready` (the sorts differ and the body is not a lift). Since `trans` erases the frame, the `dn_step_up` case is the induction hypothesis on the inner step with the frame `Some (s, s')`, and the lift steps from a framed lift are excluded by readiness. The size lemmas (`TemplateConversionHeadRanks.v`, section `Wrapped`) and the reducing lemmas and continuation (`template_partial_wrap_*`) gained framed versions; `template_partial_head_body` uses `None`. No rule, certificate or assumption changed. The staged copy (`TemplateStagedHeadProgress.v`) follows the same shape.

**Note 43 (RULED by the user, 2026-11-07, applied; the split type agreement is false with lifts).** `template_split_type_agreement` (`TemplateConversionSplitNeutrals.v`) says that the split checker on `trans T` and `trans U` answers exactly `template_type_origin_decide`, that is, `true` if and only if `T` and `U` are convertible at `tSort s` for the left sort `s`. Type origins do not require the two sorts to agree, and `decide` answers `false` when they differ. Counterexample: Σ declaring `nat`, the empty context, `T = nat` at `Set` and `U = tUp Set Type1 nat` at `Type1`. `trans T = trans U`, so the checker answers `true`, while `decide` answers `false` (the sorts differ, and `T` and `U` are not convertible). The product case meets exactly this situation on codomains: `tProd na Type5 Type0 Type4 nat` and `tProd na Type5 Type1 Type4 (tUp Type0 Type1 nat)` are convertible at `Type5`, but their codomains are related only by a `Chain` (this is why `template_products_conversion_iff` was split into `template_products_conversion_parts`, giving chains, and `_of_parts`, needing conversions). Proposed restatement (internal, no rule or assumption change): the agreement for type origins answers `true` if and only if the two types are related by a `Chain` in the common context (equivalently, by the erased join of `template_erased_join`), and the answer at the roots is recovered through `typing_unique` and `PCUICChainCollapse` when both sides have the same type. This is plan item 3; SplitNeutrals currently stops at the product agreement (line 401, `template_products_conversion_iff` no longer exists).

Attempt at the ruled restatement of note 43, and why it stops. The restated agreement would read: the checker answers some `answer`, with `answer = true` giving the erased join `template_erased_join` of the two types (each in its own context), and `answer = false` refuting `Chain Σ Γ T U` in the left context. The sort and sort/product cases go through (`chain_sorts_collapse`; `chain_lagree` for the mismatch), and the true side of the product case goes through with `join_product`. The false side of the product case does not fit the type origin framework. Counterexample: Σ declaring `nat` and `F : nat -> Set`, `P1 = tProd x Set Set nat (F ((fun y : nat => y) x))` at `Set`, and `P2 = tProd x Type1 Set (tUp Set Type1 nat) (F x)` at `Type1`. `Chain P1 P2` holds (beta in the codomain, then `conv_up_dom` and `chain_lower`; `F x` is typed under `x : tUp Set Type1 nat` through `type_Lower`). The shortcut rejects them because of the beta redex, so the checker compares the codomains in the erased contexts `[x : nat]` on both sides. To use the agreement of that codomain call, the proof must build a codomain type origin, whose field `types_contexts` asks for `conv_ctx [x : nat] [x : tUp Set Type1 nat]`. That is false: `nat : Set`, `tUp Set Type1 nat : Type1`, and `tUp Set Type1 nat` is a stuck weak head normal form, so the two domains are not convertible at any sort. Hence the restatement needs type origins (and with them the neutral and value agreements, the readers and `template_type_origin_right_common`) to work over contexts related only pointwise by a `Chain`, which in turn needs typing transport across chain related contexts (the right codomain `F x` typed under `x : tUp Set Type1 nat` retyped under `x : nat`). That is a narrowing lemma outside the approved sites, so per the instructions the restatement is stopped here and left for your decision. Options: (i) approve a chain context narrowing lemma (typing and conversion transport from `Γ ,, vass na s' (tUp s s' A)` to `Γ ,, vass na s A` and back, which `type_Raise` and `type_Lower` make plausible) and generalize `types_contexts`; (ii) change the Template checker to compare product codomains only after the domains are found convertible at equal sorts (an algorithm change beyond note 40); (iii) accept the agreement only for requests whose domains are convertible, and leave the lifted domain case of the roots open.

Ruling and application of note 43. The user ruled that type origins relate their two contexts by `PCUICSafeConversionElChains.ctx_moves` (a `normal_ctx_move` together with the well-formedness of the right context) instead of `conv_ctx`, and that the type agreement answers `true` exactly when the two types are related by a `Chain` in the left context. Both are applied: `types_contexts` and `origin_contexts` are `ctx_moves`, `template_split_type_agreement` states `answer = true <-> ∥ Chain Σ Γ T U ∥`, the case frame uses the raised returns (`case_raised_returns_of_chain`, `case_raised_conversion`, `branch_body_moved_raised`), and the fixpoint consumers use `fix_chain_conversion` / `cofix_chain_conversion` over `chain_mfixpoint`. `case_raised_conversion`, `fix_chain_conversion` and `cofix_chain_conversion` now accept the right side at any type `T'` (their proofs used the right typing only through inversion). The lifted stopped types are dispatched to `template_split_type_lift_left_agreement` / `_right_agreement`; for this `template_split_reducing_types_agreement` takes, instead of a refutation of two stopped sides, an agreement for that case. New helpers in `TemplateConversionSplitTypes.v`, section `Agreement`: `erased_type_chain` (two types with equal erasures, each typed at a sort, are related by a `Chain`; from `deep_type_normalization_in` and `erasure_normal_determinism` with the reflexive `erasure_move`) and `erased_join_type_chain` (an erased join between two types gives a `Chain`).

The neutral shortcut agreement (internal, 2026-11-07). `template_split_shortcut_neutral_agreement` must give `template_heterogeneous_conversion` (both sides typed in the left context), while the shortcut gives only an erased join. The user ruled option B: a certificate transport lemma moving a neutral certificate of `u` from the right context `Δ` to the left context `Γ` along a context move. It turned out to be unnecessary, so it was not written: a move transport would be a mutual induction over every certified rule (with `nj_args`, `nj_context`, `nj_branches`, `nj_mfix`, `nj_spine` and their side conditions), and a fresh normalization of `u` in `Γ` does not give a neutral certificate at product or record types because of eta. Instead the proof stays in the single context `Γ`. Both sides of a neutral request have a stuck shape (`template_stuck_shape`: a variable, constant, match or (co)fixpoint, under projections and application heads), read off their neutral certificates (`template_neutral_stuck_shape`, through `normal_derivation_neutral_whne`). On stuck shapes the probe's surface step is absent, so the shortcut accepts either equal translations or the structural rule (`template_stuck_shortcut_cases`). `template_stuck_shortcut_conversion` then proceeds by induction: applications through the head (induction), the domain `Chain` (`converted_types_chain` and `chain_products_domains`) and the erased join of the arguments (`template_erased_join_conversion`); projections through `template_projection_heterogeneous_conversion`; heads with equal translations through `template_stuck_head_types_chain`, which reads the head types off the stored data (`head_type`: the declaration's type, the case type from the predicate, the fixpoint's `dtype`), compares them by erasure and closes with `erased_type_chain` and `template_erasure_structural_coherence`. The (co)fixpoint shortcut caller supplies the stuck shapes directly. No new assumption, no rule change, no root theorem weakened.

Value types that are lifts (internal, 2026-11-07). The split value dispatch now peels a lift on the common type (`template_split_value_common_lift_agreement`, through `origin_peel_common_lift`) or on the origin type (`template_split_value_own_lift_agreement`, through `origin_peel_lift`), mirroring the PCUIC view; the remaining coverage lemmas take `lift_core` hypotheses so that a stuck lift is excluded there. The split function frame compares binder relevance (`binder_relevance_agree`), as the view already does. `case_raised_conversion`, `fix_chain_conversion` and `cofix_chain_conversion` were generalized to let the right side have its own type (their proofs only use it through inversion).

**Note 44 (RULED option 1 by the user, 2026-11-07, applied; a typed projection of a lifted record had no certificate).** `DeepNormalizationIn` asks for a certificate of every typed term. Take Σ declaring a record `R` in `Set` with one field, and `Γ = [x : tUp Set Type1 R]`. Then `tProj p u [] s (tRel 0)` is typed: `type_Lower` gives `tRel 0 : R`, and `type_Proj` applies. Its only head certificate is `dn_neutral_proj`, which needs the scrutinee neutral at an applied `tInd`. `dn_neutral_rel` gives `tRel 0` only at `tUp Set Type1 R`, and `dn_neutral_red` cannot move it, since `tUp Set Type1 (tInd ..)` is a weak head normal form (`dn_whnf_up_ind`) with no step. So the assumption looks false for every Σ with a record (similarly a match on a variable of type `tUp Set Type1 nat`, through `dn_neutral_case`). Not checked in Rocq. This is the certificate side of the open decision (b) "Lifts on inductives" in section 2. Possible fixes: a neutral rule lowering a neutral from `tUp s s' (tInd ..)` to `tInd ..` (mirroring `type_Lower`), or reading the scrutinee's type up to a `Chain` in `dn_neutral_proj`, `dn_neutral_case` and the fixpoint argument rule. Either changes a certificate rule, so it is left to you. No proof in this branch depends on the instance.

Ruling and application of note 44. The counterexample was confirmed in Rocq before the change (a scratch proof by induction over `certified_derivation`, with the sorts of the lift not normal-equal: in `Γ = [x : tUp s0 s1 (tInd R ui [])]` every certified neutral `tRel 0` is read at that lift, and no certified neutral is a projection of `tRel 0`). The user approved option 1. Both relations (`normal_derivation` in `PCUICDeepNormal.v` and `certified_derivation` in `PCUICNormalCertificate.v`) gain `dn_neutral_lower`: a neutral `n` of `t` at `tUp s s' (tInd i u args)` (sort `s'`) is also a neutral `n` of `t` at `tInd i u args` (sort `s`). It mirrors `type_Lower`: the computational rule has no further premise, and the certified rule carries the premises of `type_Lower` (`tInd i u args : tSort s`, `wf_sort s'`, `leq_sort s s'`), so `normal_derivation_typing` closes the new case by `type_Lower` and atom soundness by `conv_Lower`. The rule is restricted to an inductive under the lift, the case the counterexample needs (projections, matches and the recursive argument of a fixpoint all read their scrutinee at an applied `tInd`). A lowering at any type would let one neutral be read at `tUp s s' X` and at `X` with `X` an arbitrary type, which breaks the determinism of neutral types as weak head joinability; restricted to `tInd`, the determinism statement is restated to allow the two types to differ by exactly one stuck lift of the same inductive: the neutral clause of the determinism induction in `PCUICDeepNormalDeterminism.v` now concludes `neutral_types_related Γ A B` (both types weak head reduce to terms that are equal after `strip_ind_up`, which erases one lift around an inductive) instead of weak head joinability; on value formers (products, sorts, inductives) the relation still collapses to equality. The case, empty case and irrelevant case inversions in `PCUICNormalSound.v` now return the sort of the case predicate as an existential, since a lowered neutral case is read at a different sort. Further internal restatements: the computational case inversions in `PCUICComputationalNormalComparison.v` read the case predicate at its own sort (`p.(psort)`) and no longer claim it equals the neutral's sort; the determinism induction of `PCUICNormalComplete.v` uses the same `neutral_types_related` clause; `certified_constant_spine_type` in `PCUICNormalComparisonInduction.v` now returns the instantiated type up to one lowering of a lifted inductive (its users read a product, so they are unchanged); and the erasure determinism of `PCUICErasureNormalDeterminism.v` extends its neutral `Chain` by `chain_raise` (lower on the left) or `chain_lower` (lower on the right).

## 2. Decisions taken without you

Ordered roughly by how much they change the theory.

- **Inductive cumulativity is ruled out** (49, 50, 53), your ruling. `conv_Ind`
  and `conv_Construct` were unsound: they index their conclusion at a type
  pinned by typing the LEFT side only. The rules that compared instances
  through VARIANCE (`conv_Ind`, `conv_Construct`, and the algorithmic
  counterparts) compare them positionwise at `Conv`, as `conv_Const` does.
  The spec has no cumulativity at all: universes are compared by equality
  everywhere.
- **Property 1 is an assumption, not a theorem.** For a time (2026-09-16/17)
  `DeepNormalizationIn` had a binary field (convertible terms normalize to
  equal forms) and Property 1 was derived from it. On 2026-09-18 (`6d562d850`)
  the binary field was removed and Property 1 assumed explicitly. Property 1
  is also the property the FSCD 2025 paper singles out as implying equational
  consistency, so it is the natural root hypothesis.
- **Injectivity has a second half** (`32a978b72`, 2026-10-03). Two convertible
  neutrals must have comparable normal forms. Nothing in Property 1 implies
  this: its neutral case records only that both sides are neutral and
  convertible. It is assumed separately, now as
  `DeclarativeComparisonInjectivity` (neutral heads at positive types, plus
  coinductive constructor injectivity), and is kept apart from `DeepTypeCtorInjStatement` so
  that its many consumers need not project.
- **Redex equations stay** (`02672c34a`, 2026-10-01). `conv_beta` requires the
  application's and the lambda's annotations to agree. `conv_iota_rel` and
  `conv_proj` require the constructor node's `cstr_node_type` to BE the type
  the eliminator reads. Typing gives these only up to conversion, but this is
  not a restriction:
  - a general redex is reached from an aligned one by the node congruences;
  - the reduct is literally unchanged by the alignment
    (`iota_red_parameters_free`, `nth_error_parameters_free`,
    `beta_step_comparison_injective`).

  Relaxing to conversions would put injectivity into the conversion boundary,
  which is proved upstream of `DeepTypeCtorInjStatement`.
- **The constructor node's instance stays free in iota and projection
  reduction.** Forcing it equal to the consumer's instance would lose redexes
  whose instance is merely convertible.
- **`conv_LetIn` keeps its `vdef` premise** (`977d0bd84`, 2026-10-02). It
  compares the bodies under `vdef`, mirroring `type_LetIn`. A `vass` premise
  would relate strictly fewer terms, which would change the theory, not just a
  proof.
- **`conv_iota_irrel` is a reduction** (54, 59), your correction. A match on a
  constructor spine of irrelevant type that is itself relevant must step. It
  compares at `Conv` (43), not at its conclusion's `pb`.
- **Both iota rules carry the DECLARED relevance**
  (`idecl.(ind_relevance) = Relevant` and `= Irrelevant` respectively). The
  irrelevant rule needs it to type its own right-hand side: `make_projections`
  tags its matches `Irrelevant`, so every field must be a proposition, which
  `ind_relevance_compat` derives from it in one step. The relevant rule takes
  the mirror premise, which makes the two rules syntactically exclusive.
- **`conv_fix`'s relevance premise is on the structural argument** (28, 29),
  your reading (a). Stuck fixpoints became a fourth `whne` case.
- **A match carries its indices in its syntax** (`pindices`, tied by
  `indices_eq`) and its sort (`psort`, tied by `sort_eq`), as Lean's recursors
  do. `conv_predicate` compares `pparams ++ pindices` along the declared
  telescope (`b9b981d39`, 2026-09-18). This supersedes the earlier note that
  `conv_Case` does not compare indices.
- **`conv_Case` was not given the operational relevance selector**
  (`c3818d02a`, 2026-09-15). The weak head rules read relevance from the
  declaration. The declarative rule was left alone because adding the selector
  would change the spec proper.
- **`type_Prim` is commented out** (16), because `convSpec0` has no typed
  congruence for primitives (`conv_Prim` is untyped and commented out). That
  gap blocks the universe instance congruence. The comment in `PCUICTyping.v`
  says what restoring both needs.
- **`nfProj` does not record the field type** (2026-09-19, with you). The field
  type is determined by the record type and the projected neutral, and its
  normal form at one side's instance is not the other side's.
- **Positivity holds up to reduction** (`17d8e19c3`, 2026-10-20), as in Lean and
  Rocq: `positive_cstr_arg` gains `pos_arg_red`, with the reduction given by
  `positivity_step` (`PCUICPositivityReduction.v`). The step is untyped,
  deterministic, and blind to cached annotations. Choices:
  - iota fires only at a relevant inductive;
  - a fixpoint unfolds, or has its recursive argument reduced, only when that
    argument is relevant, as read off the DECLARED type's binder
    (`telescope_binder`) and not off the application's annotation;
  - delta and iota require closed bodies and branch contexts.

  Consequence: positivity is no longer preserved when a local definition's
  value changes freely (`x I` under `x := fun X => X` versus
  `fun X => X -> False`).
- **A deterministic weak head strategy instead of confluence** (19, 20): `whred1`
  is a sub-relation of `red1` with at most one step.
- **Saturating `type_Proj` makes the typing boundary a theorem** (120), your
  idea. **The presupposition principle** (116-118): a `convSpec0` rule may carry
  a typing premise for free when no `type_*` rule has to be rebuilt into it.
- **`DeepNormalizationIn` was inconsistent and was repaired** (`0319b7fb5`,
  2026-10-01). With `wf Σ` alone it proved `False`. The rules `dn_neutral_app`,
  `dn_neutral_proj` and `dn_spine_cons` read a sub-derivation at the type the
  node STORES, which typing gives only up to conversion.

  Counterexample: `f x` with
  `f : (X : Prop) -> (let Y : Type := Prop in Prop)`, stored as
  `(X : Prop) -> Prop`.

  The repair reads each sub-derivation at its own type, as `dn_neutral_case`
  already did, and deletes `dn_spine_step`. Re-indexing along a conversion was
  rejected because it makes the type of a neutral non-determined.

---

## 3. The changes themselves

### 3a. `convSpec0`

Rule shape and soundness:

- **Unconstrained conclusion types** (1). Eleven rules bound their conclusion
  type universally, so `Conversion_implies_typing` was false
  (`Σ ;;; [] ⊢ tConst c [] =s tConst c [] : tRel 0` for any `Σ`). Each now
  mirrors its `type_*` rule.
- **Four discrepancies** (2):
  - `conv_iota_rel` dropped `args` from the scrutinee;
  - the iota rules never typed the branches;
  - `conv_Prod` lacked `lift_typing`;
  - `conv_zeta` used `vass` where the definition must be in scope.
- **`conv_Conv` added** (3), so that the judgment is closed under `type_Conv`.
- **Instance consistency for both instances** wherever an instance is compared:
  `conv_Ind`, `conv_Construct` (4) and `conv_Proj`. An instance comparison
  does not give declaredness of either side.

Comparing duplicated data instead of sharing it (2026-09-28/30, `1d5ddcbdd`):

- `conv_App`, `conv_Lambda`, `conv_Prod`, `conv_LetIn` and `conv_Proj` take
  a second sort per annotation, with `compare_sort Σ Conv` and `wf_sort` of the
  right sort. The latter is forced: a sort equal under the constraints may
  mention an undeclared level.
- `conv_App` and the spine walk compare the binder annotation
  (`eq_binder_annot`) instead of forcing one `na`.
- `conv_Proj` compares the universe instance.
- `conv_mfixpoint` compares `dsort` with `compare_sort Conv`. Sharing it is
  impossible because a block's typing is guarded and the guard is stable only
  along `upto_names`. Without this, the fixpoint cases of deep comparison
  soundness are unprovable.
- `All_decls_alpha` takes a relation on sorts. A TYPED comparison of
  declarations still shares one sort, while an untyped one relates two.

Rules forced by the annotated syntax (2026-09-24/25, `85c004e63`, `f75562469`):

- `conv_App` mirrors `type_App`: two conversions for domain and codomain
  instead of the paranoid product premise, plus `lift_typing (j_vass_s ..)` for
  the binder.
- `conv_LetIn` concludes at the zeta reduct, as `type_LetIn` does.
- `conv_Ind` and `conv_Construct` walk the arguments with `conv_ctx_inst`
  against the declared telescope, at the type the LEFT node's arguments give.
  No rule uses `conv_spine_inst` any more.
- `conv_iota_rel` and `conv_proj` carry the constructor's walk
  `ctx_inst .. args (List.rev (cstr_telescope .. v))` at the CONSUMER's instance
  `v`, plus the equation `cstr_node_type .. v args = <the type the scrutinee is
  used at>`. These replace injectivity in the conversion boundary.
  `conv_proj` gains `declared_projection`, and `conv_iota_rel` gains the
  `nth_error` of the constructor.
- `case_motive` and `case_type` are defined once and are shared by
  `type_Case`, `conv_Case` and both iota rules.
- `conv_η_record` relates the two expansions through `record_eta`, which is
  keyed on `eta_record` (1.3).

Irrelevant iota:

- The two defects of `conv_iota_irrel` are fixed (7, 12), and with them
  `make_projections`. The let-free premise is gone.
- It carries its elimination premise (131, 132) and the declared relevance
  (section 2). Its right-hand side's typing is now a theorem.
- It carries `constructor_fields_are_proofs` (1.1).

Removed rules:

- **`conv_Alpha` deleted** (`d459b5033`, 2026-09-30). It is admissible:
  `PCUICAlphaAdmissible.alpha_convSpec0` and
  `PCUICAlphaCase.alpha_convSpec0_closed` derive it from the congruences once
  every annotation is compared. It would be false at `Cumul`, since `eq_term`
  admits a larger sort. Every congruence is now keyed on a node.
- **`cumul_cofix_case` deleted** (`177644755`). Typing admits no instance:
  `case_side_conditions` forbids a `CoFinite` scrutinee family, while
  `wf_cofixpoint` forces a cofixpoint to conclude in one
  (`cofix_case_scrutinee_absurd`, by walking the spine under `DeepTypeCtorInjStatement`).
  What is lost is a corner of a feature Lean does not have. Read the rule at
  `ab8f7706`.

### 3b. `typing` and declarations

Annotated syntax (2026-09-24/25):

- `context_decl` gains `decl_sort`, `def` gains `dsort`, and
  `one_inductive_body` gains `ind_type_sort` (1.6). `projection_body` gains
  `proj_sort`, the predicate gains `psort`, and `tProj` records its instance,
  parameters and sort.
- **A let is typed by its zeta reduct**, `T {0 := b}`, as Lean does for `letE`.
- `type_App` takes `lift_typing (j_vass_s na A sA)` and the codomain's sorting,
  instead of the paranoid `tProd .. : tSort s`.
- `type_LetIn` sorts the body's type under `vdef`. This is forced by the
  substitution congruence.
- `type_Proj` walks the parameters it records (`ctx_inst` against
  `ind_params@[u]`), carries the saturated field type's sorting (120) and the
  instance's consistency. The consistency premise is redundant; it is carried
  because `PCUICSubstCongr.v` sits below the typing boundary.
- **Fully applied inductives and constructors.** `tInd ind u args` and
  `tConstruct ind n u args` carry unannotated arguments. `type_Ind` and
  `type_Construct` walk the whole telescope and conclude at
  `tSort (ind_sort@[u])` and `cstr_node_type` respectively, so a saturated
  node's type is never a product. `type_of_constructor` is no longer the type
  of any term.
- **Constructors are typed in `arities_env Σ kn mdecl`**: Σ with the block
  declared and its constructors and projections stripped, as Lean's kernel
  does. `inds` and `arities_context` are gone, and a constructor type names its
  block. `globenv_size` counts constructors and projections, so recursion into
  `arities_env` decreases. `weaken_arities_prop_typing` is a theorem.
- **Positivity uses `no_ind_occ`** (occurrences are names now). A recursive
  occurrence must be at the block's abstract instance.
- `type_Case`: `indices_eq`, `sort_eq`, `no_eta` and `not_cofinite` in
  `case_side_conditions`.
- `wf_fixpoint` has `check_no_projections` (1.2).

Well-formedness at the recorded sort (2026-09-25/26):

- `wf_local` (`All_local_env`), `type_local_ctx` and `sorts_local_ctx` type a
  declaration AT the sort it records. Otherwise unicity of typing fails for
  every term built from the context.
- `on_def_type` types `dtype` at `dsort`.
- `subst_instance` moves `dsort`, and `closedu` tests it. Otherwise
  `closedu_subst_instance` is false.
- `on_one_decl` (one-step context reduction) keeps the sort.
- `urenaming` does not relate sorts.

Other:

- `type_Prim` commented out (16).
- `check_ind_sorts`: SProp subsingleton large elimination (1.1).
- `positive_cstr_arg`: `pos_arg_red` (section 2).

### 3c. Reduction and normalization

- **`whred1`**, a deterministic weak head reduction (19), is a sub-relation of
  `red1`.
  - `wh_iota` repaired (40); `wh_iota_irrel` added (59).
  - The rules read relevance through the declaration
    (`idecl.(ind_relevance)`, the fixpoint's recursive argument binder), not
    through typing.
  - The legacy and active weak head presentations were shown to coincide. Five
    ill-typed shapes (free rel, `tVar`, `tEvar`, undeclared constant, `tPrim`)
    were dropped, so progress takes a typing derivation.
- **`PCUICReduction.v` defects** (18): `red_iota_rel` had a reduction premise
  where `conv_iota_rel` has a typing one. That file is no longer built.
- **Deep normalization** (`Conversion/PCUICDeepNormal.v`, the computational
  relation, and `Conversion/PCUICNormalCertificate.v`, the certified one):
  - the computational relation has no typing premises, and every sort is an
    annotation it compares;
  - `dn_iota` and `dn_proj` compare the scrutinee's instance with the
    consumer's;
  - the irrelevant-match rules normalize the two tested types at the
    predicate's sort;
  - neutrals infer their types, and a match carries its indices so the
    irrelevant-match test is syntax directed;
  - sub-derivations are read at their own type (section 2).
- `positivity_step` (section 2) is a separate untyped reduction, used only by
  positivity.

### 3d. The conversion checker

The algorithmic conversion is now comparison of certified deep normal forms
(`normal_form_eqb`):

- soundness: `Conversion/PCUICNormalSound.v`, from `wf Σ`;
- completeness: `Conversion/PCUICNormalComparisonInduction.v`, under the
  assumptions of section 4. The proof places the two terms as arguments of a
  fresh neutral function of type `A -> Type₀` and uses application
  congruence.

The earlier `logrel-mltt`-shaped judgments (`PCUICConvCheck`, then the
`PCUICAlgoConv*` relation with `hcn_Case_irrel` and spine-carrying
`hcd_CoFix`) are deleted.

Their finding that survives is that the LEGACY `conv_ne` could not be complete:
`whne` counted irrelevant matches (`whne_tCase_irrel`, `whne_tCase_empty`) as
neutral, but `cn_Case` required a relevant inductive. So `False_rect B h`, with
`h` a proof of an empty irrelevant inductive, was not related to itself. Read
it at `8571bf412`.

### 3e. Outside the specification

- **A fourth conjunct in `usubst`** (9), `Syntax/PCUICInstDef.v`. This changes a
  definition of Matthieu's.
- **`make_projections`** takes the branch context separately (7), and its motive
  is lifted (8).
- **Guard contract** strengthened (1.8).
- **`positionR`** leaves `app_dom`/`app_cod` unordered: the machine never
  descends into the product an application duplicates.
- **Spines are computed from contexts** (`app_spine`), never stored. Store only
  what a typing rule's node must carry.
- **Executable checker** (`safechecker/theories`). The environment checker
  `check_template_kernel_environment` runs on Template syntax only, with
  annotated witnesses only in proofs. It is total, sound, and complete on
  erased well-formed environments. Positivity, projections, universe and
  elimination checks are included. The guard is the Template guard the checker
  is given (`TemplateGuardSpecification`, 1.9). The PCUIC guard is the instance the
  checker runs at: `structural_guard_checker` (decided by
  `structural_guard_dec`) or `accept_all_guard`, at which the checker's result
  is `wf` for the kernel without the guard condition, i.e. typing modulo
  termination; consistency is claimed only for the structural guard, at the
  level of PCUIC typing (`setmodel/`, see its [README](setmodel/README.md)).
  A consistency corollary for the checker's runs needs a structural Template
  guard (one coinciding with `structural_guard_checker`) and is left as a
  follow-up. The
  Template guard `direct_unguarded_template_guard`
  (`TemplateDirectUnguardedGuard.v`) decides `wf_fixpoint`/`wf_cofixpoint` on
  Template syntax and meets the direct checker's soundness contract at
  `accept_all_guard` (`direct_unguarded_guard_spec`, which needs `DeepTypeCtorInjStatement`: an
  application whose head is an inductive node is ill typed, and `trans` would
  confuse it with a longer node), not `TemplateGuardCoincide`. The OCaml
  drivers run it.

---

## 4. Where the development stands, 2026-10-21

### Proved

- **Unicity of typing**, `PCUICAnnotatedTypingUnique.typing_unique`, from `wf Σ`:
  two types of one term are related by a conversion `Chain`.
- **The conversion boundary**: `convSpec0_typing`,
  `Conversion_implies_typing` and `Cumulativity_implies_typing` (`wf Σ` and
  `DeepNormalizationIn Σ`).
- **Determinism of deep normalization**:
  - computational relation: `normal_derivation_determinism`, assuming nothing;
  - certified relation: under the assumptions below.
- **Comparison soundness**:
  - certified forms: `PCUICNormalSound`, from `wf Σ`;
  - computational forms: `comp_deep_normal_comparison_sound`, from `wf Σ` and
    `DeepTypeCtorInjStatement`.
- **Comparison completeness**: convertible terms with certified normalizations
  have equal forms. Also proved: normalization uniqueness, reduction
  invariance, context transport, retyping, substitution, and annotation
  invariance of application and projection.
- **Subject reduction pieces** that used to be premises: projected-field
  retyping, record eta instantiation, the irrelevant iota guard, and cofix
  projection reduct typing.
- **The direct Template environment checker** (3e).
- **Consistency** for the recursor-shaped guard `structural_guard_checker`, in
  every model of an intuitionistic set theory with universes
  (`setmodel/theories/ConsistencySpec.v`, `SupportedSpec.v`,
  `CheckerConsistencySpec.v`; see
  [setmodel/README.md](setmodel/README.md)).

### Assumed (the general completeness theorem's hypotheses)

| Assumption | Contract |
| --- | --- |
| `wf Σ` | The environment is well formed. |
| `DeepNormalizationIn Σ` | A typed term has a certified normalization at a supplied sort of its type (unary). |
| `DeepTypeCtorInjStatement Σ` | Two sorted weak head normal types related at a sort agree on their head; at products the domains convert at the comparison's sort and the codomains are related by a chain of conversions and lifts under the binder (1.5, 1.12 note 23). |
| `DeclarativeComparisonInjectivity Σ` | Injectivity of opaque neutral heads at positive types, and of coinductive constructors (section 2). |

Normalization is assumed, not proved.

### Other open statements

- The guard checkers are parameters, not assumptions: `GuardChecker` and
  `TemplateGuardChecker` are class arguments like `checker_flags`. Their
  contracts `GuardCheckerCorrect` (1.8) and `TemplateGuardCoincide` (1.9) are
  class hypotheses of the theorems that use them; `structural_guard_checker_correct`
  and `accept_all_guard_correct` prove the first for the two instances.
- `CacheChildrenReducedPositivityStatement` and
  `SaturatedValueReplacementStatement`
  (`safechecker/theories/{PCUIC,Template}PositivityOpenStatements.v`). Checker
  soundness does not depend on them.

### Retired

The 2026-09-14 inventory of open hypotheses (`hbeta`, `hCtorParams`, `gaps`,
`hNeTypeEq`, `hCoFixReindex`, `hRelExcl`, (O5), (O8), the whnf-layer
transitivity statements, `TypeCtorInjStatement`, `no_junk_at_ind`,
`NeutralAtProdStatement`, `DeepTypeSortAlign`, the let-free telescope
restrictions, and others) belonged to the legacy weak head and algorithmic
development. None of these names remains in the tree. The inventory is at
`6a9cc119f` (sections 4 to 6).

---

## 5. Plan: a one-context, almost untyped checker (`safechecker/theories/almost-untyped-template-checker/`)

The split checker (`TemplateConversionTwoContexts.v`) carries two contexts and
two types, and weak-head normalises a type at every node. Both sides are
treated symmetrically because the right operand's certificate lives in its own
context: `dn_normal_fun` normalises `u x` in `Γ, x:A_right`, at the domain of
the right type. The new checker keeps one context and no types at runtime,
like Lean's kernel. The work is in a separate folder, so the split checker and
its proofs stay untouched until the new one is proved.

### 5.1 Runtime algorithm

- State `(Γ, t, u)`; no types. Proof invariant: `∃ A B, Γ ⊢ t : A`,
  `Γ ⊢ u : B`, `A ≡ B`, with the types existential, as annotated terms are
  for the direct checker.
- Before any descent, decide whether `t` is a proof. `dn_normal_proof` is a
  leaf, so a congruence descent into proofs would have no measure.
- Weak head reduction, then compare heads: sorts, products, lambdas, and
  syntactic function eta (`λ` against anything else).
- Two other terms: if their type is an eta record, compare projections. This
  covers records without fields, whose certificate `dn_normal_record` says
  nothing about the neutral. Otherwise neutral congruence, arguments compared
  without types.
- Types are inferred only for these two checks, by the existing inference
  that does not check its input (`TemplatePartial.infer`).

### 5.2 Termination (the definedness half of completeness)

Order on (left certificate, right certificate), lexicographic, both
`certified_derivation`s from `DeepNormalizationIn`, which already holds in
every context and expands eta along the type:

- reducing the right operand moves to a sub-derivation of the right one;
- reducing or descending on the left moves to a sub-derivation of the left
  one, and the right one is obtained again:
  - product injectivity (`DeepTypeCtorInjStatement`) gives `A_left ≡ A_right`;
  - `context_conversion_typing` (`PCUICContextConversionTyp.v`) types the
    right operand in the left context;
  - `deep_type_normalization_in` gives the new right certificate.
- `λ` against a neutral and record projections land on sub-derivations
  because the normal forms are eta long.

Normal forms are compared up to `normal_form_eqb`, so a new right certificate
may differ from the old one up to universes. The order uses derivations only.

### 5.3 Correctness

- Soundness: each step is a `convSpec0` rule in the left context.
- Completeness: when congruence fails and neither the proof nor the record
  check applies, the terms are not convertible. The neutral injectivity
  statements (`DeepNeutralInjStatement`, `DeclarativeComparisonInjectivity`)
  are the relevant lemmas.
- Inference of an unchecked well-typed term returns a type convertible to
  its type.

### 5.4 Steps

1. **Algorithm without types (started).** `UntypedConversion.v`: requests
   `untyped_conv` and `untyped_neutral`, with whnf, inference and sorting
   imported from `TemplatePartial`; run with `computational_pfix`.
   Congruence on matches (predicate and branch contexts taken from the left
   operand) and on recursive blocks is included. `UntypedConversionTests.v`
   checks, by `vm_compute` on a bounded observation: distinct variables,
   proof irrelevance, beta, function eta, record eta in both directions and
   its failure on two record variables, a fieldless record, and congruence on
   matches and fixpoints. Still to do: cumulativity, and lets in the
   context. The singleton guard of an irrelevant match (the one comparison
   a local step asks for, `TemplateConversionPartial.p_case_step`) is served
   by this checker's own comparison, not by the split one.
2. **Soundness (started).** `UntypedConversionGraph.v` makes the local
   requests a `template_local_model` (so the generic reduction and inference
   lemmas of `TemplateConversionPartialProofs` apply) and gives an induction
   principle over the call graph: `returns_under P` is an execution whose
   recursive calls satisfy `P`, and `untyped_graph_ind` turns a step
   property proved under `P` into a property of every graph value, with
   inversion lemmas for the checker's combinators.
   `UntypedConversionSoundness.v` states the property carried: an accepted
   comparison of two terms typed in the same context at convertible types is
   a `convSpec0` conversion (`untyped_convertible`; the types must be
   convertible, because irrelevance is decided before any descent), a weak
   head normal form is a reduct, an inferred type is a type, an inferred sort
   is a sort. `untyped_sound` derives the theorem from the record
   `untyped_soundness_obligations`, one obligation per request kind (whnf,
   infer, sort, conversion step, neutral step), each of the form
   "`returns_under` the step implies the property". Neutral comparisons
   carry the stronger `template_heterogeneous_conversion` (a rigid head fixes
   the type, so no convertibility of the types is assumed). Discharged so
   far: the syntactic shortcut (`shortcut_sound`) and, in
   `UntypedNeutralSoundness.v`, the neutral step (`neutral_step_sound`) for
   variables, constants, projections and ordinary applications (head
   conversion plus argument conversions assembled by `type_ctor_inj_product_injective`
   and `reconstructed_application_conversion`) and for global applications
   (`global_application_sound`: an inductive or constructor head is compared
   by name and instance inline, `global_heads`, with no recursive call, so
   that the arguments are those of a saturated node; the right arguments are
   moved to the left instance by `ctx_inst_instances` and the telescope walk
   of `conv_Ind`/`conv_Construct` comes from `untyped_telescope_walk`);
   matches are in `UntypedCaseSoundness.v`/`UntypedCaseAssembly.v` and
   (co)fixpoints in `UntypedFixSoundness.v` (`recursive_block_sound`: the
   types compared as sorts give `recursive_contexts_conv`, the right bodies
   are read under the left block by `def_body_moved`, and `conv_Fix`/
   `conv_CoFix` take each side's guard and well-formedness from its own
   inversion). The conversion step is
   split into `conv_step` (shortcut, proof check, weak head normalisation of
   both sides) and `head_step` (the comparison of the two heads);
   `UntypedConversionStepSoundness.v` proves `conv_step_sound` (chaining
   the reducts with `conv_Trans`, the irrelevance verdict by `conv_PI`
   when the types are convertible) and `head_step_sound` for sorts; its
   `product_head_sound` proves the product case (domains compared as sorts,
   the right codomain retyped by context conversion, then `conv_Prod`);
   `lambda_head_sound` proves the lambda and eta cases: the comparison is
   read as one of the two eta bodies `eta_body` under the left lambda's
   binder, where a lambda side reduces to its body by
   `beta_step_comparison_injective`, and `eta_fun_conversion` concludes at
   that lambda's product, which the other side is typed at by uniqueness of
   types (`comparable_product`). `UntypedRecordSoundness.v` proves the
   default head: a left type that is a record with eta sends the checker to
   the projections, compared without types; `untyped_telescope_walk` rebuilds
   the typed telescope walk `conv_η_record` needs from the pointwise
   conversions, one field at a time (each field's two types are convertible
   by substitution congruence of the prefix), and anything else is the
   neutral comparison. The irrelevance verdict on two sorts is absurd
   (`irrelevant_sort_absurd`: a term typed at a sort has `super s` for the
   sort of its type, never `SProp`). `untyped_sound_from_steps` assembles
   the theorem from what is still assumed: `untyped_local_obligations` (the
   shared weak head, type and sort inference requests).

   Matches, step one (done): `case_branches` is a top-level loop and
   `UntypedCaseSoundness.v` reads an accepting run off into `case_facts`
   (instance verdict, pairwise accepted parameters, inversion indices,
   scrutinee, returns under the left `template_predicate_context`, and per
   branch the constructor, the left `template_branch_application` fields
   and the accepted bodies); `obligation_case` is now stated on
   `case_facts` only.

   Matches, step two (done): `UntypedCaseAssembly.v` proves
   `case_facts_sound`: the Template match is inverted (`trans_case_inv`),
   both sides' `inversion_tCase` data is identified by
   `declared_inductive_inj`, the parameter and index walk comes from
   `untyped_telescope_walk` after `ctx_inst_instances`, the scrutinees'
   types from `inductive_nodes_conversion`, the returns are compared at two
   sorts in the left predicate context (`template_predicate_context_source`,
   `predicate_context_conversion_from_spines`, `context_conversion_typing`),
   the sorts by `type_ctor_inj_sort`, and `case_comparison_assembled` closes.
   The one remaining obligation is `obligation_branches`
   (`untyped_case_obligations`): from the two `case_branch_typing`s, the
   walk, the instance and return conversions and `branch_facts`, produce
   `conv_branches`; this is the branch-context conversion
   (`template_case_branch_application`, `case_branch_context_eq`,
   `reconstructed_branch_context_conversion`) and the branch-type
   conversion (`case_branch_type_params_conv`) described below.

   Matches, step three (done): `branches_sound` walks the two
   `case_branch_typing`s with `branch_facts` (`translated_constructor`
   identifies the constructor behind the Template block,
   `template_case_branch_application` the fields with
   `inst_case_branch_context`, `reconstructed_branch_context_conversion`
   and `case_branch_context_eq` retype the right body in the left branch
   context). The two branch types are convertible in the left branch
   context by `branch_types_conv`: `case_branch_spine_params`
   (`PCUICConversionCongruence.v`) derives the spine hypotheses `ccp` and
   `hsub` from the two match typings, the predicate walk and the branch
   sortings, and `case_branch_type_params_conv` concludes. The match case
   is closed: `untyped_case_sound` has no obligation left (the facts carry
   both match typings and the sort comparison from `case_facts_sound`).
   The convertibility premise on the operand types is `comparable_types`:
   convertible at some sort, or both operands are sorts (needed for the
   domains of products, whose sorts may differ). Every comparison step is
   proved.

   Local requests (done). Weak head normalisation, type and sort inference
   are the split checker's own partial steps; the one comparison they issue
   (the singleton guard of an irrelevant match) is routed to the split
   comparison through a new request `untyped_split`, served by
   `TemplateSplit.step`. The local fragment of this checker's graph is thus
   the split checker's graph (`split_import_graph`, `import_graph`), and
   their soundness is the split checker's totality read through the
   functionality of that graph: `template_split_value_head_total` (new in
   `TemplateConversionSplitTotality.v`, from `DeepNormalizationIn` on a
   term whose type's sort is not `SProp`), `template_split_reader_total`
   and `template_split_sort_total` (`UntypedLocalSoundness.v`,
   `untyped_local_sound`). The whnf request is therefore sound only for
   relevant terms, which is how the step uses it (after the proof check).
   `untyped_checker_sound` is the soundness theorem with no obligation
   left, under `wf Σ`, `DeepTypeCtorInjStatement`, `DeepNormalizationIn`,
   `DeclarativeComparisonInjectivity` and the translation of the
   environment. The extracted checker keeps the split comparison for the
   singleton-guard path only.
3. **Termination and completeness**, by 5.2 and 5.3. Framework in place
   (`UntypedCompleteness.v`): the split graph transfers into this checker's
   graph (`transfer_split_tree`, indexed by the embedded request; a local
   child of a split tree is a local request, so `untyped_import` is the split
   importer composed with the split embedding and the local model names the
   target of each request), the local requests are total
   (`whnf_total` from the new `template_split_head_task_total`, `infer_total`,
   `sort_total`), the task order is well founded (`task_lt_wf`), and
   `untyped_complete` follows from `untyped_completeness_obligations`
   (progress on type and value tasks under the induction hypothesis). Tasks
   (`untyped_task`) compare two operands in one context whose types (and
   sorts) are distinct but convertible, as the arguments after a head
   agreement are; a type task carries two sorts.
   `UntypedCompletenessSteps.v` proves the value step (`values_complete`):
   shortcut, proof check (sorts of one type agree on being propositional),
   weak head reduction of both operands by their certificates, second
   shortcut; `true` answers are correct by soundness (`progress_of_answer`),
   so only existence and the completeness direction are proved by induction.
   `UntypedHeadCompleteness.v` dispatches the head step on the shape of the
   two Template heads (`head_step_complete`), proving the sort case
   (`sorts_complete`, by `type_ctor_inj_sort`). Open, as the fields of
   `untyped_head_case_obligations`: only the neutral branch
   (`case_neutral`, `untyped_neutral_case_obligations`); the eta-record
   branch is proved (`record_complete` in `UntypedRecordCompleteness.v`:
   a fresh certificate of the left operand at the inductive is a record
   node whose argument certificates bound the projections, compared by the
   telescope walk `record_walk_complete`), and the dispatch between them
   (`default_complete`) runs the record probe by totality and uses
   `DeepTypeCtorInjStatement` to relate the probe's inductive to the certificate's.
   `untyped_complete_from_neutral` assembles completeness from the neutral
   case alone.

   The neutral case (`case_neutral`, `UntypedNeutralCompleteness.v`) is
   proved up to two obligation records. At a product the left operand's
   fresh certificate is an eta node (`dn_normal_fun`), not a neutral one, so
   the outer lemma (`eta_descent`) descends through the eta expansions in an
   extended context `Γ,,,Δ`, working on the spine
   `mkApps (lift0 #|Δ| t) extra`; it ends either at a `dn_normal_neutral`
   node (`db_neutral`: positive type by `comparison_neutral_whnf_positive`,
   the right operand neutral too since the forms agree by
   `comparison_complete_observe`, agreement by
   `declarative_neutral_injectivity`) or at an eta record under products
   (`db_record`; unreachable now that the head step eta expands both
   operands at every product type, see below). The inner lemma
   (`neutral_complete`, strong induction on the size of the neutral
   certificate of the expanded spine) handles variables, constants,
   projections and ordinary application spines (`applied_complete`: head
   compared recursively through `untyped_neutral`, its soundness
   `neutral_answer_sound` plus `type_ctor_inj_product_injective` typing the next
   argument, arguments walked by `spine_walk` as value tasks whose
   certificates are brought back from `Γ,,,Δ` to `Γ` by
   `certificate_strengthening` and whose conversions are transported by
   `conversion_strengthening`, both via `certified_derivation_rename` and
   `rename_nf_eqb`). The shape fields `shape_case` and `shape_fix`
   (`untyped_neutral_shape_obligations`) are discharged:
   `UntypedFixCompleteness.v` (`fix_shape_complete`: the two blocks through
   `Untyped.recursive_block`, types and bodies as value tasks with the
   right body retyped by `def_body_moved`, bodies strengthened under the
   fixpoint context by `certificate_strengthening_ctx`) and
   `UntypedCaseCompleteness.v` (`case_shape_complete`: `case_heads_complete`
   mirrors the soundness assembly `case_facts_sound`/`branches_sound`:
   instance, parameters and indices by `telescope_walk`, scrutinee as a
   value task from a certificate rebuilt with `dn_normal_neutral`, return
   under the left predicate context by `type_certificate_strengthening_ctx`,
   branches by `branches_walk`; the lifted predicate/branch contexts are
   identified with lifted contexts by `rename_case_predicate_context` and
   `rename_case_branch_type`). `neutral_shapes_complete` packs them and
   `untyped_complete_from_tops` states completeness from the
   `untyped_neutral_top_obligations`. Those are discharged in
   `UntypedGlobalCompleteness.v`: `top_ind`/`top_construct` compare
   saturated inductive and constructor nodes (`ind_complete`,
   `construct_complete`; completeness through `type_ctor_inj_ind_left` and the
   pairwise argument soundness `deep_args_sound_pairwise`), and `top_cofix`
   runs the eta descent with a cofixpoint spine as left operand
   (`descent_head`, bottom `db_cofix`) and closes with the coinductive
   head injectivity (`cofix_heads_complete`, `cofix_shape_complete`).
   The eta record gap (two distinct neutrals at `A -> unit` are made
   convertible by `conv_η_record` while `neutral_step` answered `false`)
   is closed by the checker itself: `Untyped.head_default` infers and
   reduces the left operand's type and, at a product, compares the eta
   expansions of both operands under the binder (`conv (vass na A :: Γ)
   (mkApps (lift 1 0 t) [tRel 0]) (mkApps (lift 1 0 u) [tRel 0])`), so the
   neutral comparison is only ever reached at a non-product type and the
   record comparison is reached at an eta record below any number of
   products. Soundness is `product_default_sound` (via `eta_sound`),
   completeness reuses `eta_complete` in `default_complete`; the neutral
   obligation `case_neutral` now carries `H <> tProd …`, `eta_descent`
   is parametrised by a proposition `viaProduct` that `db_record` requires
   and that the top-level calls instantiate with `False`. The final
   statement is `Theorem untyped_complete` (`UntypedGlobalCompleteness.v`),
   with no remaining hypotheses besides the section context.
   Design notes kept from the plan: `Untyped.neutral_step` recurses on
   the head of a projection or of an application spine (a smaller
   `nj_neutral`) and compares arguments, case data and fixpoint blocks as
   values (`untyped_conv`, bounded by `hi_ih` since their forms are
   sub-forms); the completeness direction uses
   `declarative_neutral_injectivity hComparison.(comparison_neutral_injectivity)`
   on `t ≡ u` with both `whne`, yielding `declarative_neutral_agree`
   (`dna_rel`, `dna_const` with instance comparison, `dna_app` with
   convertible domains/codomains/heads/arguments, projections, cases,
   fixpoints), which supplies the recursive calls' premises. Application
   spines: `trans (mkApps h args) = T.tApp (trans h) (map trans args)`
   (`spine`, `ordinary_application_origin` in `UntypedNeutralSoundness.v`),
   nested `dn_neutral_app` nodes give each argument's certificate at the
   domain of the head's product; the argument walk is the product-telescope
   analogue of `record_walk_complete`. Global heads (`global_heads`) compare
   inductive/constructor names and instances inline. `pure None` answers
   (casts, lets, evars, primitives) cannot arise from `trans` of a typed
   term. There is no type task: a type is compared as a value at its
   sort, with `deep_normal_typed_at_sort` relating the certificates, and a
   value task only requires comparable types (convertible, or two sorts),
   as soundness does. Products and
   the three lambda/eta branches are proved (`prods_complete`,
   `eta_complete`, `lambda_complete`: the reduced left operand is
   normalised afresh at the product the algorithm descends with, which
   `comparison_complete_observe` relates to the parent's certificate), and
   so are the pairs answered `false` (`mismatch_complete`: the two normal
   forms agree, and a form is a sort or a product exactly when its term is,
   `whnf_form_shape`). The measure is the size (`nf_size`) of the
   left operand's normal form alone (`task_size`): a child's left certificate
   is re-obtained in the algorithm's context where that differs from the
   parent certificate's (a lambda's own domain instead of its type's), and
   `joint_comparison_induction` makes normal forms agree across convertible
   contexts (`normal_form_eqb_size`), so the child's form is the parent's
   sub-form up to `normal_form_eqb`. Tasks carry only the left certificate;
   the right operand's is re-obtained in each step.
4. **Lazy delta.** Lean compares `c a` with `c b` before unfolding `c`. The
   certificate of `c a` need not cover `a`, so speculative comparisons are not
   bounded by 5.2. The structural argument oracle now follows matching lambda
   bodies and constant application spines to arbitrary syntax depth; this
   recursion performs no reduction and terminates on the original syntax.
   Other shapes and failed probes delegate to an independently certified base
   comparator. The outer head loop separately decreases retained head work
   when unfolding. Reduction within the base comparator does not restart the
   structural oracle. Full speculation would need strong normalisation, which
   is not assumed.
5. **Cheaper relevance** — done. `Untyped.template_relevance` reads a
   term's relevance off its annotations as Rocq's `relevance_of_term` does
   (binder of a variable, declaration of a constant, inductive of a
   constructor, the case's mark, the projection's declaration, the
   fixpoint's definition; applications and casts take their head's), and
   `is_proof` matches on it instead of inferring and sorting a type.
   `UntypedRelevance.v` proves `relevance_typed` by induction on typing: the
   computed relevance is that of the sort of any type of the term (two sorts
   of one type agree by `type_ctor_inj_sort`; projections go through
   `on_projection`'s `on_proj_sort`/`on_proj_relevance` on the smashed
   fields), hence `is_proof_typed`, which the soundness (`conv_step_sound`)
   and completeness (`values_complete`) of the value step use in place of
   the old inference unfolding.
6. **Switch** the direct environment checker to this conversion once 2 and 3
   are done, and compare on the arena perf suite.

## 6. Primitive values in the executable checkers (branch `primitives`)

Done, on the branch `primitives`. The branch restores `type_Prim`/`conv_Prim`
in PCUIC (as in MetaRocq) and gives every executable checker genuine
primitive support, in the stages below; nothing is merged into
`fully-annotated-syntax` yet.

1. **Normal forms and certificates** (`pcuic/theories/Conversion/`): the
   forms `nfPrimInt/Float/String/Array`, the rules `dn_whnf_prim`,
   `dn_normal_prim_*` (the array's type as an `nj_type`, default and values
   as `nj_normal`/`nj_prims` at that type), the `normal_form_eqb`, `nf_size`
   and renaming clauses, soundness by `conv_Prim`, completeness through
   the opaque head `doh_prim` and the agreement `dna_prim` of
   `DeclarativeComparisonInjectivity`, and the primitive cases of the
   comparison induction, the determinism proofs and the computational
   (`PCUICDeepNormal`) system.
2. **The checkers read the retroknowledge**: `template_universe_comparison`
   carries it (`template_universes Σ`), the split checker infers literal
   types from it (`p_infer_step`) and compares two literals in
   `TemplateSplit.neutral_step` (scalars by equality, arrays by universe,
   type, default and values), with the view `template_split_prim_view`
   (`TemplateConversionSplitValues.v`) mirroring the literal step
   `try_origin_prim_optional` of the PCUIC typed attempt checker
   (`PCUICSafeConversionView.v`). The direct term checker infers literals
   (`direct_scalar_literal`, `direct_array_literal`), sound and complete.
   The untyped checker compares literals in `neutral_step` with the
   matching soundness and completeness cases.
3. **Well-formed retroknowledge instead of an empty one**: the class
   `RetroknowledgeWellformed` (`pcuic/theories/PCUICPrimitiveFree.v`: every
   registered primitive constant is declared with the expected invariants)
   replaces the former `PrimitiveFree` assumption everywhere. The kernel
   environment check establishes it (`TemplateDirectEnvCheck.v`: a
   registered constant must have the exact Template shape, elaborated by
   hand to the PCUIC declaration), the declaration walks carry it as an
   invariant, and the inductive workers get it for the arities
   environment by `retroknowledge_wellformed_arities_env`.
4. **Export and the set model**: the exporter emits `EUnsupported` on
   primitives (the pipeline tests exportability at run time) and the model
   has no interpretation for them; the model keeps its explicit
   empty-retroknowledge premise.

Safechecker side of note 44: the principal readers (TemplateConversionPrincipalReaders.v) claimed that the principal type of a neutral weak head reduces to the neutral's certified type at its sort. That is false for a lowered neutral, whose principal type only reaches the lift `tUp s s' (tInd ..)`. Restated: `template_model_reader` and `template_principal_trace` now return the exposed type `W` and its sort through `principal_exposure W A s0 s` (either `W = A` at the same sort, or `A` is an inductive and `W` is its lift); `principal_projection` and the model field `reader_projection` accept any exposure `W` with `strip_ind_up W` the inductive, which the Template models discharge since the translation erases lifts (`principal_trans_strip`). `staged_certified_neutral_reader` and `template_split_certified_neutral_reader` carry the same exposure. No checker or rule change.

**Note 45 (internal restatements for the relevance premise, and a STOP: the split readers are false at lifts, 2026-11-07).** Restatements, no rule or assumption change: (1) every `earlier_heads` hypothesis of the split totality (`TemplateConversionSplitTypes.v`, `TemplateConversionSplitValues.v`, `TemplateConversionSplitTotality.v`) and the `earlier` hypotheses of `template_split_retained_stopped_head` (SplitNeutrals) and `template_split_retained_stopped_type` (SplitTypes) take `is_relevant typing Σ Ξ T`, as `template_partial_head_call_progress` requires; it is supplied from sorted typings and non-SProp sorts (`nonproof_relevant`) or, for types, from `type_Sort` (`sort_relevant`). (2) `template_split_type_query_graph` takes a typing at a sort, `template_split_subject_head_graph` takes the relevance of its type, and `template_split_head_task_total` and `whnf_total` (`UntypedCompleteness.v`) take `is_relevant typing Σ Γ A`; their callers (`UntypedCompletenessSteps.v`) have the non-SProp sort. (3) The guard case of the joint induction reads the restated type agreement of note 43 through `chain_conversion_at_sort` and `template_type_forms_verdict`. (4) `template_split_reader_sort`, `_product` and `_inductive` no longer use the removed `typing_types_comparison`; they go through `typing_unique` and `chain_lagree`, and the inductive reader allows the exposed type to be an inductive under one lift that `trans` erases.

STOP: `template_split_reader_total` (and `template_split_sort_total`) are false with lifts. `template_split_reader_complete Γ t` asks for `X` with `Γ ⊢ t : X` and the split inference on `trans t` returning `trans X`. Take Σ declaring `nat`, the empty context and `t = tUp Set Type1 nat`, typed at `tSort Type1` only up to a Chain (`type_Up`, `typing_unique`). The inference sees `trans t = nat` and returns `Set`. A PCUIC `X` with `trans X = Ast.tSort Set` is `tSort Set` or a lift tower over it, and a Chain from `tSort Type1` to either collapses (`chain_sorts_collapse`, `chain_lagree`) to a conversion of `tSort Type1` with `tSort Set`, false in a consistent Σ. The same happens for `template_split_sort_complete` at `A = tUp Set Type1 nat` (`s = Type1`, read `Set`), and for products whose domain is such a lift (the read product sort is computed from `Set`). These readers feed `infer_template_conversion_split_independent_total`, hence `completed_direct_conversion_contract` (`TemplateDirectConversionModel.v`) and the kernel environment roots, and also `nested_source_sort_total` and the untyped checker's local soundness. The inference computes principal types of erasures (ruling 26), which lie below the PCUIC types by lifts, so the readers must be restated up to lifts, for instance: the read type is the type of an elaboration `t'` with `trans t' = trans t`, and every type of `t` is reached from it by raising (relevance preserved by `leq_sort`); the sort reader returns `k` with `leq_sort k s` and the same relevance. That needs a new relation "below by lifts" between PCUIC types and lemmas relating elaborations of one erasure, and the consumers (the independent inference conversion and the direct conversion contract) must be reproved from it. This is a design choice on the readers that the kernel roots rest on, so it is left to you. `template_split_reader_total` currently fails at its `tUp` case (the case pattern lacks the `tUp` branch).

**Note 45a (STOP, 2026-11-07: the ruled comparison of inferred types up to cumulativity is incomplete; nothing applied).** The user's ruling (option 1) is to compare the two inferred types up to cumulativity in either direction and then compare the terms at the larger type. Two findings, before any code change.

(1) There is no `pb` threading to reuse on the algorithm side. `TemplateSplit.step` and its requests (`template_split_request`, `TemplateConversionTwoContexts.v`) carry no `conv_pb`; the sort case of the comparison calls `template_sort_compare`, which is an equality test in every instance (`TemplateConversion.v` 54, 68), and `template_universe_comparison` has no `leq` field. On the PCUIC side `convSpec0` keeps a `pb` index only for compatibility: its comment (`PCUICCumulativitySpec.v` 885) says every universe comparison uses equality, also at `Cumul`. So the change needs a new `leq` field in `template_universe_comparison` (and in every instance, including the extraction) plus either a `pb` threaded through the split checker or a separate cumulativity procedure for types, with a new PCUIC relation (`Raise`) as its specification, since `convSpec0 Cumul` cannot serve.

(2) Counterexample to completeness of the new comparison, even when both terms have the same type. Take Σ declaring `nat` and monomorphic levels `u`, `v`, `w` with `Set < u`, `Set < v`, `u <= w`, `v <= w` and no constraint between `u` and `v`. Let `t = tApp (fun T : Type@{u} => tUp u w T) (tUp Set u nat)` and `t2 = tApp (fun T : Type@{v} => tUp v w T) (tUp Set v nat)`. Both have type `tSort w`, and both reduce (beta, then the lift composition `tUp u w (tUp Set u A) = tUp Set w A`) to `tUp Set w nat`, so they are convertible at `tSort w`. Their erasures are `(fun T : Type@{u} => T) nat` and `(fun T : Type@{v} => T) nat`, whose inferred types are `Type@{u}` and `Type@{v}`, comparable in neither direction, so the new algorithm answers `false`. With linearly ordered levels two types below a common type are always comparable (they are arities with convertible domains, or equal after erasure), so the failure needs incomparable levels.

(3) Even with the comparison in place, the contract `direct_model_conversion_total` cannot keep its current statement (answer `true` iff `t` and `u` are convertible at the type `A` of `t`, for `u : B` arbitrary): `t = tUp Set Type1 nat : Type1` and `u = (fun T : Type2 => T) (tUp Set Type2 nat) : Type2` are accepted (inferred `Set` and `Type2`, comparable) but `u` has no type reachable from `Type1`, so they are not convertible at `Type1`. The contract has to be restated as well (for instance up to elaborations of the two erasures), and with it `direct_erasure_typing` and its consumers.

A possible repair, for you to decide: accept two inferred types when they agree up to the sorts in arity conclusions (convertible domains, conclusion sorts of the same kind, so the same relevance), and compare the terms at either one; the comparison only reads the type for relevance and eta, which agree. This covers (2), but is still a change of algorithm and of the conversion contract.

**Note 45b (STOP, 2026-11-07: the ruled repair of note 45a is not reachable from the homogeneous value comparison; nothing applied).** The ruling: in `infer_template_conversion_split` accept the inferred types `X` (of `t`) and `Y` (of `u`) when they agree except for the final sorts of their arities, with the same relevance, then run `split_compare Γ X s Γ Y r t u`, and read answer `true` as `t ≡ u : A` whenever `u : A`. I believe the repaired algorithm and the restated contract are true (no counterexample found: completeness needs only `Chain` between domains, which follows from `Raise X A` and `Raise Y A`; at sort types the step `compare_step` reads `X` only through the `SProp` test on `s` and the failed product and record tests, and then issues the same requests `head t`, `head u`, `types`, `neutral` as at any other sort). The STOP is about the proof, which cannot go through `template_split_value_total` as the plan assumes.

(1) `template_split_value_total` (`TemplateConversionSplitTotality.v` 1149) speaks about the request `split_compare (trans P) _ (trans Y') _ (trans ℓ) (trans r)` built from a `view_problem` whose two terms `ℓ`, `r` are both typed at `P` (`problem_left_typed`, `problem_right_typed`), with an origin in which the same `r` is typed at `Y'` (`view_problem_origin`, `PCUICSafeConversionView.v` 1802). For the repaired call we need `trans P = trans X`, `trans Y' = trans Y`, `trans ℓ = trans t`, `trans r = trans u`.

(2) Counterexample to the existence of such a problem, with the levels of note 45a (2) (`Set < u`, `Set < v`, `u <= w`, `v <= w`, `u`, `v` incomparable): `t = (fun T : Type@{u} => tUp u w T) (tUp Set u nat)` and `u0 = (fun T : Type@{v} => tUp v w T) (tUp Set v nat)`, both of type `tSort w` and convertible there. The erasures are `(fun T : Type@{u} => T) nat` and `(fun T : Type@{v} => T) nat`, so `trans X = Ast.tSort u` and `trans Y = Ast.tSort v`. Any `P` with `trans P = Ast.tSort u` is `tSort u` under lifts, whose elements are those of `tSort u`. Any `r` with `trans r = trans u0` is an application of a lambda with domain `Type@{v}` (up to lifts) to a body `T` under lifts, so every type of `r` is `Chain` related to `tSort k` with `v <= k`, possibly under outer lifts; `r : P` would give a `Chain` from `tSort k` to `tSort u` (`typing_unique`), hence `k = u` (`chain_sorts_collapse`) and `v <= u`, false. The symmetric choice (`trans P = Ast.tSort v`) fails the same way. So no homogeneous problem matches the request, at either inferred type, and the value comparison theory (every `view_problem` lemma, the joint induction `template_split_joint_induction`) says nothing about this request.

(3) The same obstruction appears one level down for arities: a simulation between the request at `X` and a homogeneous request at `P'` (the weak head arity spine of `X` with its final sort raised) keeps the contexts equal, but needs `r : P'` and, through the origin, the same `r : Y`; when the final sorts of `Y` and `P'` differ these two types of one term are not `Chain` related, contradicting `typing_unique`.

What the repair needs, for you to decide (each is a change to the specification structure of the core value comparison, not a reproof): (a) generalize `view_problem_origin` (and the left side symmetrically) so that the origin types an elaboration of `problem_right` (a term with the same erasure) rather than `problem_right` itself, with origin and problem types related by `Raise` (equal up to arity final sorts of the same relevance) instead of `Chain`; every consumer of `origin_right_typed` (96 occurrences, mostly `TemplateConversionSplitNeutrals.v`, `TemplateConversionSplitValues.v`, `PCUICSafeConversionView.v`) would have to transport sub problems across elaborations with `template_erasure_agreement` and `erasure_coherence`; or (b) drop `problem_right_typed` and restate the value agreement as "`true` iff `ℓ ≡ r : P` whenever `r : P`" for the whole joint induction (244 uses of `problem_right_typed` in `PCUICSafeConversionView.v` alone); or (c) keep the homogeneous theory and make the algorithm compare at a type where a homogeneous problem exists, for instance the weak head arity spine of `X` with the final sort replaced by the supremum of the two final sorts; this needs a new PCUIC lemma that a term typed at `A` has an elaboration typed at every arity between its inferred arity and `A` (lifts pushed under lambdas), plus elaborations of `u` whose domains convert (not only `Chain`) to those of `X`, and it is a further algorithm change beyond the ruling. Root theorem statements (`isconv_template_split_total`, `isconv_template_split_iff`, `isconv_template_iff`, the two kernel environment roots) would be unchanged under (a) and (b) if the homogeneous case is kept as a special case. Steps 1 to 4 of the plan were not started: the shape of the restated reader (which elaboration it returns, and whether it returns `Raise` or an elaboration typing) depends on this choice.

RULED (c) (2026-11-07): the comparison runs at the arity of `X` with its final sort replaced by the supremum of the two final sorts, through a homogeneous value problem built from a new PCUIC lemma (elaborations typed at every arity between the inferred type and the given type, lifts pushed under lambdas, domains converted to those of the chosen arity). Started in `PCUICArityRaise.v` (relation `Raise`, chain absorption, relevance, and `sort_elaboration` for the empty telescope); see note 45c.

**Note 45c (findings while starting ruling (c) of note 45b, 2026-11-07; one decision taken, one blocker outside this ruling).**

(1) Decision: the conversion contract becomes homogeneous. `direct_model_conversion_total` and `infer_template_conversion_split_independent_total` quantify over `u : B` for an arbitrary `B`. For such inputs a homogeneous problem at the supremum arity need not exist: `Γ = [f : nat -> Type@{u}; g : nat -> Type@{v}]` with `u`, `v` incomparable. The inferred types agree except for their final sorts, so the comparison runs at `nat -> Type@{c}` with `c` the supremum, but every elaboration of `f` is `f` itself (a lift only applies to a code, and a `Chain` between arities with a nonempty telescope keeps the final sort), typed only at `nat -> Type@{u}`. The algorithm terminates there (answer `false`), but the homogeneous value theory cannot show it. The contract is therefore restated as: `t : A`, `u : A`, `A : tSort s` give a defined answer with `answer = true <-> t ≡ u : A`. With both terms at `A` the supremum lies below the final sort of `A`, so the lemma applies. Consumers: `direct_check` compares two types whose sorts may differ; it lifts both to the supremum sort (`sort_elaboration`), whose erasures are unchanged. `nested_typed_uniform_total` runs the i-th comparison only after the earlier ones answered `true`, so the argument has the parameter's type up to conversion; its hypothesis is restated that way. No root theorem changes.

(2) Blocker, not caused by ruling (c): `check_template_kernel_environment_complete` stays false until ruling 26's checks up to cumulativity are implemented. Counterexample (note 26 (i)): `d_simple : Type := nat`, whose PCUIC body is `tUp Set Type1 nat`. `direct_check` compares the inferred type `Set` with `Type1` by conversion; under ruling (c) their inferred types `Type1` and `Type2` agree except for the final sort, and `Set` and `Type1` are not convertible at the supremum, so the declaration is rejected. `direct_check_accepts` is false for lifted bodies for the same reason. Ruling 26 needs a `leq` field in `template_universe_comparison` and a `pb` threaded through the split requests (note 45a (1)); neither exists. Plan steps 3 (recheck of the completeness root) and 5 (tests `d_simple`, `d : nat -> Type := h 0`) cannot succeed before that.

(3) Shape of the remaining lemma. For a nonempty telescope, raise the reader's elaboration `t0 : X` by pushing the lift under lambdas, let bodies and the head of a beta redex spine, updating the codomain annotations and sorts of the `tLambda` and `tApp` nodes on the way. At a rigid head (variable, constant, case, fixpoint, projection) the final sort cannot be raised, and the lemma needs that it already equals the final sort of the given type: the types of two rigid terms with equal erasures are `Chain` related (`erased_type_chain` for motives and fixpoint types, `erasure_coherence` for arguments). The simplest route is to fold this property into the restated reader (`template_split_reader_total`), whose rigid cases already type `t` itself at `X`.

**Note 46 (decisions taken while implementing ruling 26, 2026-11-07; for review).**

(1) The direct checker cannot keep computing types by substituting the raw arguments once arguments are checked at Cumul. Counterexample: `h : nat -> nat -> Set`, `P : (nat -> Type) -> Type`, `Q : forall F : nat -> Type, P F -> Type`, and the raw term `Q (h 0) p`. The check of `h 0` against `nat -> Type` succeeds at Cumul, and substituting the raw argument gives the expected type `P (h 0)` for `p`. No PCUIC term erases to `P (h 0)`: the argument of `P` must have type `nat -> Type`, a lift applies only to codes, so every elaboration of `h 0` at that type is an eta expansion `fun x => tUp Set Type (h 0 x)`. The specification `direct_inference_spec` (`trans T = A`) is then false, and the conversion contract, stated on translations of typed terms, says nothing about `P (h 0)`.

Decision: the checker elaborates. A check at Cumul returns the Template elaboration of the checked term, and application types substitute elaborations. The elaboration is the erasure of the PCUIC elaboration of ruling (c) of note 45b: unchanged when the types are convertible or differ by a sort, pushed under lambdas, let bodies and the head of a beta redex spine, and eta expanded only at a rigid head (variable, constant, case, fixpoint, projection). The inference specification keeps `trans t = E` and `trans T = A` exactly, for the returned elaboration `E`, which is related to the input by the readback relation of ruling 26. The conversion contract and the four roots' conversion statements keep exact translations. Guard and positivity run on the elaborations, so `TemplateGuardCoincide` is used unchanged; completeness needs that on translations of well typed PCUIC terms the elaboration returns its input. That holds because eta fires only at rigid heads, whose PCUIC types are their principal types up to `Chain`, so the comparison there is a conversion. The kernel still returns its input environment.

(2) Cumul is implemented as one layer over the Conv split requests rather than as a `pb` field of `split_compare`. Every Cumul comparison of ruling 26 compares two types, and at Cumul only the heads of those types differ (sorts by `leq_sort`, products by Conv domains and Cumul codomains); everything below a head is Conv. The layer heads both types with `request_whnf`, decides sorts with the new `template_sort_leq` field of `template_universe_comparison`, recurses into codomains, and otherwise issues the Conv type comparison. This is the same algorithm as a `pb` threaded through the split requests with `pb = Cumul` set only at the top of a type comparison, and it leaves the split theory (`template_split_joint_induction` and its consumers) at Conv. `isconv_template_split_total`, `isconv_template_split_iff` and `isconv_template_iff` keep their Conv wording.

47. **Readers restated up to elaboration (follows note 45).** `template_split_reader_complete Γ t T` now says: there are `t'` and `X` with `trans t' = trans t`, `t' : X`, `Raise Σ Γ X T` and the inference graph of `trans t` answering `trans X`. `template_split_sort_complete Γ A s` says: there are `A'` and `k` with `trans A' = trans A`, `A' : tSort k`, `leq_sort k s` and the sort graph answering `k`. Both are indexed by the source type, so the lift case is `raise_up` on the reader of the lifted code. Binder cases rebuild the node with the inferred caches: a product takes the elaborated domain `A'` (related to `A` by `erased_type_chain`, the codomain moved with `normal_ctx_move_vass_chain`) and raises by `raise_sort` with `leq_sort_product_mon`; a lambda keeps its domain and raises by `raise_prod`; a let raises by `raise_substitution` with `subslet_def_tip`; an application reads the head product with `raise_prod_target` and `raise_prod_inv`, retypes the argument along the domain chain, and raises the codomain instance. Projections keep the source term, since a raise into an inductive is a chain (`raise_ind_chain`). The new PCUIC lemmas live in `PCUICArityRaise.v` (sections `RaiseInversion` and `RaiseTargets`). Module `TemplateConversionTwoContextsReaderTotal` of `TemplateConversionSplitTotality.v` compiles with these statements.

   Not yet done: the rigid-head property of note 45c (3) is not folded in. Its correct form is weaker than "a rigid head has a chain": a variable or constant whose type is a sort is raised by `tUp` without changing its erasure. The usable form is "at a rigid head, the raise never descends into a product codomain" (only `raise_chain` or `raise_sort` at the top), which is exactly what lets the value phase of ruling (c) build elaborations without eta.

   Consequence for `infer_template_conversion_split_independent_total`: with the current algorithm (Conv comparison of the two inferred types, then a value comparison at the left type) the homogeneous statement is false (note 45a), so the consumer cannot be reproved until ruling (c) is implemented in `infer_template_conversion_with`. Plan: replace the Conv type check by a join of the two inferred types (whnf both; at two sorts of equal relevance take the supremum; at two products Conv-compare domains and join codomains under the left domain; otherwise Conv-compare and keep the left type), take the sort of the join, and run `split_compare Γ J sJ Γ J sJ t u`. Proof obligations: (i) join soundness, a PCUIC `P` with `trans P = J`, `Raise X P`, `Raise Y P`, and `Raise P A` when both `X` and `Y` raise to `A`; (ii) join completeness from `Raise X A`, `Raise Y A`; (iii) eta free elaborations `t'' : P`, `u'' : P` with the erasures of `t`, `u`, from the rigid-head property; (iv) `t ≡ u : A` iff `t'' ≡ u'' : P`, the forward direction by `tUp` congruence and `erasure_coherence`, the backward direction needing injectivity of `tUp` under conversion (`dtca_Up` of DeepTypeCtorInjStatement after deep normalization).

48. **The join of two inferred types (step 1 of note 45b (c), decided).** `infer_template_conversion_with` now infers both types, joins them after whnf, infers the sort of the join and runs one homogeneous `split_compare` at it. Two sorts join by family, not by relevance: `Type u` and `Type v` give `Type (sup u v)`, `Prop` with `Prop` and `SProp` with `SProp` give themselves, any other pair is disjoint (`Some false`). The reason is that `leq_sort` never relates `Prop` to `Type`, so a relevance-based join would produce a type that is not a common upper bound. Products compare their domains by conversion and join their codomains under the left domain; any other pair of heads is compared by conversion and keeps the left head. The PCUIC mirror is `sort_join` with `sort_join_lub` in `PCUICArityRaise.v`.

   Proved so far for the completeness of this pipeline: `raise_conversion` (`PCUICRaiseConversion.v`): if `Raise P A`, terms `x'', y''` at `P` and `x, y` at `A` with equal erasures satisfy `x'' ≡ y'' : P` iff `x ≡ y : A`. Its backward direction at a sort is injectivity of `tUp` under conversion, obtained from a chain raise, conversion, lower and `chain_conversion_at_sort`; it needs no new assumption. Also `raise_from_sort`, `raise_sorts_bound`, `raise_prod_source`, `raise_weakening`, `raise_prod_codomain`.

   Open (the main remaining obligation, note 45c (3)): eta-free elaboration. The value comparison runs on `trans t` at the join `J`, so the proof needs `t'' : P` with `trans P = J` and `trans t'' = trans t`. `raise_elaboration` does not give this (it eta-expands). The needed statement is an interpolation: from `t : T`, `t' : X`, `trans t' = trans t`, `Raise X P`, `Raise P T`, build `t''`. At a lambda or let the raise is pushed into the body; at a rigid head the raise from `X` to `T` is a chain or a top-level sort raise, so by antisymmetry of `Raise` the raise to `P` is too. The hard case is a beta-redex head, where the body's type is only related to `P` after substitution; the statement then has to be closed under substitution of the redex arguments.

## 49. Interim types comparison in direct_check (decided, to review)

Under the homogeneous contract of note 45c (1), `direct_conversion_contract`
keeps `direct_model_conversion_total` for two terms of one type and gains
`direct_model_types_total`: two types X : tSort a and Y : tSort b give a defined
inferred comparison whose `true` answer yields a Chain X Y (soundness only).
It is proved generically (`infer_template_conversion_backend_types` in
TemplateConversionSplitInferred.v) by lifting both types with tUp to the join
of a and b; when the sorts have no join, the inferred sorts lie in different
families and the join of the inferred types answers false. direct_check uses
it until the Cumul check of note 46 replaces it (step 5); completeness of the
kernel stays blocked on that check, as note 45c (2) says.

## 50. Split test fixtures: predicate contexts, and the PCUIC attempt halves

Decision taken while fixing TemplateConversionSplitTests.v. The view case
fixtures in PCUICSafeConversionViewTests.v were ill-typed under the current
rules: their predicates and branches had empty pcontext and bcontext, while
typing requires them to agree up to names with ind_predicate_context and the
constructor's branch context, and view_case_scrutinee applied a Box whose
parameter was a sort of the wrong level. The fixtures now carry the right
contexts (and view_case_function_context binds the parameter), so the split
checker answers every one of the 115 examples by its graph.

The fixtures that case on the one field record view_record_ind are still
vacuous in principle, since typing forbids matches on records; they only
exercise the comparison and are kept as such.

Thirty two examples (29 on family_attempt_answer, 3 on
family_complete_answer, all from the paired guard section on) also asserted
the legacy PCUIC attempt's answer by reflexivity. That answer does not reduce:
reflexivity fails, and lazy and vm_compute both exceed 200 and 540 seconds on
the first of them. No PCUIC attempt source changed since these examples were
last edited, so the failure is older than this branch's work; it was hidden
behind the earlier fixture failure. I dropped those PCUIC halves and kept the
split halves, which are the checker under test. To revisit with the
UntypedSafeChecker leftovers of step 7 if the PCUIC attempt is to stay
executable.

Rechecked 2026-11-08 (r67). I restated the first removed half,
`split_attempt_distinct_dependent_guards`, in a scratch file with the same
section assumptions and proved it by `vm_compute; reflexivity`. The run
aborts with "out of memory" under the 48 GB cap before the 900 second
timeout. The attempt still does not reduce: `try_isconv_term_view_congruence`
recurses on accessibility evidence and threads the squashed typing
certificates, so closed evaluation has to unfold proof terms of the
well-founded order. That is a property of the PCUIC attempt, not of the
fixtures. The 32 halves stay removed; the split halves still check the
same answers.

## 51. Positivity reduction and lifts: the fixpoint's recursive relevance, and lifted spine heads

Decisions taken while repairing TemplateDirectPositivityReduction.v (the
pre-existing failure at line 82), which the nested positivity files of step 1
depend on.

(a) Specification change, small. `fix_recursive_relevance`
(`pcuic/theories/PCUICPositivityReduction.v`), which gates the positivity
fixpoint unfolding `pos_fix`, now reads the binder from
`strip_up d.(dtype)` instead of `d.(dtype)`. This is how typing reads it
(`check_one_fix` strips the root lift) and how the Template side reads it
(`template_fix_relevance` sees the erased type). Before, a fixpoint whose
declared type is a lifted product, for instance
`tUp Type0 Type1 (forall n : nat, P n)`, is well typed, its Template
readback unfolds at a relevant constructor argument, and the PCUIC positivity
reduction had no step, so the template reduction was not reflected. The
change only adds positivity steps at such fixpoints; every fixpoint that
unfolded before unfolds the same way. `positivity_fix_relevance`
(`PCUICPositivityTypedReduction.v`) became shorter.

(b) Internal restatement. `direct_positivity_fix_head_trans` was false: the
readback erases lifts, so `trans (tApp (tUp s s' F) a)` has a fixpoint head
when `F` is an applied fixpoint while `fix_spine` of the source does not. It
now takes `spine_unlifted t` (the head of `decompose_app t` is not a lift).
Every positivity step starts at such a spine (`positivity_step_unlifted`),
and a typed application never has a lift at its head
(`typed_spine_head_not_lift`), which covers the callers.

(c) Internal restatement, continued. `direct_positive_progress` and
`direct_positivity_reduct_sound` (`TemplateDirectPositivityReflection.v`)
were false at a root lift: for `t = tUp Type0 Type1 ((fun X : Type0 => X) nat)`
the readback reduces while the source has no positivity step (there is no
step under `tUp`, as for the whnf certificates, where a stuck lift is normal).
Both now take `spine_unlifted t`. Inside the proof the hypothesis is
discharged from typing: a case or projection scrutinee is typed at an
inductive, and a term typed at an inductive is not a lift nor a lift-headed
spine (`typed_inductive_unlifted`); the recursive argument of a typed
fixpoint application is typed at an inductive (new
`fix_argument_inductive` with `spine_path_argument` in
`pcuic/theories/Conversion/PCUICFixArgumentRelevance.v`, from the guard's
domain through `comparison_wf_fixpoint_argument_path`). The reflection
section now also takes the normalization assumption, already a parameter of
every root. Callers supply `spine_unlifted` from their own typing facts or
from a preceding positivity step; a caller that can meet a root lift must
peel it first (ruling 27(a)).

## 52. Direct positivity at lifted terms: totality, argument soundness, constructor shape

(a) Totality (`TemplateDirectPositivityTotal.v`). The rank induction peels a
root lift with `deep_type_up_peel`: either a smaller certificate of a term with
the same erasure, or a step `A ~> A1` under the lift with a smaller
certificate of `tUp s s' A1`; the unlifted analysis is the lemma
`direct_positivity_unlifted_total`, parameterized by the product case and the
step case. Typing the reduct of a lifted step uses
`certified_head_derivation_computation`, which needs
`DeclarativeComparisonInjectivity`; the `Peel` and `Total` sections and
`direct_positivity_certificate` therefore carry `hComparison` (already among
the kernel environment assumptions, `kernel_comparison`, so no new open
assumption).

(b) Argument soundness (`TemplateDirectPositivityCorrectness.v`). Every
argument case first peels root lifts with `pos_arg_up`
(`direct_positive_argument_peel`); the inductive and product inversions then
read `source_surface_core t = t`, and the reduct case gets `spine_unlifted`
from `typed_root_unlifted`.

(c) Constructor soundness. `positive_cstr` has no rule through a lift (ruling
27 (a) left the outer walks without one), while the Template check erases
lifts, so soundness is false for a typed term such as
`tUp Set Type1 (I)` with `I : Set` the block's inductive. Decision: no spec
change. `direct_positive_constructor_sound` and the constructor half of the
worker postcondition take `constructor_spine_shaped t` (products and lets
ending in `tInd`), which `cstr_eq` gives for every declared constructor; it is
preserved by codomains and by let substitution.
`direct_positive_constructor_input` gained this component, supplied from the
`shape` field of the constructor evidence. Adding `pos_up` (and the nested and
comparison outer analogues) would be the alternative; it is conservative under
`cstr_eq` but changes three judgments and their deciders.

(d) Finding for step 5: `direct_erasure_typing`
(`TemplateDirectCheckAcceptance.v`, from `typing t A`, `typing u B` and
`trans t = trans u` derive `typing u A`) is false with explicit lifts:
`t = tUp Set Type1 nat : Type1`, `u = nat : Set`, and `nat : Type1` is not
derivable. Its users (`direct_erased_inference_accepts`, `direct_check_accepts`
and the case acceptance files) are to be restated with the elaborations of
note 46 when `direct_check` is wired to the Cumul backend.

## 53. The interim types comparison is complete for chains; completeness halves split out

(a) `infer_template_conversion_backend_types` (and its completed and staged
corollaries, and the `direct_model_types_total` field) now state
`answer = true <-> ∥Chain Σ Γ X Y∥` instead of an implication. Completeness
comes from `chain_upper_conversion`: a chain gives a common lower sort, so the
sort join exists, and the lifted types are convertible at every common upper
sort, in particular at the join.

(b) With that iff, `direct_check_accepts` and `direct_sort_accepts`
(`TemplateDirectCheckAcceptance.v`) hold again for the current
`direct_inference_accepts` (the term itself is typed at `T`): two types of one
term are chained by `typing_unique`. `direct_erasure_typing` and
`direct_erased_inference_accepts` are removed, as note 52 (d) found them false.

(c) `direct_erased_inference_accepts` was the bridge of the completeness proof
(`TemplateDirectCheckCompleteness.v`), and its conclusion is false for the
interim checker: `(fun X : Type1 => X) (tUp Set Type1 nat)` is accepted by
Template, but `nat` infers `Set` and `Chain Set Type1` fails. So the
completeness root stays blocked until the Cumul backend (note 45c (2)). To let
the soundness root compile meanwhile, the completeness sections of
`TemplateDirectDeclarationCheck`, `ArityCheck`, `ConstructorCheck`,
`BlockConstructors`, `EnvCheck` and `TemplateStagedDirectCheck` moved to
companion files `...Completeness.v`, and the soundness files no longer import
`TemplateDirectCheckCompleteness` or `TemplateDirectCheckAcceptanceHelpers`
(whose lemmas are used only by completeness). No statement changed.

## 54. Root lifts in the declaration checker's shape reads

`trans_rel_inv` and `trans_sort_inv` (`TemplateDirectDeclarationCheck.v`,
`trans t = tRel n -> t = tRel n`) are false at `tUp s s' (tRel n)`, so
`direct_eq_shape_sound` (the Template check of the quotient's equality reads
the erased declaration) was false over an arbitrary environment. Decision: no
change to `quot_eq_shape`, whose exact shape the quotient schema typing and the
model read. Instead the environment carries `surface_inductives`: every
inductive's parameter and index telescope types have no root lift (a context
type is elaborated by inference alone, never coerced), and a single constructor
index whose type is `tRel 1`, a parameter assumption, has none either (`tUp`
has a sort for type, and a variable without a body is not convertible to a
sort, so a typed elaboration never puts a lift there). The single-index clause
is all the quotient check reads; the index length comes from the declared
constructor's `ctx_inst`. `direct_inductive_correct` returns `inductive_surface
m` for the block it adds, and `direct_global_declarations_correct` threads the
invariant. The inductive workers still have to prove it (from their typing,
with `chain_to_sort_head` for the index clause).

Correction: a context type is not elaborated by inference alone, since a cast
`(A : Type1)` in a parameter type is checked and may elaborate to a root lift.
The arity check therefore elaborates parameter and index telescopes through
`direct_surface_context_correct` (`TemplateDirectDeclarationCheck.v`), which
reads each declared type below its root lifts (`source_surface_core`). A lift
leaves a type's elements alone (`type_Lower`), so later declarations still
type, and the sort below the lifts has the same relevance (`surface_sorted`).
The sorts of these telescopes are then not the inferred ones; nothing reads
them (the constructor argument telescopes, whose sorts are read, keep
`direct_context_correct`).

## 55. Constructor indices recover arguments through root lifts

`constructor_indices_cover` (the SProp large elimination condition) asked for
`In (tRel k) cd.(cstr_indices)`. An index is checked against its type, so an
index that is a type may be elaborated with a root lift
(`tUp Set Type1 (tRel k)` for a raw `tRel k : Set` at an index of type
`Type1`), which the Template check, reading the erasure, accepts as `tRel k`.
Decision: the condition reads indices through root lifts,
`Exists (up_rel k) cd.(cstr_indices)`, with `up_rel k` the terms `tRel k`
under any number of `tUp`. A lift does not change the value an index carries,
so the argument is still determined: `recover_constructor_index_argument`
peels as many lifts as the index has (`peel_up_rel_subst`). The only semantic
use (`PCUICIrrelevantFields`, the no-index case) is unaffected. Lean has no
lifts, so this restores parity rather than departing from it.

## 56. Uniform parameters of the reduction criterion read through root lifts

`anc_recursive` (the uniform-parameter rule of `abstract_nested_constructor`,
used by `nested_positivity_criterion`) asked each of the first `nrec`
arguments of a recursive occurrence to reduce to exactly its parameter. The
Template uniform check reduces the erasure, so it accepts a typed argument
whose reduct is `tUp s s' (tRel n)`, and `nested_uniform_variable_readback`
(`trans t = tRel n -> t = tRel n`) was false. Decision: the rule reads the
reduct through root lifts, with `up_of p r` (r is p under any number of
`tUp`) in common, as `up_rel` does for indices (note 55). The production
criterion (`comparison_positivity_criterion`) is unchanged: its uniform
premise is typed conversion, which already identifies such a lift with the
variable through `conv_up_refl`, so its soundness route (the typed uniform
check) needs no change. The reduction criterion carries no semantic claim
(`PCUICPositivitySpecification`), so relaxing it costs nothing; restricting
the Template soundness lemma to unlifted reducts instead would need a
hypothesis no caller can supply.

## 57. Recursive-argument checks read the whole telescope through lifts

`check_one_fix` and `check_one_cofix` stripped the lifts at the root of a
definition's type (note 37) and then decomposed it with
`decompose_prod_assum`, which stops at a lift inside the telescope. The
Template checks decompose the erasure, which has no lifts, so they accept a
typed type such as `nat -> tUp Set Type1 (nat -> nat)` at recursive argument
1, where the PCUIC check rejects: `direct_check_one_fix_sound` (and the
`isLambda` agreement of `direct_wf_fixpoint_sound`) were false for lifted
witnesses. Decision: the PCUIC checks decompose with
`decompose_prod_assum_up`, which steps through a lift at every position of
the telescope, and `telescope_binder` (the recursive binder read by
`fix_recursive_relevance` and the guard obligations) reads through lifts the
same way. A lift only records that a code is used at a larger sort, so the
binder structure is the erasure's. The `isLambda` check on bodies stays
syntactic: a typed body under a lift is typed at a sort, so it is never a
lambda (`surface_core_lambda_not_sorted`), and soundness takes the bodies'
typing.

## 58. Uniform arguments may peel root lifts before reducing

Note 56 let the reduction criterion read a uniform argument's reduct through
root lifts. That still asked the argument itself to reduce, and positivity
reduction has no step under `tUp`, while the Template uniform check reduces
the erasure, which forgets every lift. A typed argument `tUp s s' X` whose
body `X` reduces to the parameter is accepted by the checker and was
unreachable for the rule, and a reduct may itself be a lift around a further
redex. Decision: `anc_recursive` asks for `up_reduct Σ Γ arg r` with
`up_of parameter r`, where `up_reduct` (common, `EnvironmentTyping`) is
generated by `positivity_red`, peeling a root `tUp`, and composition. As in
note 56, the production criterion is unchanged and the reduction criterion
carries no semantic claim, so the relaxation costs nothing; the soundness
lemma peels a lift whenever the current term is one (`typed_root_unlifted`
then supplies `spine_unlifted` for the next reflected step).


## 59. Restoring a lifted uniform argument (decided, nested chain only)

`nested_abstraction_restoration` (`PCUICNestedPositivityMarkerRestoration`)
converts the source to the restored abstraction, so after note 58 it must
convert a uniform argument `a` to its parameter `tRel n` when `a` only
reaches `tUp^k (tRel n)`. This stays true for typed arguments: the argument
is checked at the parameter's type, `tRel n` has that type too, and
formation gives `s <= s'` at every lift while the shared type forces the
outermost sort back down to the innermost one, so every lift is
`tUp s s A` with `s = s'` and `conv_up_refl` (with `conv_up_up`) removes
it. Decision: prove `up_of (tRel n) r -> typing r P -> typing (tRel n) P ->
convSpec0 Conv r (tRel n) P` by this sort squeeze, and keep the rule of
note 58. Not yet done; the nested root is outside the four final roots.

Recorded 2026-11-08: the decision above stands (sort squeeze lemma, rule of
note 58 kept). No change of rule or assumption.

## 60. The elaboration of note 46 (1) is unsound at beta redex heads (STOP, 2026-11-08; RULED (a), 2026-11-08)

Done before the stop: `template_backend_conv_complete`
(`TemplateConversionSplitInferred.v`): if the inferred type `X` raises to
the expected type `A` (`Raise Σ Γ X A`, both sorted), the Cumul comparison
accepts with some plan. It is proved like the join, by induction on the
normal form of a type chained to the expected one.

The finding. Note 46 (1) says a check at Cumul returns an elaboration that is
"pushed under lambdas, let bodies and the head of a beta redex spine, and eta
expanded only at a rigid head", and that completeness rests on this
elaboration returning its input on translations of well typed PCUIC terms
(guard and positivity run on the elaborations, and the staged direct
checker has fixpoints and a guard). Pushing a product plan under the head of
a beta redex is unsound, because the body's type depends on the redex
variable. Counterexample: take axioms `G := fun Y : Type1 => Y` (a constant
with a body) and `k : forall Y : Type1, G Y`, and check

    t := (fun Y : Type1 => fun x : nat => k Y) Set   against   nat -> Type2.

The inferred type is `nat -> G Set`, whose weak head form is `nat -> Set`,
so the Cumul comparison returns `cumul_prod nat (cumul_sort Set Type2)`.
Pushing this plan under the head lambda and then under `fun x` reaches `k Y`
with a sort plan, which Template does not show, so the elaboration is `t`
itself. No PCUIC term of type `nat -> Type2` erases to `t`: a lift applies
only to a code of a sort, `k Y : G Y` is not a sort under the abstract `Y`,
and the type of the application is its codomain annotation instantiated at
`Set`, whose final sort stays `Set` along any `Chain`. So the readback of
ruling 26 (up to `template_eta_expansion`) fails for an accepted term.

The pushes under lambdas and let bodies are sound: under a lambda the
codomain plan is compared under the expected binder, and under a let the
body's type converts by zeta to the lift of the substituted type. The
problem is only the beta redex head. Making the push sound there needs
a check of the pushed body (in the example, `k Y` against `Type2` under
`Y : Type1` fails). Eta at the redex instead loses completeness of
elaboration-equals-input: `(fun y : nat => fun x : nat => tUp Set Type (h y x)) 0
: nat -> Type` is a translation whose erasure is not a lambda but needs a
product plan.

Options, for you to decide:
(a) A checking mode: `check t A` pushes into lambdas and let bodies, and at
a beta redex head `(fun y : D => b) a` checks `a` against `D` and then
checks `b` against the lift of `A` under `y`, falling back to eta when that
check fails. Soundness is per case. Completeness (the push succeeds on
translations) needs a PCUIC interpolation lemma along the redex, in the
spirit of the eta free elaboration of note 48.
(b) Eta at every non lambda, non let head (beta redexes included), and
restate completeness without "elaboration equals input": the guard
obligation becomes guard on eta expansions of the translation
(`TemplateGuardCoincide` would need a lemma that eta expansions at
argument positions preserve the guard), and every completeness proof
tracks PCUIC conversions between elaborated and original arguments.
(c) Restrict the soundness root's readback to a relation that also allows
moving lifts across beta redexes (a readback that is not an eta expansion),
which changes the soundness root beyond notes 26 and 46.

Nothing of step 2 (wiring `direct_check` to `template_backend_cumul`) is
applied: its shape (what `direct_check` returns and how inference builds
contexts from elaborations) depends on this choice.

RULED (2026-11-08), user's wording: "go with 60 (a) and 61 (A)". Option (a):
at a beta redex head the Cumul check is bidirectional, checking the argument
against the domain and then the body against the lifted expected type under
the redex variable, falling back to eta expansion when that fails; lambdas
and lets push under; rigid heads eta expand (or use `cumul_conv` when the
types are chained, a strengthening of `template_cumul_step_complete`).
Completeness rests on a PCUIC interpolation lemma along the redex, the
analogue of the eta free elaboration of note 48, and the elaboration returns
its input on translations (note 46).

## 61. Untyped nested positivity reflection is false at inner lifts (STOP, 2026-11-08; RULED (A), 2026-11-08)

`nested_positivity_reduct_reflect` (`TemplateNestedPositivityReductionReflection.v`)
and the field interpretation fixpoints built on it
(`nested_raw_argument_reflect`, `nested_raw_container_reflect` and their
comparison twins in `TemplateNestedPositivityTypedFieldInterpretation.v`) are
stated for arbitrary closed, saturated terms, without typing. With explicit
lifts they are false. Take `t = tCase ci p (tUp s s (tConstruct ci.(ci_ind) k u args)) brs`
with the counts right and a branch `tInd kn ...` for the block `kn`. The
readback erases the lift, so the checker reduces `trans t` by iota and
accepts the recursive occurrence; `positivity_step` has no rule for `t`
(`pos_iota` needs a literal constructor, `pos_step_case` needs a step of the
scrutinee, and no rule reduces under or through `tUp`), so neither
`npa_reduction` nor `npa_closed` nor `npa_recursive` applies. The same happens
with a lift at an application head, a projection scrutinee or a fixpoint's
recursive argument.

Note 51 (c) repairs the direct path with typing (`spine_unlifted` from
`typed_inductive_unlifted` and `typed_spine_head_not_lift`). The nested path
cannot take that fix: its terms are container field instances
`nested_constructor_instance u actual abstracted`, and `abstracted` mentions
the fresh marker inductive, which is not declared in Σ, so they have no typing
derivation. A syntactic replacement for typing ("no lift at an elimination
position") is not stable under substitution (beta can put a lift at a head),
so it cannot be the invariant either.

Options:
(A) Spec change in `PCUICPositivityReduction.v`: add steps that drop a lift
at an elimination position (`tApp (tUp s s' f) a ~> tApp f a`, the same for a
case scrutinee, a projection argument and a fixpoint's recursive argument).
No typed term has such a redex (the lemmas above), so the criterion is
unchanged on well typed declarations; the reflections then return a
`positivity_reduction` (lift drops, then the step) instead of one step.
(B) Keep the spec and type the nested instances in Σ extended with the marker
declaration, threading that typing through the field interpretation; this
needs a typed marker environment that does not exist yet.
(C) Keep the spec and the untyped statements, restricting the reflection to
terms obtained from typed sources by the abstraction, with a simulation of
their steps; heavier than (B).

RULED (2026-11-08), user's wording: "go with 60 (a) and 61 (A)". Option (A):
`positivity_step` (`PCUICPositivityReduction.v`) gets steps that drop a lift
at an elimination position (application head, case scrutinee, projection
argument, recursive fixpoint argument), and the reflections return a
`positivity_reduction` instead of a single step.

## 62. The body of a beta redex is checked against an interpolant, not the lifted expected type (decided, to review; RULED, 2026-11-08)

Ruling 60 (a) checks the body `b` of a redex head `(fun y : D => b) a`
against the lift of the expected type `A` under `y`. That check is sound, but
completeness (the elaboration returns its input on translations) is false
with the lifted type. Counterexample: the PCUIC term

    t := (fun Y : Type1 => fun x : Y => tUp Set Type2 nat) Set   :   Set -> Type2

is well typed, and its erasure `(fun Y : Type1 => fun x : Y => nat) Set` has
the principal type `Set -> Set`, so the Cumul comparison against
`Set -> Type2` returns a product plan. The redex check then checks
`fun x : Y => nat` against `lift0 1 (Set -> Type2) = Set -> Type2` under
`Y : Type1`; pushing under the lambda compares the annotation `Y` with
`Set`, which fails, and the fallback eta expands, so the elaboration is not
the input. The body's type depends on the redex variable, and only its
instance at `a` is related to `A`.

Decision: the body is checked against an interpolant `Pb` computed from the
body's inferred type `Xb` (under `y : D`) and the plan of `Xb[a]` against
`A`: walk the weak head forms of `Xb` under `y` along the plan, replacing
each raised sort by the target sort and keeping domains; if a weak head form
under `y` does not expose the shape the plan needs, or the conversion of
`Pb[a]` with `A` fails, fall back to eta expansion. Soundness: the checker
verifies `Pb[a]` against `A` by conversion, so the result has type `A` after
one chain step. Completeness is note 48's `raise_interpolate`
(`PCUICRaiseInterpolation.v`, an interpolant between the body's principal
type and its annotation whose instance chains to the expected type) together
with uniqueness of such interpolants up to `Chain` (two types raised from
`Xb` whose instances at `a` chain to each other are chained, since a raise
only changes sorts at positive positions of the weak head structure, and
sorts do not mention `y`). In the example `Xb = forall x : Y, Set`, the plan
is `cumul_prod Set (cumul_sort Set Type2)`, and `Pb = forall x : Y, Type2`,
against which `fun x : Y => nat` checks by pushing under the lambda. This is
within note 60 (a) (bidirectional redex check with an interpolation lemma
along the redex) and note 48 (whose open case already said the statement must
be closed under substitution of the redex arguments); only the expected type
of the body changes.

RULED (2026-11-08): the user approved the decision, "go with 62". The
redex body is checked against the interpolant as written above.

## 63. Staging of the Cumul check: elaboration only at declaration checks (RULED 2026-11-08)

(The elaboration at declaration checks is retired by note 111.)

RULED 2026-11-08, user's wording: "go with 63 and 67".

Ruling 60 (a) together with note 46 (1) makes every check elaborate and
every inference return its elaborated term, so that application and let
types substitute elaborations. Threading elaborations through every
combinator of the direct checker (`TemplateDirectCheck.v`,
`TemplateDirectCheckArguments.v`, `...Case.v`, `...Recursive.v`,
`...Casts.v`, `TemplateDirectDeclarationCheck.v`) and all their
completeness files is the bulk of step 2. The four roots need less:
completeness only asks that translations are accepted with the elaboration
equal to the input, and on translations eta never fires (rigid heads have
chained types, note 60, and `template_cumul_step_complete` now returns
`cumul_conv` on chained types).

Decision (interim): checks inside terms are term directed and never eta
expand. `check t A` pushes under lambdas (comparing the annotation with the
expected domain at Conv) and let bodies (against `lift0 1 A`), checks the
body of a redex head against the interpolant of note 62, and otherwise
infers and accepts when both weak head forms are sorts with
`leq_sort`, or when the types convert. A check that would need an eta
expansion inside a term is rejected. The full Cumul comparison with eta
(`template_backend_cumul`, `template_cumul_elaborate`) runs only at a
declaration's top level check (body against declared type), whose
elaboration is the readback of the soundness root, up to
`template_eta_expansion` (notes 26 and 46). The tests of note 26 are
top level checks: `d_simple : Type := nat` (a sort raise, no elaboration)
and `d : nat -> Type := h 0` (eta at the top level), both accepted.
What is lost relative to note 46 is acceptance of Template terms that need
an eta expansion at an inner position, such as `f (h 0)` with
`f : (nat -> Type) -> nat`; no translation of a PCUIC term is among them.
Extending to note 46 (1) in full later only adds elaboration outputs to the
combinators; the check modes stay.

## 64. Completeness invariant of the direct checker: the inferred type raises to the typed one (RULED 2026-11-08)

RULED 2026-11-08, user's wording: "go with 64, 65 and 66".

With lifts, the type the checker infers for `trans t` need not be a type of
`t` (note 52 (d), note 53 (c)), so the completeness bridge
`direct_erased_inference_accepts` stays removed. Decision: completeness is
proved with the invariant that inference on `trans t`, for `typing Σ Γ t A`,
returns `trans B` for a sorted `B` with `Raise Σ Γ B A`
(`PCUICArityRaise.v`): the inferred type is related to `A` by chains, sort
raises, and product raises with chained domains. A strict raise arises only
from a root `tUp` (sort raise), a lambda (raise of the codomain), a let (raise
of the body type), and a beta redex head (note 62); at every rigid form
(variables, constants, applications with a rigid head, cases, fixpoints,
projections) the inferred type chains to `A`, since PCUIC types those forms
through annotations and conversion only. The check of `trans t` against `A`
is therefore term directed (note 63): the check thunks become
`T.term -> partial (option unit)` with the specification of
`direct_check_correct` as their contract, built by a check function mutually
recursive with `template_direct_infer_terms`, which pushes under lambdas and
lets and falls back to `direct_check` (sorts at `leq`, otherwise conversion)
at every other form. The basic `template_direct_infer` keeps the fallback
only. No root changes.

## 65. Redex spines: let heads, syntactic product view, structural interpolation (RULED 2026-11-08)

RULED 2026-11-08, user's wording: "go with 64, 65 and 66".

Implementation choices for note 62, made while writing the checker.

(a) Heads treated as redexes. `direct_check_with` checks `tApp f args`
against an interpolant when `f` is a `tLambda` or a `tLetIn`
(`direct_redex_head`). A let head such as
`(let z := 0 in fun y x => h y x) 0` has the same problem as a lambda head:
its inferred type may be a strict raise of the expected one, so the plain
fallback would reject it. Both are handled by one spine check.

(b) The spine check (`direct_check_spine`, `direct_spine_interpolant`) walks
the arguments left to right. At each argument it takes a product view of the
current head type (`direct_product_view`: a syntactic `tProd` is kept as is,
otherwise whnf), checks the argument against the domain, computes the
interpolant `Q` for the rest of the spine against the expected type, builds
the codomain interpolant `P` from the codomain `C` and `Q`, and verifies
`P[a] conv Q` with the backend conversion. The head is then checked against
the product of the interpolants. Soundness: `direct_check_spine_correct`
(TemplateDirectCheck.v).

(c) The interpolant is computed by `direct_interpolate`, structurally on the
inferred codomain `C` (not on a cumul plan): a syntactic product is kept
with its domain and its codomain interpolated under the binder when the
expected side whnfs to a product; at any other leaf, if both sides whnf to
sorts, the expected sort is used; otherwise `C` itself. The syntactic
product view is what lets completeness reason on the raise derivation of
`C` by inversion. Completeness therefore uses a syntactic form of the note
64 invariant: products in the inferred type are syntactic, sorts may be
reached by chains.

## 66. Saturated spines at a sort are lifted outside the head (RULED 2026-11-08)

RULED 2026-11-08, user's wording: "go with 64, 65 and 66".

Found while planning the completeness of note 65. With the base case
`[] => A` of `direct_spine_interpolant`, the checker rejects a typed term.
Take `g : nat -> nat -> Set` a constant and the Template term
`(fun y => g y) 0 1` checked against `Type`. Its PCUIC preimage
`tUp Set Type ((fun y => g y) 0 1)` is typed at `Type`. The interpolant was
`nat -> nat -> Type`, so the head check pushed under the lambda and checked
the rigid `g y : nat -> Set` against `nat -> Type`, which needs eta and is
rejected (note 63).

Decision: when all the arguments are consumed and both the remaining head
type `X` and the expected type `A` whnf to sorts `x` and `a` with
`x <= a`, the interpolant is `X` itself: the lift happens outside the
spine, where a `tUp` can always be placed. Otherwise the interpolant is
`A` as before. A lift strictly inside a product cannot be placed outside
(a `tUp` only wraps a term whose type is a sort), so it stays in the head.
Soundness is unchanged in shape (the base case builds `tUp x a h`).

(This paragraph is superseded by note 67, also ruled.) Consequence for completeness: check acceptance must be stated for the
Template term, not for one PCUIC preimage. The head of a redex spine is
typed at the interpolant only by a preimage with different `tUp`
placements. The acceptance predicate quantifies over every `t'` with
`trans t' = trans t` (equivalently, over the preimages up to `tUp`), and
the completeness induction is on the term structure with typing inversion,
not on one derivation.

## 67. Check acceptance by derivation, between the inferred and the typed type (RULED 2026-11-08)

RULED 2026-11-08, user's wording: "go with 63 and 67".

Refines the consequence drawn in note 66. The completeness induction stays
on the typing derivation (`typing_ind_env`); it does not quantify over the
PCUIC preimages of the Template term. Instead the check part of the
predicate is stated for every expected type lying between the two types
the derivation provides. For `typing Σ Γ t A`, with `B` the type inference
returns (`trans B`):

- `B` raises to `A` in the syntactic form of note 65 (`SynRaise`: products
  of `B` that are strictly raised are syntactic `tProd`, sorts may be
  reached by chains);
- if `trans t` is rigid (the check falls back to `direct_check`), `B`
  chains to `A`, or `A` chains to a sort;
- the check of `trans t` accepts `trans P` for every sorted `P` with
  `Raise B P`, provided `Raise P A` or `P` chains to a sort.

The second disjunct covers the expected type of a term under a `tUp`
(`type_Up`), which is not a type of the term itself: this is how the
preimage with a different `tUp` placement of note 66 is avoided. A redex
spine `tApp f a` is handled from the hypothesis on `f` alone: the check of
the whole spine against `P` is the check of `f` against the one argument
interpolant `P'` computed from the type inferred for `f`, and `P'` lies
between that type and the type of `f`. No root changes.

## 68. Declaration sorts are complete up to a smaller inferred sort (RULED 2026-11-08)

RULED 2026-11-08, user's wording: "go with 68 and 69".

The erasure forgets lifts, so a declaration type `tUp s0 s A : tSort s` is
inferred by the direct checker at the sort `s0` of `A`, with `s0 <= s`, not at
`s`. Completeness of `direct_declaration` (and the context and constructor
argument sort lists built from it) therefore states `leq_sort Σ r s` for the
inferred sort `r`, not `compare_sort Conv`. Relevance agrees by
`leq_relevance_eq`, and the propositional family by
`leq_prop_is_propositonal`. The inductive sort check is monotone in the
argument sorts (`direct_block_sorts_complete_below` in
TemplateDirectInductiveSortTransport.v): elimination of a propositional
inductive only reads the family, and `check_constructors_smaller` is closed
under smaller argument sorts by transitivity. Soundness is unchanged: it
records the inferred sorts. The staged inference completeness
(`template_direct_infer_staged_complete`, `infer_template_direct_staged_complete`)
now states a sorted inferred type raising to the source type, as in notes 64
and 67; `infer_template_direct_staged_type_agreement` is removed, its content
being that statement.

## 69. Constants fall back to the Cumul check; constants are read back up to eta (RULED 2026-11-08)

(Superseded by note 111: the fallback is retired and constants are read back unchanged.)

RULED 2026-11-08, user's wording: "go with 68 and 69".

Working decision implementing note 63.  `direct_constant_check`
(TemplateDirectDeclarationCheck.v) runs the term directed check of a
constant first.  Only when it rejects the body does it run the Cumul
check at the top level: it sorts the declared type, infers the type of the
body, compares the two with `template_backend_cumul`, and emits the body
elaborated by the plan (`direct_constant_eta`).  Always running Cumul was
rejected: an elaboration would eta expand bodies the term directed check
already accepts, and completeness would no longer read a translated
environment back exactly.  Inductive declarations and local contexts keep
the term directed check.

Consequences:
- the contract `direct_conversion_contract` gains `direct_model_conv_complete`,
  `direct_model_conv_total` and `direct_model_conv_sound`; Cumul is proved
  total on any two sorted types (`template_backend_conv_total`), so the
  fallback never diverges on well typed input;
- `check_template_kernel_environment_sound` is unchanged (it states only
  the translation equation); the environment check's readback relation
  (`direct_decl_adaptation`, TemplateDirectEnvCheck.v) compares constants by
  `template_eta_adaptation` (adaptation followed by `template_eta_expansion`,
  note 46) and inductives as before;
- completeness takes the term directed path (`direct_constant_check_complete`),
  so `check_template_kernel_environment_complete` still reads back exactly.

## 70. The nested rank ignores lifts

RULED 2026-11-08: go with 70.

`normal_form_eqb` compares normal forms up to lifts (`el_gen` strips `nfUp`
layers), so `nested_nf_eqb_size` (equal `nf_size`) is false. The rank used by
the nested positivity termination arguments is now `nf_core_size`, which counts
`nfUp` layers as transparent: `nested_nf_eqb_core_size` and
`nested_chain_core_size` (chain related types have equal core sizes) replace it.
Head descent reads a term below its root lifts (`nested_head_descent`), as
`trans` does, and the uniform helper domain is stated with it.

## 71. Untyped marker restoration needs a typed parameter instance (RULED 2026-11-08)

RULED 2026-11-08: go with 71. Implemented as `nested_parameter_instance` in
`PCUICNestedPositivityMarkerRestoration.v`: the owner is declared, its reversed
telescope splits as `Ξp ++ Ξr`, and in every well formed extension `Γ ,,, Δ` the
lifted parameters are a `ctx_inst` of `Ξp`.

Working decision, awaiting review. After note 58, `anc_recursive` relates each
recursive argument to its parameter by `up_reduct` and `up_of`, so an argument
may be a lift of the parameter. The untyped `nested_abstraction_restoration`
(PCUICNestedPositivityMarkerRestoration) is then false as stated.
Counterexample: `Γ = [X : Set]`, an owner `I` whose parameter is `A : Type1`,
source `tInd I u [tUp Set Type1 (tRel 0)]` (well typed), parameters
`[tRel 0]`. The abstraction holds (peel, then reflexivity), but the restored
`tInd I u [tRel 0]` is ill typed, since `tRel 0 : Set` is not `Type1`. The
note 59 squeeze needs `typing (tRel n) P` at the owner's telescope type, which
the statement does not provide.

Decision: the untyped theorem gains a hypothesis that the parameters are a
typed instance of the prefix of the owner's parameter telescope (for every
context extension), and the `anc_recursive` case walks that telescope as
`ctx_inst_telescope_conversion_aux` does, using the note 59 squeeze at each
step. Its callers (OpeningRestoration, RestorationNormalization,
RepresentativeInvariant, RestorationTests) are outside the import closure of
the nested roots and carry the hypothesis. The typed abstraction
(PCUICNestedPositivityTypedAbstraction, uniform parameters by conversion) is on
the root path and is unaffected apart from a `tanc_up` case.


## 72. The typed nested reflection reads sort relevance through a Raise (RULED 2026-11-08)

RULED 2026-11-08: go with 72.

Working decision (2026-11-08). With explicit lifts the backend reader returns a
type `X` related to the declared type `T` only by `Raise` (chain, sort raise or
product raise), so `nested_source_sort_total` can no longer return the declared
sort itself. It now returns some type `A` of the source, a sort `s` of `A`, the
computed sort `r`, and `Sort.is_sprop r = Sort.is_sprop s`. The new lemma
`nested_raise_sprop` (TemplateNestedPositivityTypedReflection.v) proves that
`Raise` preserves whether a sort of the endpoints is SProp: chains preserve
relevance, a sort raise relates sorts of sorts, and a product raise reduces to
the codomains. The classification of proofs versus non-proofs is unchanged.

Also on the root path, the typed raw abstraction reflection now carries the
note 71 parameter instance (generalized so the parameters may be a prefix of
a longer instance, which is what the formal parameters of a block are), since
`nested_typed_uniform_total` needs both argument lists typed against a common
telescope. Sources whose erasure is an inductive, product, lambda or redex may
sit under lifts; the reflection peels them (`nested_typed_peel_lifts`, one
`tanc_up` per lift) and works on the lift core.

## 73. Nested source accessibility transports along lift erasure, not skeletons (RULED 2026-11-08)

RULED 2026-11-08: go with 73.

Working decision (2026-11-08). Since `nsd_up` peels a lift as its own descent
edge, the per-edge lemma `nested_source_descent_skeleton_depth` is false
(t = A, t' = tUp A: same skeleton, but t' has an extra edge to A). The three
skeleton lemmas of PCUICNestedPositivitySourceAnnotations.v
(`nested_source_descent_skeleton_depth`, `nested_source_descent_skeleton`,
`nested_source_accessibility_skeleton`) are replaced by
`nested_source_accessibility_erasure`: if (Γ', t') is accessible and
`lift_erasure t t'` (t has at least the lifts of t'), then (Γ, t) is
accessible. The proof is an outer induction on the accessibility of t' and
an inner induction on `size t`: a lift that t' lacks is peeled by `nsd_up` or
dropped by a step, both strictly shrinking t (the step case uses
`nested_erasure_step_simulation_size`, a copy of
`lift_erasure_step_simulation` that records the size decrease), and every
other edge is matched by an edge of t'. This is the directed transport
planned in note 29. Callers (all off the roots) transport from the side with
fewer lifts to the side with more, using the lift erasure facts of the
restoration (`nested_restore_marker_substitution_erasure`,
`nested_restoration_reduction_erasure`).

## 74. The kernel view is a relation at constants elaborated by Cumul (RULED 2026-11-08)

(Superseded by note 111: the kernel view is an equality again.)

RULED 2026-11-08: go with (a).

Since the constant Cumul fallback of note 69, `direct_constant_check` may
return `direct_constant_eta_view raw b`, where `b` is the body elaborated by
the plan of `template_backend_cumul` comparing its inferred type with the
declared type. So `check_template_kernel_environment_view`
(TemplateKernelView.v), which stated `Σt = kernel_env_view raw`, became
false. Three options were considered:

- (a) state the result relationally: every checked declaration is the
  `kernel_decl_view` image of its input, except that an unregistered
  constant may instead be `direct_constant_eta_view` of its body elaborated
  by a plan that `template_backend_cumul` accepts (`kernel_constant_eta`,
  `kernel_decl_rel`, `kernel_decls_rel`, `kernel_env_rel`). The older
  declarations are the checked ones. `kernel_env_view` and `kernel_env_ok`
  stay, with `kernel_env_view_rel` showing the view is one related answer.
- (b) prove the checker always returns the view: false in general, since the
  note 69 fallback exists exactly for valid bodies that need eta expansion.
- (c) compute the elaboration by a function of the input: it comes from the
  plan of a comparison, so no check free function computes it, and (c)
  would lose "computed without checking".

Chosen: (a). The export and roundtrip files consume `kernel_env_rel`, and
handle the fallback through the `template_eta_expansion` readback. No other
statement is weakened.

## 75. The untyped checker's sort branch of `comparable_types` is false at lifts (RULED 2026-11-09)

RULED 2026-11-09: go with 75, 76, 77 and 78.

`UntypedConversionSoundness.v` states soundness of an accepted comparison
under `comparable_types Γ A B`: the types are convertible at a sort, or both
are sorts. The second branch is false with explicit lifts. Take
`Γ = [X : Type0]`, `t = tRel 0 : tSort Type0` and
`u = tUp Type0 Type1 (tRel 0) : tSort Type1`. Both types are sorts, `trans`
erases the lift, so the checker accepts by its syntactic shortcut, and the
conclusion `convSpec0 Conv t u (tSort Type0)` needs `u : tSort Type0`, which
no rule derives. The same happens inside the product step: Template products
carry no sorts, so the domains `Nat : Type0` and `tUp Type0 Type1 Nat : Type1`
of two convertible products (related by `conv_up_dom`) are compared under
the sort branch and the recursive conclusion is false.

Decision: follow the split checker (notes 43 and 45). The type premise
becomes `Chain Σ Γ A B`, and the property carried through the checker's
recursion is the lift-insensitive one the split checker uses
(`template_erased_join`, recovered as a conversion at the left type by
`template_erased_join_conversion` once the types are chained). This is a
restatement of the untyped package (17 stale files, about 8000 lines). In
this run only `UntypedRelevance.v` was ported (the section and
`relevance_typed`/`is_proof_typed` take `DeepNormalizationIn`, needed by
`sort_of_type_compare`, which replaces the removed `typing_types_comparison`);
the rest of the port is left for a later run.

## 76. The round trips are stated about the view, the checked environment being its eta expansion at fallback constants (RULED 2026-11-09)

(Superseded by note 111: the round trips are stated about the checked environment, which is the view.)

RULED 2026-11-09: go with 75, 76, 77 and 78.

Note 74(a) made the checker return an environment `Σt` related to its input
`raw` by `kernel_env_rel`: each declaration is the view of the input's
declaration, or, for a constant checked by the Cumul fallback (note 69), the
view of its type with a body that is `template_cumul_elaborate` of the viewed
body. The export and round trip statements, which said `Σt = kernel_env_view raw`,
are restated as follows.

- Exportability is unchanged: `TemplateKernelEtaExport.kernel_env_rel_exportable`
  proves that a fallback body is exportable when the input is. The proof is a
  graph invariant of the backend: its whnf of an exportable term in an
  exportable context, over exportable declarations, is exportable
  (`backend_whnf_exportable`); so the domains of a cumulativity plan are
  (`backend_conv_plan_exportable`), and so is the elaboration.
- `TemplateKernelEtaView.kernel_env_rel_view`: `Σt` is `kernel_env_view raw`
  up to `env_body_rel eta_rel`, the same environment but for fallback
  constant bodies, each related to the viewed body by
  `template_eta_expansion`. The view of a declaration depends on the older
  declarations only through their inductive blocks, which the fallback does
  not touch (`kernel_decl_view_same`).
- Rocq (R2) `rocq_roundtrip_proved`: the read-back of `Σt` is the normal
  form of the input up to `env_body_rel (norm_rel eta_rel)`, the normal
  forms of a body and its eta expansion. (R3) in: `rocq_decl_in_eta`, the
  erasure followed by `decl_body_rel eta_rel`. Cover and verbatim keep their
  statements on `Σt`. The erasure extras relate the input to its view and
  the view to `Σt`. Exact view-level versions: `rocq_roundtrip_view`,
  `rocq_decls_in_view`, `rocq_decls_cover_view`.
- Lean (R2) `lean_roundtrip_proved`: there is `Σv` with
  `env_body_rel eta_rel Σv Σt` and `back_lean f Σv = Some (norm_lean f)`
  (`Σv` is the view).
- The unified theorems (`run_unified_roundtrip` and its Rocq and Lean
  instances, `Driver.streamed_roundtrip`) replace the clause
  `Σt = kernel_env_view raw` by `kernel_env_rel raw Σt` and
  `env_body_rel eta_rel (kernel_env_view raw) Σt`, and state the admitted
  round trip (R2 read-back and uniqueness, R3) about `kernel_env_view raw`.
  The Rocq instance adds R3 cover on `Σt` itself.

On an input with no fallback constant (every constant body checks against
its declared type without eta) the relation is equality, so nothing is lost
there. A stronger statement directly about `Σt` (read-back of `Σt` equal to
the normal form) is false in general: the fallback body is an eta expansion,
and `norm_term` only contracts eta at inductive and constructor heads.

## 77. Induction hypotheses at a recursive argument are annotated by its declared type, lifts included (RULED 2026-11-09)

RULED 2026-11-09: go with 75, 76, 77 and 78.

The guard checker's `strip_prods` and `def_shape_lk` now read a definition's
type through the lifts (`strip_up`), so a recursive argument may be declared
at `tUp s s' (tInd ...)`. `ih_entries_at` (`PCUICFixShape.v`) used to pass
the sort and type after stripping the lifts (`sI`, `tInd i' u' args'`) to
`ih_entries_for`, which builds the applications of the hypothesis `y` with
`app_spine` at that sort and type. It now passes the raw pair `(sT, T)`
returned by `strip_prods_s`, that is the type `y` is actually declared at.

Reasons: `app_spine` annotates heads of type `it_mkProd Δ s T`, so the
annotation must be the declared one; it agrees with the behaviour before the
lifts were stripped; and the set model needs it, because `interp` of a
product picks the propositional or the dependent product from the codomain
annotation, so with the stripped sort the propositional case (`uncn_prop`)
is false without typing (a codomain `tUp sProp Type (tInd ...)` annotated at
`Type`). On typed terms the two choices agree (`leq_sort_propositional`).

Consequences in the set model: `shape_facts` gained `sf_sA0`, `sf_X`, `sf_T`
with `sf_Tup`, `sf_Xup`, and `sf_stripB` keeps the raw domain `sf_X`;
`sf_idx`, `fc_recpars` and the `hrecarg` hypotheses compare arguments up to
`map strip_up`, as `def_shape_lk` and `recarg_prefix_ok` do;
`decompose_prods_strip(_s)` return the raw conclusion with its stripping;
`pshape` sees through lifts like `decompose_prods`; the typing inversions
gained the `type_Raise` and `type_Lower` cases. The unused
`strip_prods_decompose` (false at a lift) was removed.

## 78. The untyped checker's neutral shortcut is taken only between stuck terms (RULED 2026-11-09)

RULED 2026-11-09: go with 75, 76, 77 and 78.

`Untyped.neutral_step` used to accept any pair that `template_partial_shortcut`
accepts. With explicit lifts this is unsound as a heterogeneous conversion:
`λx:A.x` and `λx:↑A.x` have the same erasure but no common type, so a
shortcut between application heads that are lambdas gives only an erased
join. The step now shortcuts only when both terms satisfy
`untyped_stuck` (a rel, constant, case, fixpoint or cofixpoint head, under
projections and applications), the same shape the split checker requires
through `template_stuck_shape`, and soundness goes through
`template_stuck_shortcut_conversion`. Other pairs fall to the structural
cases, which cover stuck pairs, so completeness should be unaffected; the
completeness files still have to be re-checked against the new guard.
`neutral_sound` is stated about `strip_up t` and `strip_up u`, and
`heterogeneous_join` turns it into the erased join the recursion carries.

## 79. The untyped checker's inference reports a raised elaboration of the term (RULED 2026-11-09)

RULED 2026-11-09: go ahead (notes 79, 80 and 81).

The split checker's reader totality now returns an elaborated term `t'` with
`trans t' = trans t`, typed at some `X` with `Raise Σ Γ X A`, instead of a
type of `t` itself (likewise the sort totality returns `A'` at a sort below
the requested one). The untyped checker's `infer_sound` and `sort_sound`
follow: `infer` reports the erasure of a type of an elaboration that raises
to the declared type, and `sort_of` an elaboration at a sort below `s0`.
Only `default_head_sound` consumes `infer`. It reads the head form of the
inferred type through `Raise`: a product splits into a domain chain-related
to the actual product's domain (`raise_prod_split`), and an inductive
type is reached by a chain (`raise_from_ind`). The eta hook therefore
compares bodies in the checker's context `Γ ,, vass na sa C` and moves the
comparison to the actual domain with `untyped_convertible_vass_chain`.

## 80. The untyped checker's completeness is stated against erased joins (RULED 2026-11-09)

RULED 2026-11-09: go ahead (notes 79, 80 and 81).

The internal invariant of the untyped checker's completeness used to be
`answer = true <-> ∥conv t u A∥`. With explicit lifts it is false in the
branch where the two operands are compared as types of possibly different
sorts: for `t := Nat : Set` and `u := tUp Set Type1 Nat : Type1` the
checker answers true, since the erasures agree, but `u` is not of type
`Set`, so no conversion at `A` exists. The internal `value_progress` now
reads: the answer exists, `answer = true` gives `template_erased_join Σ Γ Γ t u`,
and `untyped_related Γ t u -> answer = true`, where `untyped_related` is an
erased join or, for two types, a `Chain` between them. The completeness
measure is `nf_core_size`, which does not count lifts, because
`normal_form_eqb` compares annotations up to lifts. The root
`untyped_complete` keeps its statement (conversion at one type `A`), going
through `chain_nil` and the join/conversion bridge
(`conversion_join`, `template_erased_join_conversion`). In the step proof a
lifted weak head normal form is compared through its core
(`lift_core`), at its own sort, with a fresh certificate of the same core
size (`nested_chain_core_size`).

## 81. The neutral shortcut's record exclusion reads the type through its lifts (RULED 2026-11-09)

RULED 2026-11-09: go ahead (notes 79, 80 and 81).

The neutral case of the untyped checker's completeness (`case_neutral` in
`UntypedHeadCompleteness.v`, `neutral_case_goal` and `eta_descent` in
`UntypedNeutralCompleteness.v`, the record step in
`UntypedRecordCompleteness.v`) assumes that the common type is not an
eta record. The premise used to read `H = tInd ind inst args -> eta_record
idecl = false`. With explicit lifts a neutral may live at
`tUp s s' (tInd ind ..)`, where record eta still applies (to the inner
inductive, after `type_Lower`), so the exclusion would miss it and the
descent through `dn_normal_at_up` could not be closed. The premise now
reads `lift_core H = tInd ind inst args -> ...`. The caller discharges it as
before: `lift_core_chain` gives a chain from `H` to its core, and
`raise_into_ind` identifies the checker's inferred head with the same
inductive. In the `dn_normal_at_up` case the descent lowers the operands to
the inner type `A0` (`type_Lower`) and splits on the inner weak head form
(`whnf_up_inner`): a record, a cofixpoint spine or a neutral, each handled
as at the top. No root statement changes.

---

## 82. `irr_free` reads through lifts (merge of `fully-annotated-syntax`, 2026-11-09) (RULED 2026-11-09)

RULED 2026-11-09: go ahead (notes 82 to 86).

Their side added `irr_free` (`pcuic/theories/PCUICAst.v`) with a catch-all
`true` and the decision theorem `template_irr_free_trans`
(`template/translation/PCUICToTemplateVariance.v`), which states that
`irr_free t` agrees with its Template counterpart on `trans t`. Since
`trans (tUp s s' A) = trans A`, the catch-all made the theorem false: for
`A` containing an irrelevant binder, `irr_free (tUp s s' A) = true` while
the Template side answers `false`. Decision: `irr_free` gets the case
`tUp _ _ A => irr_free A`. The lift sorts are ignored, as `irr_free` already
ignores the sorts of binder annotations; the Template theorem then holds
unchanged.

## 83. Lift erasure relates case indices (merge of `fully-annotated-syntax`, 2026-11-09) (RULED 2026-11-09)

RULED 2026-11-09: go ahead (notes 82 to 86).

Their commit d4f140b01 (inductive occurrences in case indices) makes
`annotation_skeleton` keep `pindices := map annotation_skeleton
p.(pindices)`. Our `lift_erasure` (`PCUICNestedPositivitySyntax.v`) related
parameters, context and return type of a case but not its indices, so
`lift_erasure_skeleton` became false: two cases differing only in their
indices are lift-erasure related yet have different skeletons. Decision:
`le_case` gains the premise `All2 lift_erasure p.(pindices)
p'.(pindices)` (the custom eliminator, reflexivity, transitivity, lifting,
substitution and swap lemmas follow; `lift_erasure_case_inv_indices`
exposes it). Every producer of a `lift_erasure` on cases already relates
the indices pointwise, so no root statement changes.


## 84. The declaration uniformity reader contract under lifts (merge of `fully-annotated-syntax`, 2026-11-09) (RULED 2026-11-09)

RULED 2026-11-09: go ahead (notes 82 to 86).

Their new `TemplateDeclarationUniformityKernel.v` (commit e795361ee)
states a reader contract `declaration_uniform_reader_contract` with two
fields that are false once lifts exist.

- Classification asked for the raw sort the reader computes for `trans t`
  to be the sort of a type of `t`. With lifts, `trans (tUp s s' A) = trans A`,
  so the reader computes the sort of `A`'s type (`s` or below), while `t`
  lives in `tSort s'`. Counterexample: `t := tUp Prop Type0 P` with
  `P : Prop`. Decision: the field now states, like our
  `nested_source_sort_total`, that some type `A : tSort s` of `t` and the
  computed `r` agree on `Sort.is_sprop`, which is all the checker uses (the
  proof/non-proof split).
- The parameter comparison took two independently typed argument lists.
  Under lifts, a compared pair needs a common type (note 45c), so the field
  now takes `nested_uniform_typed` instead. To produce it, the reflection,
  completeness and totality theorems carry, for every member `j` of the
  block, `nested_parameter_instance (mkInd owner.mind j) u Γ ps` (lifted
  under binders by `nested_parameter_instance_lift`), obtained at the roots
  from the new `nested_formal_parameter_instance_at` (any declared member,
  the old lemma is now its instance at member 0).

Both changes weaken hypotheses or premises only inside the checker's
internal contract; the kernel roots in `TemplateNestedUniformPositivity.v`
keep their statements. A lift case `dus_up` is added to
`declaration_source` and the reflection peels lifts with
`declaration_peel_lifts`.

## 85. A recursive-shape lemma of the set model is false under lifts (merge of `fully-annotated-syntax`, 2026-11-09) (RULED 2026-11-09)

RULED 2026-11-09: go ahead (notes 82 to 86).

Their `ModelBlocks.decompose_prods_recursive_shape` derived
`SupportedSpec.prod_ind_shape` from the conclusion of
`FixShape.decompose_prods`. On our side `decompose_prods` reads through
lifts and `prod_ind_shape` does not, so the lemma is false:
`t = tUp s s' (tInd {kn,0} u [])` decomposes to the `tInd`, yet
`prod_ind_shape kn t = false`.

Decision: the lemma is deleted. `recarg_pos_shape` takes a `plain_tel`
premise and obtains the shape from `rec_args_prod_shape`; both callers
(`ModelBlocks`, `ModelGenericBlocks`) pass `plain_tel_ctor`. The
supported-fragment specification (`SupportedSpec.v`) is unchanged.

## 86. The set model's nested-positivity port under lifts (merge of `fully-annotated-syntax`, 2026-11-09) (RULED 2026-11-09)

RULED 2026-11-09: go ahead (notes 82 to 86).

Their new setmodel G3/G4 files are ported with lifts read as the identity
in the model (note 77). Points to review:

- No positivity step strips a lift at the head of a field type (it would
  change the sort). The expanded field keeps it (`nef_up`), and a
  setmodel-local `material_reduction` (binder step, under a lift, under a
  product, transitive) replaces `nested_binder_reduction` in the material
  reductions; `material_reduction_comparison` closes the lift case with
  `conv_Up`.
- Setmodel statements that call safechecker lemmas now carrying
  `DeepNormalizationIn Σ` (the normalization assumption of the safechecker,
  passed as a hypothesis as everywhere else) bind it next to
  `DeclarativeNeutralInjectivity`. No new open assumption.
- `typing_types_comparison` is gone on our side (two types of a term need
  not be convertible under lifts). `staged_type_proof_conflict` uses
  `typing_unique` (a chain of conversions and lifts) and the new
  `staged_chain_interpretation` (both ends of a chain have the same
  interpretation).
- New lift constructors mirroring `cpa_up`/`canc_up`: `nfs_up`, `nfe_up`,
  `gfe_up`, `gpa_up`, `sus_up`, `cop_up` and the field `ei_up`.
  `prod_ind_shape` and `rigid_source` still exclude lifts.
- `nested_typed_generic_field_reflect` gains `declared`/`named` premises,
  as in our earlier safechecker port; `anc_recursive` takes its
  `up_reduct`/`up_of` premise, so eleven test and extraction proofs build
  it. No expected answer changes.

## 87. Lifts at arities: codomain cumulativity inside terms (RULED 2026-11-09: go ahead with arity lift for cumulativity)

RULED 2026-11-09, user's wording: "go ahead with arity lift for cumulativity".

Motivation. With `f : (nat -> Type) -> nat` and `h : nat -> nat -> Set`,
Rocq accepts `f (h 0)` by codomain subtyping. Our lift `tUp s s' A :
tSort s'` only lifts types, so the only PCUIC elaboration of `f (h 0)` is
the eta expansion `f (fun x => tUp Set Type (h 0 x))`, whose translation is
not the input. Note 63 therefore rejects such terms at inner positions
(checks inside terms never eta expand); only a constant's whole body falls
back to the Cumul check with eta (note 69), read back up to eta (notes 74
and 76). The same gap rejects note 46's `Q (h 0) p` for `P : (nat -> Type)
-> Type`.

Design (ruled):
- The lift carries a telescope: `tUp Δ s s' f : Π Δ. tSort s'` whenever
  `f : Π Δ. tSort s` and `leq_sort s s'` (Prop is never below Type). The
  empty telescope is today's lift. The node carries what its rule needs.
- Conversion: `tApp (tUp (x:A, Δ) s s' f) a ≡ tUp Δ[a] s s' (f a)`, a
  reduction-like rule stated and kept typed like the existing lift rules.
- Erasure: `trans` drops the lift, as today, so the translation of the
  elaboration of `f (h 0)` is `f (h 0)` itself.
- The open assumptions `Property1` (its `dtca_Up` part) and
  `DeepNormalizationIn` are restated for the generalized lift. They stay
  assumptions; no other assumption is added.
- Checker: at rigid heads, when the inferred type raises strictly into a
  product codomain, the checker elaborates with the telescope lift instead
  of rejecting. The note 63 restriction goes; the constant body eta
  fallback (note 69) and the eta readback (notes 74, 76) are retired if the
  checked environment becomes the exact view of the input again.

## 88. Representation of the arity lift (decided, to review)

Decision. The telescope lift of note 87 is a new constructor
`tUpA (T : term) (s' : sort) (f : term)` next to `tUp`, rather than a
telescope argument added to `tUp`:
- `T` is the type of `f`, a syntactic arity `Π Δ. tSort s` whose first
  binder exists (`T` is a `tProd`); the rule types the node at
  `arity_up T s'`, the arity with its conclusion replaced by `tSort s'` and
  the product sorts it stores recomputed. So the node's type is a function
  of the node (fully annotated syntax), and `s` is read off `T`.
- The empty telescope is the existing `tUp s s' f`: the lift-beta rule
  `tApp (tUpA (Π x:A. B) s' f) a ≡ up_at B[a] s' (f a)` builds `tUp` when
  `B[a]` is a sort and `tUpA` otherwise (`up_at`). Every existing lemma and
  rule about `tUp` keeps its statement; Raise and Lower stay at `tUp` (El of
  a lift is only meaningful at a sort).
- Storing `T` as a term rather than a context `Δ` keeps the syntax free of
  a new nested list, so renaming, substitution, closedness and the term
  induction principles get a plain three-field case.
- `tUpA` is the LAST constructor of `term`, so positional patterns on
  `term` keep their meaning.
- `type_UpA` also types the stored arity `T` (a premise `T : tSort sT`),
  so induction on typing has a hypothesis for it; the size of a typing
  derivation and every typing induction principle carry it.

## 89. When an arity lift is a weak head value (RULED 2026-11-09)

RULED 2026-11-09: ok with 89.

Superseded in part by note 94 (A), ruled 2026-11-10: the side condition of
`dn_step_app` and the eager push "whatever the lifted function" below are
gone. `dn_step_app` has no side premise, and `dn_upA_beta` fires only when
the lifted function is a weak head normal form. The rest of this note
stands.

Decision. In the normalization judgments (`normal_derivation`,
`certified_derivation`):
- `tUpA T s' f` is a weak head normal form when `f` is one
  (`dn_whnf_upA` takes `whnf f`).
- Otherwise it reduces under the lift: `dn_step_upA` steps `f` to `f'` and
  `tUpA T s' f` to `tUpA T s' f'`.
- `dn_step_app` excludes a `tUpA` head (a side condition
  `match f with tUpA _ _ _ => False | _ => True end`), so the lift-beta step
  `dn_upA_beta` is the only step of `tApp (tUpA ..) a`, whatever the lifted
  function. Steps stay deterministic.
- A deep normal form eta-expands an arity lift at its product type
  (`dn_normal_fun`), and the expansion's body computes by `dn_upA_beta`, so
  deep normal forms never contain an unapplied arity lift.

Reason. Erasure determinism needs every weak head normal form to be stuck
after erasure. The erasure of `tUpA T s' f` is the erasure of `f`. If the
lift were a value whatever `f` is (the first version of this note), a
reducible `f` would give a weak head normal form whose erasure still steps,
and `kept_red_agreement` (equal erasures reduce to weak head normal forms of
equal erasures) would fail for `f` against `tUpA T s' f`. Requiring `whnf f`
makes the lift's erasure as stuck as `f`'s. No rule pushes the lift into a
lambda: `tUpA T s' (tLambda ..)` is a value whose erasure is a lambda.

## 90. The open assumptions under the arity lift (RULED 2026-11-09)

RULED 2026-11-09: go with 90 and 91.

`Property1` (`DeepTypeCtorInjStatement`) is unchanged in text. It relates two
weak head normal types, and an arity lift is never a type: `tUpA T s' f` is
typed at `arity_up T s'`, a product, and a chain never relates a product to a
sort (`chain_prod_sort_absurd`, `upA_not_type`). So `dtca_Up` keeps its sort
lift shape and no `tUpA` case is needed. `DeepNormalizationIn` keeps its text
too; its meaning changes through `deep_normal`, whose derivations gain the
three arity lift rules of note 89 (`dn_upA_beta`, `dn_step_upA`,
`dn_whnf_upA`). So the approved extension of both assumptions is exactly the
extension of the normal derivation judgment, with no new statement.

In the erasure determinism proof, `not_up` now excludes `tUpA` as well, since
every use is about a type or a neutral, and `whnf_upA_peel` reads a relevant
weak head normal form through its arity lifts before the stuck analysis.

## 91. Downstream views of the arity lift (RULED 2026-11-09)

RULED 2026-11-09: go with 90 and 91.

- SUPERSEDED by note 92 (ruled b, implemented): the skeleton erases the
  arity lift again and the guard strips it where it compares with
  variables (`strip_lifts`). The bullet as first ruled, no longer the state
  of the code: the annotation skeleton keeps an arity lift as a node,
  `tUpA (tSort Type0) Type0 (skeleton f)`, instead of erasing it as it
  erases `tUp`. The guard checker compares indices and uniform parameters
  with variables up to `strip_up`; if the skeleton erased the arity lift,
  a lifted variable `tUpA T s' (tRel k)` would pass on the skeleton and fail
  on the annotated term, so the skeleton run would not agree with the
  annotated one. A lifted variable in such a position is therefore rejected
  by the guard (a completeness gap only; the template guard sees through it).
- Positivity reduction never steps an arity lift: `lift_erasure` relates
  two arity lifts congruently on their bodies (`le_upA`), with the arity a
  free annotation, and has no rule dropping an arity lift.
- The occurrence checks (`no_ind_occ`, `all_ind_occ`, `noccur_plain`,
  `irr_free`) and `pcuic_supported` read the body of an arity lift only:
  `trans` drops the arity annotation.
- The typed conversion view recognises `tUpA T s' f` as weak head normal
  when it recognises `f` (`guarded_whnf_head_using` is now a fixpoint), and
  a guard position under an arity lift is a guard position of its body
  (`rgp_upA`).

## 92. The skeleton marker and the Template guard coincidence (RULED 2026-11-09)

RULED 2026-11-09: b.

Ruled design: the annotation skeleton erases the arity lift again, as
`trans` does, and the guard's comparisons with variables (the index check
and the uniform prefix of `PCUICFixShape.v`) strip arity lifts as well as
type lifts through a strip local to the guard; PCUIC's `strip_up` is
unchanged. The skeleton is then again a function of the erasure.

Implemented. `annotation_skeleton (tUpA T s' f)` is the skeleton of `f`
(`Syntax/PCUICAnnotationSkeleton.v`). The local strip is `strip_lifts`, next
to the uniform prefix check in `pcuic/theories/PCUICInductiveRenaming.v`
(the prefix check `recarg_prefix_ok` lives there, so the strip does too); it
removes `tUp` and `tUpA` nodes at the head. It is used at exactly two
places: the uniform prefix (`recarg_prefix_ok`) and the index check of
`def_shape_lk` in `PCUICFixShape.v`. Everything that reads a TYPE in the
guard (`strip_prods`, `strip_up_s`, the product walks) still uses `strip_up`:
a type is never an arity lift (note 90). The other comparisons of the guard
with a variable (the recursive argument of a call, the scrutinee of a match
on it) strip nothing, as before. The skeleton run agrees with the annotated
one by `skel_tRel`, now stated with `strip_lifts`.

One reader of types had to follow (found when the skeleton lemmas were
rebuilt): `decompose_prods`, the total product walk of the uniform prefix
check and of the induction hypothesis entries, now walks through an arity
lift as it walks through a type lift (`tUpA _ _ f => decompose_prods f s`).
It is the only type reader with a default answer: on a head it does not
recognise it says "not a recursive argument" and the check passes, where the
partial readers (`strip_prods`, `strip_up_s`) fail. With the lift erased by
the skeleton and kept by the walk, the annotated run would pass at an
(ill typed) arity lift whose skeleton is a recursive argument, and
`decompose_prods_skel`, the agreement of the two runs, would be false. On a
typed type the clause never fires. The partial readers need no change: at an
arity lift the annotated run fails, so it has nothing to agree with.
The text below is the finding as it was submitted.

Checked on request after the ruling of note 91: the completeness roots
(`check_template_kernel_environment_complete`, the nested and the untyped
ones) keep their statements. They take `TemplateGuardCoincide` and
`TemplateGuardObligations` as class arguments and never mention the
structural guard, and the only instances in the repository are the ones of
the unguarded guard (`TemplateDirectUnguardedGuard.v`), which reads no term.
No root needs a new premise.

Note 91 called the marker "a completeness gap only". That is accurate for
PCUIC alone and inaccurate for the pairing with a Template guard. The
structural guard is `skeleton_accepted`, a function of the annotation
skeleton, and `TemplateGuardCoincide` (F1.9) is stated for every block, typed
or not, through the erasure `template_erased_definition` (which is `trans`).
With the marker the skeleton is no longer a function of the erasure, so the
coincidence is refutable at the structural guard, whatever the Template
guard. Counterexample (read off `PCUICFixShape.v`, the index check
`map strip_up (skipn P args) == rev (map tRel ..)`; not run): take a block
`mfix1` the guard accepts, whose recursive argument has type `I pars (tRel k)`
with `tRel k` an index variable, and `mfix2` equal to it except that the
index is `tUpA T s' (tRel k)`. Both have the same erasure, since `trans`
drops the lift. The guard accepts `mfix1` and rejects `mfix2` (the skeleton
of the index is the marker node, which `strip_up` does not remove). The two
equivalences of the class then give `fix_guard mfix1 <-> fix_guard mfix2`,
which is false. Restricting the class to typed blocks (the open question of
F1.9) does not repair the pairing with a guard that reads only the erased
block: `mfix2` can be typed, and its erasure does not show the lift.

Options.

- (a) Keep the marker (the ruling of note 91, the current state of the
  code). Nothing proved today breaks. A later instance of
  `TemplateGuardCoincide` for the structural guard is then impossible as the
  class is stated.
- (b) Follow the plan's wording, "strip_up through arity lifts": the
  skeleton erases the arity lift again, as `trans` does, and the comparisons
  of `PCUICFixShape.v` with variables (the index check and the uniform
  prefix) strip arity lifts as well as type lifts, through a strip local to
  the guard (PCUIC's `strip_up` stays as it is). The skeleton is again a
  function of the erasure. Cost: the lemmas on `strip_up` of the
  `PCUICFixShape*` files and the uses of the index check in the guard
  correctness proofs and in `setmodel/theories/ModelFix.v` gain the lifted
  variable case. Not estimated in detail.

Decision at submission: (a) stays in the code because it is ruled; (b) is
the candidate if the pairing of the structural guard with a Template guard
matters. Ruled (b) since, and implemented (see the top of this note).

## 93. Positivity reduction and the arity lift (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 93 and 96".

Question left open by note 87: positivity reduction
(`pcuic/theories/PCUICPositivityReduction.v`) has the lift dropping steps
of note 61 for `tUp`, and nothing for `tUpA`. Does it need a step for an
applied arity lift?

Decision, in two stages.

1. As long as the elaborator never produces an arity lift (the checker
   before the change of the direct check to inference plus cumulativity),
   there is NO step. Completeness is unaffected: the spec has no new step
   for the Template checker to follow. Soundness is unaffected: the
   annotated environment the checker builds contains no `tUpA`. The lift
   erasure relation of the nested positivity proofs keeps an arity lift on
   both sides (`le_upA`, a congruence, stored arities unrelated because the
   skeleton forgets them). This is the state of the code.

2. Once the elaborator produces arity lifts, ONE step is needed, and it is
   the positivity twin of the conversion rule `dn_upA_beta`, not a drop:

       tApp na sA sB A B (tUpA (tProd na0 sA0 sB0 A0 B0) s' f) a
         ~>  up_at (B0{0 := a}) s' (tApp na0 sA0 sB0 A0 B0 f a)

   Why it is needed. Take `F : (nat -> Type@{big}) -> Type := fun g => g 0`,
   `h : Type -> nat -> Type := fun X _ => X`, and
   `Inductive I := c : F (h I) -> I`. Rocq accepts it. The argument `h I`
   has type `nat -> Type@{i}` and is used at `nat -> Type@{big}`, so its
   elaboration is `F (tUpA _ _ (h I))`, which positivity reduction unfolds
   to `tApp (tUpA _ _ (h I)) 0`. The Template checker reads the erasure
   `h I 0` and reduces on to `I`; without the step the annotated side is
   stuck at a term that mentions `I` and is not a recursive occurrence, so
   the accepted declaration would have no positive annotated counterpart.

   Why not a drop, as for `tUp` in note 61. Unlike `tApp _ (tUp ..) _`,
   the redex is typable, and the direct (typed) positivity path inverts the
   typing of every term it meets. The dropped term
   `tApp na sA sB A B f a` is ill typed: the stored codomain `B` is the
   lifted one. The rule above is the conversion rule, so subject reduction
   is the existing one. The twins of `pos_up_case`, `pos_up_proj` and
   `pos_up_fix_arg` are not added: an arity lift has a product type, so it
   is never a scrutinee or a recursive argument of a typed term, and the
   untyped nested path only meets arity lifts that both sides carry.

   What it costs, so that the next reader does not rediscover it. The step
   is silent on the Template side (`trans` erases the lift), and it is
   typable, so `positivity_step_typed_real`
   (`typing/PCUICNestedPositivitySpec.v`) becomes false and
   `direct_positivity_step_trans` (`typing/TemplateDirectPositivity.v`)
   must allow a silent step with a decreasing size, as the nested path
   already does with `positivity_drop`. For the nested path `le_upA` must
   then relate the two stored arities, so that both sides step alike.

## 94. The applied arity lift is not an evaluation frame (RULED 2026-11-10)

RULED 2026-11-10: ok, go for A.

**Finding.** Notes 87 to 89 fixed the certified reduction of the arity
lift as EAGER: `dn_upA_beta` pushes an applied lift whatever the lifted
function, `tApp (tUpA (x:A,B) s' f) a ~> up_at B[a] s' (tApp f a)`;
`dn_step_app` carries the side premise "the head is not an arity lift";
an unapplied lift steps inside (`dn_step_upA`) and is a value once its
function is one (`dn_whnf_upA`). With these rules the function position
of an application is no longer a forced evaluation position:
`tApp x b` with `x = tUpA T s' f`, `f` not a weak head normal form, steps
by the push, which is neither a step of `x` under the application nor a
contraction at a value `x`. The Template head simulation
(`template/TemplateConversionHeadRanks.v`,
`template/TemplateConversionPartialProofs.v`, copies in
`typing/TemplateStaged.v`) is built on exactly that frame property:

- `template_head_step_mkApps` (a step of `f` is a step of `mkApps f args`)
  is false at an arity lift `f` with `args` nonempty;
- `template_application_frame_steps` (a step of `tApp x b` is a step of
  `x`, or `x` is a value) is false at such an `x`;
- `template_spine_head_bound` (the head of a spine has a reduction task no
  larger than the spine's) is FALSE, not merely harder to prove.

**Counterexample to the size bound.** Take `f : nat -> Set` with a long
weak head reduction, and
`x = tUpA (nat -> Type2) Type3 (tUpA (nat -> Type1) Type2 (tUpA (nat -> Set) Type1 f))`.
Unapplied, every step of `f` runs under three `dn_step_upA`, so its
certificate has size `c + 3`. Applied to `b`, the three lifts are pushed
to the root as type lifts, `dn_up_up` collapses them into ONE `tUp`, and
every step of `f` then runs under `dn_step_up` and `dn_step_app` only:
size `c + 2`. After a constant number of steps the task of the head `x`
is larger than the task of `tApp x b`, so the well-founded induction on
certificate sizes (`template_head_task_size`, `template_task_lt`) cannot
call its hypothesis on the head, which is how every "an atom reduces under
a spine" case concludes (`template_partial_reducing_application_head`).

This is independent of the checker change: completeness quantifies over
every typed annotated term, and an applied arity lift over a function that
still reduces arises by substitution (`F (tUpA _ _ (h 0))` with
`F := fun g => g 0`).

**What still holds, and is done.** The conversion rules (`cumul_UpA`,
`cumul_upA_beta`), typing, and everything that is not about certified
steps: the typed group, the guard, the surface step with its beta through
lifts (`source_beta`), the origin spine through lifts, the erasure
agreement (all compile, see the handoff).

**Options.**

- (A) LAZY rule, recommended. `dn_upA_beta` gets the premise that the
  lifted function is a weak head normal form (a certificate in `Type`),
  and `dn_step_app` loses its side premise. Then `tApp [] b` and
  `tUpA T s' []` are ordinary evaluation frames, every frame lemma and the
  size bound hold unchanged, the Template reduction stays in step (it
  evaluates the erased function in head position too), and the push is a
  silent step at a value. Erasure determinism is unaffected (the value
  forms are the same). Cost: the certified rules in pcuic and their
  users (`PCUICDeepNormal.v`, `PCUICNormalCertificate.v`, determinism in
  `PCUICNormalComplete.v`, `PCUICNormalCertificateRename.v`,
  `PCUICErasureNormalDeterminism.v`), and the typed machine
  (`typed/PCUICSafeConversionView.v`, `upA_beta_head_step` and the
  application case of `recursive_computational_head_body`), which must
  produce the weak head normal form certificate of the function when its
  head has no step. No computable certifier exists in `Type` today
  (`retained_whnf_head` is squashed and needs typing), so (A) needs one
  (about 25 value and neutral rules, each a lookup) with its completeness.
  A premise in `Prop` is not enough: the frame lemma needs a sized
  certificate.
- (B) Keep the EAGER rule and rebuild the Template head simulation: a
  measure in which lift frames weigh nothing, general evaluation contexts
  in place of `template_wrap w (mkApps t outer)`, and a simulation of the
  push with the collapse of root type lifts. This touches every size
  argument of the template group, and the untyped checker and nested
  positivity probably need the same.
- (C) A Template side lemma "the weak head normal form of `X args` is that
  of `(whnf X) args`" for a non atomic `X`, proved on executions. It would
  remove the need for the head's own task, but the simulation was designed
  to avoid exactly this lemma, and it has no termination measure at hand.

Not decided here: (A) changes the reduction rule of notes 87 to 89, and
(B) changes the structure of the Template simulation; both are beyond a
small spec question. The safechecker port stops at
`template/TemplateConversionHeadRanks.v:255`.

## 95. Step uniqueness under the lazy push is part of determinism (RULED 2026-11-10)

RULED 2026-11-10: go with 95.

**Context.** Note 94 (A) makes `dn_upA_beta` take a weak head normal form
certificate of the lifted function and removes the side premise of
`dn_step_app`. The declarative rules are unchanged. Three consequences in
`pcuic/theories/Conversion` were not foreseen by note 94 and are decided
here.

**(a) Uniqueness of the weak head step is no longer a syntactic lemma.**
The two steps of `tApp (tUpA T s' f) a`, inside `f` and the push, are
exclusive only because a weak head normal form does not step. That fact is
the determinism theorem itself (a stuck irrelevant case analysis against
its iota step needs the uniqueness of normal types). So the early lemma
`normal_derivation_step_unique` is deleted, in `PCUICDeepNormalDeterminism.v`
and in `PCUICNormalComplete.v`, and step uniqueness is a component of the
main induction: the clause of `determinism_property` for `nj_step Γ t u` is
`(whnf t -> False) × (forall v, whred1 t v -> u = v)`.
`weak_head_step_unique` keeps its text and is stated after the main
theorem. In `PCUICNormalComplete.v` it now takes `DeepNormalizationIn Σ`
and `Property1 Σ` (it took nothing): the certified determinism theorem
depends on both. Every user already had them in scope. `whred_prefix` and
`whred_joinable_red_l/r` follow it and take the same arguments.

**(b) The relation between the types of two neutrals is directional.**
The main induction used `whred_prefix` (two reductions from one term are
comparable) on reductions of the foreign derivation, which needs step
uniqueness for terms the induction hypothesis does not cover. The relation
is restated so that only our side needs it:
`neutral_types_related Γ A B := forall B', whred B B' -> ∑ C D, whred A C ×
whred B' D × strip_ind_up C = strip_ind_up D`, and the clauses for `nj_red`,
`nj_red_type` (and `nj_type` in the certified file) carry a second
component saying that the reductions of our term are comparable with our
reduction. The spine clause ends with `U = V` in place of
`whred_joinable Γ U V`. `neutral_types_related_sym` and `_of_joinable` are
removed (no user). The conditional lemmas of `PCUICNormalComplete.v` that
used the early step uniqueness (`red_whnf_unique` and its dependents) take
it as a hypothesis `step_is_unique`, discharged by `weak_head_step_unique`
at their one external use.

**(c) Stuck erasures are closed under function prefixes.** In
`PCUICErasureNormalDeterminism.v`, `stuck_at Γ' e` said that a typed term
of erasure `e` steps only by steps erasure does not see. Under the lazy
rule `tApp (tUpA T s' g) a` steps inside `g`, whose erasure is the function
part of `e`. `stuck_at Γ' e` now quantifies over the typed terms whose
erasure is `e` or a function prefix of the spine `e`
(`e = mkApps (ea u) l`). Each stuck rule proves the prefix closed form
(an application by its induction hypothesis, a fixpoint or quotient spine
because a shorter spine is under-applied, atoms have no proper prefix).

**Unchanged.** `Property1`, `DeepNormalizationIn`, the declarative rules,
and the statements `normal_derivation_determinism` is used for
(`deep_whnf_nostep`, `deep_type_unique`, `deep_normal_unique`,
`weak_head_step_unique`, `whred_prefix`). No new assumption.

## 96. The typed machine pushes an applied arity lift in the guarded search (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 93 and 96".

**Context.** Under note 94 (A) the push
`tApp (tUpA (x:A', B') s' f) a ~> up_at B'[a] s' (f a)` needs a weak head
normal form certificate of `f`. The typed machine of
`typed/PCUICSafeConversionView.v` has two searches. The ordinary search
(`recursive_computational_head_step`) is untyped and returns computational
derivations in `Type`. The guarded search (`guarded_head_search_using`) is
typed, returns squashed certified steps, and may ask guard answers. A
lifted function can be a weak head normal form only thanks to typing or to
a guard answer: a stuck case on an irrelevant scrutinee, or a case on a
singleton whose fields are not all proofs, which
`guarded_singleton_neutral_using` certifies without asking any guard. So
no untyped certifier can agree with the typed one, and an ordinary push
would be incomplete.

**Decision.**

- The ordinary search does not push. Its application case is the plain
  frame again (step the function, `dn_step_app`), and every piece of the
  eager rule is gone (`not_upA_test`, the side premise of `shallow_app`,
  the not-a-lift premise of `rgp_app`).
- The guarded search pushes: `guarded_upA_push` fires when the function of
  an application is `tUpA (tProd ..) s' f`, `f` has no guarded step, and
  `guarded_whnf_head_using compare_guard Γ f` certifies `f`. The guarded
  search block moved after `guarded_whnf_head_using`, and now depends on
  `hHeads` like that certifier.
- Where the machine used the ordinary step alone and concluded "no step,
  no guard query, hence weak head normal", it now falls back to the
  guarded search at `empty_guards`: `bilateral_ordinary_head_step`, and the
  right step of a pair of projections of constructors.
- Properties (`PCUICSafeConversionHeadProgress.v`): `guarded_search_empty`
  ("the guarded search finds nothing at empty guards") is false now and is
  deleted with its helpers. `guard_free_head_failure_whnf` takes the
  hypothesis that the guarded step at empty guards is `None`;
  `bilateral_ordinary_failure` and the two `inspect_origin_*_stopped`
  lemmas carry that fact in place of "the ordinary step is `None`"
  (`guard_free_step_ordinary` recovers the latter). Progress of the push
  case is `guarded_body_upA_push`, by `guarded_whnf_head_total` with the
  guard coverage lowered through `rgp_app` and `rgp_upA`.

**Unchanged.** The view results, the statements of the totality and
soundness theorems of the typed checker, and the early users of
`view_head_step` (heuristic attempts and the eta type step), which stay
ordinary. No new assumption.

**Alternative rejected.** An untyped `Type` level weak head normal form
certifier for the ordinary search, with an agreement lemma against the
guarded certifier at empty guards: the agreement is false on a singleton
case with non-proof fields.

## 97. The Template model contract gains an induction principle on calls (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 97, 98 and 99".

**Question.** `trans` erases an arity lift, so the source spine
`mkApps (tUpA T s' f) args` is the Template spine `mkApps (trans f) args'`.
When `f` reduces, the source evaluates `f` under the lift first (note 94),
then the whole spine again. Template instead evaluates `trans f` as the
head of the spine. The old proof of the matching fact for an ordinary head
(`template_partial_reducing_application_head`) used
`template_application_spine_no_prefix`, whose new hypothesis `plain` (the
head is not a lift) is not provable here, and the lift case had no proof at
all. The model contract `template_local_model` exposed calls only through
constructors and inversions, with no way to argue by induction on an
execution.

**Decision.** The contract gains three fields, all proved for the single
instance `template_backend_local_model` (no assumption):

- `template_local_grd`, `template_local_grd_inv`: introduction and
  inversion of a guard node of an execution tree.
- `template_local_call_ind`: for a predicate `P` on requests and results,
  if every local request whose step tree runs with all recursive calls
  satisfying `P` (the new inductive `template_exec_with call P tree value`)
  satisfies `P`, and every non local request satisfies `P`, then every call
  satisfies `P`. The backend proof is strong induction on the graph of the
  partial fixpoint (`graph_strong_ind`, `orec_returns_with`).

With it, the generic section of `TemplateConversionPartialProofs.v` proves
by induction on executions:

- `template_generic_whnf_value`: an answer of the evaluator answers itself.
- `template_generic_whnf_spine`: if `whnf X = Some R` and
  `whnf (mkApps R l) = r` then `whnf (mkApps X l) = r`.

**Use.** `template_partial_reducing_application_head` and its wrapped twin
now conclude by `template_generic_whnf_spine`, with no case analysis on the
answer of the head and no `no_prefix` or `plain` hypothesis. The new
`template_partial_wrap_reducing_lift_head` is the same argument for a lift
at the head, ranked by `template_wrap_lift_smaller`
(`TemplateConversionHeadRanks.v`). `template_partial_head_step` gets its two
missing cases: `dn_upA_beta` is silent on the Template side
(`trans_up_at`), and `dn_step_upA` evaluates the lifted function as the
head of the Template spine.

**Unchanged.** The statements of `template_partial_head_step`, of the
partial checker's verdict theorems, and of every root. No new assumption.

**Alternatives rejected.** (A) Extending the atom analysis of
`template_generic_flat_application` with a lift case: the answer of the
lifted function can itself be an application, which needs the same spine
lemma. (B) A source side lemma flattening lifts in spines before the
simulation: it changes the ranked tasks, hence the order.

## 98. The positivity twin of the lazy push (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 97, 98 and 99".

**Question.** Note 93 (ruled) says that once the elaborator produces arity
lifts, positivity reduction gets one step, "the positivity twin of the
conversion rule `dn_upA_beta`". Note 94 (ruled later the same day) made
`dn_upA_beta` LAZY: it fires only when the lifted function is a weak head
normal form, and `dn_step_upA` reduces the function under the lift first.
Which rule is the positivity twin: the unconditional one displayed in note
93, or the lazy one?

**Finding.** The unconditional rule cannot be kept. Every typed positivity
step must be a computational head step
(`positivity_step_computational`, `typing/PCUICNestedPositivitySpec.v`:
`positivity_step Σ Γ t u -> typing Σ Γ t T -> D.whred1 Σ Γ t u`); this is
the termination bridge of the positivity checker. With the lazy
`dn_upA_beta`, the unconditional push of
`tApp (tUpA P s' ((fun X => X) g)) a` is not a head step (the head step is
the beta redex under the lift), and head steps are unique (note 95), so the
lemma would be false. Stage 1 of note 93 cannot be kept either once step 5
of the plan lands: `direct_positive_progress` is false at
`tApp (tUpA P s' (tLambda ..)) a`, where Template takes a beta step and the
annotated side is stuck.

**Decision.** The twin is the lazy rule, read through note 94. Two
constructors are added to `positivity_step`
(`pcuic/theories/PCUICPositivityReduction.v`):

    pos_step_upA T s' f f' :
      positivity_step Γ f f' ->
      positivity_step Γ (tUpA T s' f) (tUpA T s' f')

    pos_upA_beta na sA sB A B na' sA' sB' A' B' s s' f a :
      arity_concl B' = Some s -> pos_lift_value f = true ->
      positivity_step Γ
        (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a)
        (up_at (B'{0 := a}) s' (tApp na' sA' sB' A' B' f a))

`pos_lift_value` is syntactic, because the file is imported by
`PCUICTyping` and cannot mention the computational `whnf`: a lambda, an
under applied fixpoint spine (at most `rarg` arguments), or an arity lift
of one of these. These are the values after which Template can take a step
that needs the argument (beta, fixpoint unfolding, reduction of the
recursive argument). On a typed term each of them is a computational weak
head normal form, so `positivity_step_computational` maps the two rules to
`dn_step_upA` and `dn_upA_beta`. At a stuck neutral function neither side
steps, and the positivity criterion reads the two shapes alike (both must
not mention the block).

Consequences, so that the next reader does not rediscover them.

- The push is silent on the Template side (`trans_up_at`). The Boolean
  `positivity_drop` becomes "silent": it is also `true` at `pos_upA_beta`
  and transparent at `pos_step_upA`. `positivity_step_typed_real` is then
  false as stated and is replaced by: a typed silent step is a push.
- A push does not decrease the size (the stored arity is instantiated).
  The measure for silent steps is the lift debt: `debt (tApp f a) = debt f
  + lifts f`, `debt (tUpA _ _ f) = debt f`, where `lifts` counts the arity
  lifts on the head path. A push decreases it by one.
- After the push at a full application the result is `tUp s s' (..)`, which
  `pos_arg_up` reads through before `pos_arg_red` continues, so no step
  under `tUp` is needed. After a push at a partial application the result
  is `tUpA _ _ (..)` under a larger spine, where `pos_step_app` and
  `pos_step_upA` continue.
- `direct_positivity_fix_head_trans`
  (`typing/TemplateDirectPositivity.v`) is false at
  `tUpA T s' (tFix ..)`; its hypothesis `spine_unlifted` must also exclude
  an arity lift at the head, and the callers get it from the push.
- For the nested path `le_upA` must relate the two stored arities (note
  93).

**Cost.** `PCUICPositivityReduction.v` is imported by `PCUICTyping.v`, so
the change rebuilds all of pcuic, the safechecker and the set model.

**State.** PARTLY DONE (commit `ef1798482`): the rule, the silent drop and the
lift debt measure are in pcuic, and the typed direct path builds
(`PCUICNestedPositivitySyntax.v`, `PCUICNestedPositivitySpec.v`,
`PCUICNestedPositivityPlainOccurrence.v`, `TemplateDirectPositivity.v`). The
nested group is repaired after the ruling of note 101 and builds (its
erasure lemma `nested_typed_raw_reduction` treats the silent drop as no raw
step). The kernel, pipeline and set-model sites follow with their groups.

**Alternative rejected.** Keeping the unconditional rule and weakening
`positivity_step_computational` to "some number of head steps reach a
common reduct" would lose the termination bridge as it is used
(`positivity_type_reduct_smaller` relies on step uniqueness).

## 99. The untyped checker's neutral soundness reads plain spines (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 97, 98 and 99".

**Question.** The untyped checker's neutral soundness
(`neutral_sound`, `untyped/UntypedConversionSoundness.v`) is stated for
every source of the two Template terms, below the root lifts
(`strip_up t`). Its readers (`trans_fix_inv`, `trans_prod_inv`,
`trans_rel_inv`, `ordinary_application_origin`, ..) recover the source
node from the Template node. With an arity lift in the syntax they are
false: `trans (tUpA T s' (tFix ds k)) = tFix ..`, and
`trans (tApp (tUpA T s' (tApp x a)) b)` is the flat spine `x a b`, whose
source spine is cut by a lift.

**Decision.** A source is PLAIN when the head of the spine of `strip_up t`
is not an arity lift (then no lift lies on its head path). `neutral_sound`
is stated for plain sources, and its readers take the plainness
hypothesis. Subcalls stay plain: the head of a plain spine is plain, and a
scrutinee has an inductive type, which no spine through an arity lift has.
An arbitrary typed source is first normalized by the declarative push:
every typed `t : A` converts at `A` to a `t°` with the same erasure that
is a stack of root lifts over a plain core (push each lift on the head
path outward with the conversion rule of the applied arity lift, the
congruences `cumul_App`, `cumul_Up`, `cumul_UpA`). The plain cores are
compared, and the join of the lifted terms follows by `join_up_left`,
`join_upA_left` and their right twins, then by transitivity with the
conversion `t ≡ t°`.

**Why not a syntactic strip of inner lifts.** Removing a lift under an
application changes the stored product annotation of that application
(the codomain is the unlifted one), so the stripped term is a function of
the stored arities and instantiations; the readers would then need the
substitution algebra the project avoids.

**State.** DONE: the soundness side is committed (`79b7e09fa`) and the
completeness side builds (`UntypedCompletenessSteps.v`,
`UntypedHeadCompleteness.v`, `UntypedNeutralCompleteness.v`,
`UntypedCaseCompleteness.v`, `UntypedFixCompleteness.v`,
`UntypedGlobalCompleteness.v`); see note 110 for the decisions the
completeness side needed. `untyped_complete`, `untyped_complete_from_tops`
and `untyped_complete_from_obligations` keep their statements.

## 100. Lift erasure relates the stored arities of two arity lifts by shape (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 100 and 101 (A)".

**Context.** Note 98 says that `le_upA`, the rule of `lift_erasure` for an
arity lift, "must relate the two stored arities": the simulation of the push
(`pos_upA_beta`) by the side with fewer lifts needs the other stored arity to
be a product ending in a sort, and the two pushed results to be lifts of the
same kind (`up_at` builds `tUp` at a sort and `tUpA` at a product).

**Problem.** Relating them by `lift_erasure` itself is too strong. The stored
arity is an annotation: `no_ind_occ kn (tUpA T s' f) = no_ind_occ kn f` does
not look into `T`, exactly as at `tApp`. So `nested_swap_fresh_erasure`, which
states that renaming two fresh inductive names in `t` yields a term related
to `t`, is false at `tUpA T s' f` when `T` mentions one of the names: the
renamed arity differs from `T` at an inductive name, which `lift_erasure`
does not allow.

**Decision.** `le_upA T T' s' t' f f'` takes `arity_shape T T'` and
`lift_erasure f f'`. `arity_shape` is a structural function
(`safechecker/theories/typing/PCUICNestedPositivitySyntax.v`): a sort is
related to any sort, a product to a product with related codomains (domains
and names are free), a variable to the same variable, and anything else on
the left is unconstrained. The variable case makes the relation stable under
substitution by related substitutions (`arity_shape_subst`); it is reflexive,
transitive, stable under lifting, implied by `lift_erasure`
(`lift_erasure_arity_shape`), satisfied by any renaming of names
(`arity_shape_map_names`), and it transports `arity_concl` up to the sort
(`arity_shape_arity_concl`), which is all the push reads.

**Consequences.** `lift_erasure_upA_inv` returns `arity_shape T T'`;
`lift_erasure_rect'` has no induction hypothesis for the stored arity. The
skeleton equality `lift_erasure_skeleton` is unchanged, since the skeleton
already forgets the stored arity. No root statement changes.

**Alternative rejected.** Making `no_ind_occ` inspect the stored arity would
let `le_upA` use `lift_erasure`, but it changes the positivity specification
(an occurrence in an annotation would count) and breaks the uniform treatment
of annotations with `tApp`.

---

## 101. Untyped nested positivity reflection is false at arity lifts (RULED 2026-11-10: option A)

Ruling (user, 2026-11-10): "go with 100 and 101 (A)".

This is note 61 again, one constructor later. The untyped reflection
`nested_positivity_reduct_reflect_plus`
(`safechecker/theories/nested/TemplateNestedPositivityReflection.v`, sections
`LiftDrops` and `StructuralReflection`) and the field interpretation built on
it (`nested_typed_raw_argument_reflect` and `nested_typed_raw_container_reflect`
in `TemplateNestedPositivitySoundness.v`, and the termination argument in
`TemplateNestedPositivityTermination.v`) are stated for closed terms with
`nested_head_saturated`, without typing: their terms are container field
instances over a fresh marker that Σ does not declare, and the entry points
type the source in `arities_env Σ kn md`, not in Σ. Ruling 61 (A) made the
positivity reduction total on such terms for `tUp` by dropping a lift at an
elimination position. Ruling 98 added the arity lift with a lazy, typed-shape
rule (`pos_upA_beta` needs a product arity with a conclusion and a lifted
value), and three untyped statements are false with it.

**(1) Reading the recursive binder.** `trans_telescope_binder_eq k t :
template_telescope_binder k (trans t) = telescope_binder k t` fails at
`t = tUpA T s' (tProd na sA sB A B)` and `k = 0`: the Template reader sees
the erased product and answers `Some na`, `telescope_binder`
(`PCUICPositivityReduction.v`) answers `None`. So `nested_fix_reflect` reflects
a fixpoint unfolding that `pos_fix` refuses.

**(2) Reduction.** Take
`t = tApp na sA sB A B (tUpA (tSort s) s' (tLambda ..)) a`. It is closed and
saturated when its parts are, and `trans t` is a beta redex, which the checker
reduces. No `positivity_step` leaves `t`: `pos_upA_beta` needs
`T = tProd ..` with `arity_concl B' = Some s`, `pos_step_app` needs a step of
the head, and `pos_step_upA` needs a step of the lambda. The same happens with
a lift under the arity lift, `tApp .. (tUpA T s' (tUp s1 s2 (tLambda ..))) a`
(the inner term is not a `pos_lift_value` and does not step), and with an
arity lift as a case scrutinee, a projection argument or a recursive fixpoint
argument (`tCase ci p (tUpA T s' (tConstruct ..)) brs`: the checker fires
iota, the reduction has no rule).

**(3) The root.** `comparison_positive_argument_core` and
`nested_positive_argument_core` (`TemplateNestedPositivitySoundness.v`) say
that an argument is positive when its surface core is. With the core that
erasure forces (it strips `tUp` and `tUpA` roots, since `trans` erases both)
they fail at `t = tUpA T s' (tProd na sA sB A B)` with a recursive occurrence
in `B` positive by `cpa_product`: `comparison_positive_argument`
(`common/theories/EnvironmentTyping.v`) has `cpa_up` for a sort lift and no
rule for an arity lift, `cpa_closed` fails on the occurrence, and
`cpa_reduction` has no step. Such a root is reached from a well formed
arity too: with fewer arguments than products the push ends at a root arity
lift, `tApp .. (tUpA (Π x. Π y. Type) s' F) a ~> tUpA (Π y. Type) s' (tApp .. F a)`.

On typed terms none of this happens: `inversion_tUpA_parts` gives the product
arity and the typed function, an arity lift has a product type so it is never
a type, a scrutinee, a projection argument or a recursive argument, and the
typed reflection of this branch (`direct_positivity_reduct_sound`,
`positivity_step_typed_silent`, the lift debt measure of note 98) is proved.
A syntactic replacement for typing does not exist for the same reason as in
note 61: beta moves an arity lift anywhere (`(fun X => X) (tUpA T s' h)`),
and "type position" is not a property of syntax.

Options:

(A) Follow ruling 61 (A): make the positivity specification total on untyped
arity lifts with rules that no typed term can use.
In `PCUICPositivityReduction.v`: a step dropping an arity lift at a case
scrutinee, a projection argument and a recursive fixpoint argument (twins of
`pos_up_case`, `pos_up_proj`, `pos_up_fix_arg`); a step dropping it at an
application head when its arity is not a product with a conclusion; a step
dropping a sort lift directly under an arity lift
(`tUpA T s' (tUp s1 s2 g) ~> tUpA T s' g`); `telescope_binder` reads through
`tUpA` as it reads through `tUp`. In `common/theories/EnvironmentTyping.v`:
`cpa_upA` and `npa_upA`, reading through an arity lift as `cpa_up` and
`npa_up` read through a sort lift. All of these are silent (the erasure is
unchanged), all are excluded on typed terms by `inversion_tUpA_parts`, so
the criterion is unchanged on well typed declarations, and
`positivity_step_typed_silent` and determinism keep their statements. Cost:
the edit in `common` rebuilds every package; each induction on
`positivity_step` gets five more cases, discharged by typing where typing is
present. This conflicts with the standing rule that a rule typing admits no
instance of is removed, exactly as 61 (A) did.

(B) Keep the specification and type the nested instances in Σ extended with a
declaration of the marker, threading that typing through the field
interpretation (61 (B)). The typed reflection of this branch then applies
as it stands. The typed marker environment still does not exist, and the entry
points type their sources in `arities_env Σ kn md`, so the reduction relation
of the specification would have to be related across the two environments.

(C) Keep the specification and the untyped statements, restricted to terms
obtained from typed sources by marker abstraction
(`nested_restore_marker t` typed), with the invariant carried along
`positivity_step` by `positivity_step_typing` and the restore simulations of
`PCUICNestedPositivityAbstraction.v` (61 (C)). No specification change; the
reflection, soundness and termination files of the nested group are restated.

Whatever is ruled, (1) is repaired by letting `telescope_binder` read through
`tUpA` (decided, to review): `tUp` is already read through, the checker reads
the erased telescope, and on typed terms a fixpoint type is sorted, so its
telescope has no arity lift at any root (`telescope_expose` discharges the
case with the typing inversion).

**State.** PARTLY DONE. Option (A) is implemented in `common` and `pcuic`
(`npa_upA`, `cpa_upA`, `telescope_binder` through `tUpA`, the six rules of
`positivity_step`, with the refinements of notes 102 and 103); `common`,
`pcuic`, `template-rocq` and `template-pcuic` build. The safechecker's
inductions on `positivity_step` are repaired in the typing and nested groups,
which build; the kernel and pipeline groups and the set-model sites follow.

---


## 102. The untyped arity lift drops wait for a value, and a cofixpoint under an arity lift is pushed (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 102 to 106 and retire the eta fallback after".

**Context.** Ruling 101 (A) makes the positivity reduction total on untyped
arity lifts by dropping an arity lift at an elimination position. Written
as in the note, the drops overlap with the congruences and with the lazy
push of note 98, and determinism (`positivity_step_deterministic`), which
the ruling asks to keep, fails: `tCase ci p (tUpA T s' c) brs` would both
drop the lift and step under it by `pos_step_case` and `pos_step_upA` when
`c` steps.

**Decision** (`pcuic/theories/PCUICPositivityReduction.v`).

1. Every drop of an arity lift waits for the lifted term to be the value its
   elimination looks for, so it overlaps with no congruence:
   `pos_upA_case`, `pos_upA_proj` and `pos_upA_fix_arg` need
   `pos_elim_value c` (a constructor or a cofixpoint spine, under arity
   lifts); `pos_upA_app` needs `pos_lift_value f || pos_cofix_value f`
   and an arity that is not pushable (`arity_pushable T = false`).
   `pos_upA_up`, the drop of a sort lift directly under an arity lift, needs
   nothing: a sort lift never steps.
2. A sixth rule, `pos_upA_cofix`: an applied arity lift of a cofixpoint spine
   at a pushable arity is pushed, exactly as `pos_upA_beta` pushes a
   `pos_lift_value`. Without it `tApp .. (tUpA (Π x. Type) s' (cofix ..)) a`
   is stuck while its erasure, a longer cofixpoint spine, is a value that an
   outer projection unfolds; with it the lift travels to the end of the spine
   and is dropped there by `pos_upA_proj` or `pos_upA_case`.
3. `lift_debt (tUpA _ _ f) = S (lift_debt f)`: the silent steps now include
   the push and the drops, and `positivity_silent_debt` (a silent step
   decreases the debt) is proved with this count.

All these steps are silent: the erasure of both sides is the same term.
`positivity_drop` answers `true` on the push and on the six rules,
`positivity_push` on the two pushes.

**Typed terms.** None of the six rules has a typed instance, by
`inversion_tUpA_parts`: a typed arity lift has a product arity with a
conclusion (so it is pushable, and never a scrutinee, a projection argument
or a recursive argument, whose types are inductive), its function has that
product type (so it is not a sort lift, whose type is a sort, nor a
cofixpoint spine, whose type ends at a coinductive type). So
`positivity_step_typed_silent`, `positivity_step_computational` and
determinism keep their statements, and the criterion is unchanged on well
typed declarations. No assumption is added.

**Alternative rejected.** Drops without value premises and a confluence
statement in place of determinism: the ruling asks for determinism at its
current statement.

---

## 103. The positivity reduction reads a stored arity up to sort lifts; `arity_shape` becomes equality of signatures (RULED 2026-11-10; revises the relation of note 100)

Ruling (user, 2026-11-10): "go with 102 to 106 and retire the eta fallback after".

**Problem.** With the rules of ruling 101 (A), whether an applied arity lift
is pushed or dropped is read from its stored arity `T`. The stored arity is
an annotation, and lift erasure (`lift_erasure`, note 100) may remove sort
lifts inside it after a substitution. Reading `T` literally makes
`lift_erasure_step_simulation` false on untyped terms. Counterexample: take
`T = Π x. tRel 1` on both sides, and substitute the variable by
`tUp s s' (tSort k)` on the left and by `tSort k` on the right (related by
`le_drop`, and `arity_shape` of note 100 is stable under related
substitutions by design). On the left the arity is `Π x. tUp s s' (tSort k)`:
not a product with a conclusion, so `pos_upA_app` drops the lift. On the
right it is `Π x. tSort k`: `pos_upA_beta` pushes. The two reducts,
`tApp .. f a` and `tUp k r' (tApp .. f' a')`, are not related in the
direction the simulation needs (the right side has one more lift), and no
further step of the right side repairs it. Tightening `arity_shape` alone
cannot help, since the two arities above are related by any relation that
contains lift erasure and is stable under substitution.

**Decision.**

1. The rules read the stored arity through `arity_core`
   (`PCUICPositivityReduction.v`), which removes the sort lifts at the root
   and along the codomains:
   `arity_core (tUp _ _ X) = arity_core X`,
   `arity_core (tProd na sA sB A B) = tProd na sA sB A (arity_core B)`, the
   identity elsewhere. `pos_upA_beta` and `pos_upA_cofix` fire when
   `arity_core T = tProd na' sA' sB' A' B'` with `arity_concl B' = Some s`
   and build their reduct from that product; `pos_upA_app` fires when
   `arity_pushable T = false`, the negation of the same test.
   `arity_core_arity : arity_concl T = Some s -> arity_core T = T`, so on a
   typed term (whose stored arity is an arity, by `inversion_tUpA_parts`)
   the push is literally the rule of note 98; `pos_upA_beta_arity` and
   `pos_upA_cofix_arity` state the rules at a syntactic product.
2. `arity_shape T T'` (`PCUICNestedPositivitySyntax.v`) is redefined as
   equality of signatures, `arity_sig T = arity_sig T'`, where the signature
   reads through sort lifts and records the products and what ends them:
   a sort, a variable (kept, for stability under substitution), or anything
   else. It is an equivalence, stable under lifting and related
   substitutions, implied by `lift_erasure`, satisfied by any renaming of
   names, it preserves `arity_pushable` (`arity_shape_pushable`), and it
   transports a pushable core to a pushable core with related codomains
   (`arity_shape_prod`). This replaces the one-directional structural
   function of note 100, in which a left side that is neither sort, product
   nor variable was unconstrained; `le_upA` keeps its statement.

**Consequences.** `lift_erasure_step_simulation` holds for the extended
reduction. No root statement changes; typed terms see the same rules.

**Alternatives rejected.** A cross rule relating a dropped lift to a pushed
one, or commuting rules between `tUp` and `tUpA`: the first breaks the
direction of lift erasure, the second adds non silent overlaps that
determinism excludes.

---

## 104. The positivity step substitution theorem takes a pushable-arity hypothesis (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 102 to 106 and retire the eta fallback after".

**Problem.** With the rules of ruling 101 (A) and note 103, the statement

    nested_positivity_step_substitution Γ t result :
      positivity_step Σ Γ t result ->
      positivity_step Σ Γ (subst values offset t) (subst values offset result)

(`safechecker/theories/nested/PCUICNestedPositivityTransport.v`) is false on
untyped terms. Counterexample: `t = tApp .. (tUpA (tRel 0) s' (tLambda ..)) a`.
The stored arity `tRel 0` is not pushable, so the only step is `pos_upA_app`,
which drops the lift: `t` steps to `tApp .. (tLambda ..) a`. Substitute
`tRel 0` by a product ending in a sort, `Π x : A. tSort k`. The stored arity
is now pushable, `pos_upA_app` no longer applies, and by determinism the only
step of the substituted term is `pos_upA_beta`, whose reduct is
`tUp k s' (tApp .. (tLambda ..) a)`: not the substituted reduct. The other
six arity lift rules, and all the older rules, are stable under
substitution; the failure is exactly a stored arity whose tail is a free
variable. No typed term has one (`type_UpA` stores a product with a
conclusion).

**Decision.** The step theorem gets one more hypothesis, the reduction
metadata of the source, in which an arity lift now records that its stored
arity is pushable:

    nested_reduction_metadata Σ (tUpA T _ f) =
      arity_pushable T && nested_reduction_metadata Σ f

The hypothesis is `nested_reduction_metadata Σ0 t` for any environment `Σ0`
(only the pushable conjuncts are read); the reduction version takes the
metadata in `Σ.1` and uses that a step preserves it
(`nested_reduction_metadata_step`). Under the hypothesis the `pos_upA_app`
case is vacuous. Every typed term has the metadata
(`typing_reduction_metadata`, through the premises of `type_UpA`), so every
caller that reduces a typed term, or a term already known to carry the
metadata, keeps its statement. Hypothesis free corollaries without callers
get the same hypothesis or are removed.

**Consequences.** No root statement changes. `positivity_step_typed_silent`,
`positivity_step_computational` and determinism keep their statements (ruling
101 (A)).

**Alternatives rejected.** (h) Making an arity lift over a stored arity with
a free variable tail stuck: the untyped reflection
`nested_positivity_reduct_reflect_plus` holds of all terms, with no closedness
hypothesis, so a stuck term would be a new failure of ruling 101 (A)'s
totality. Restricting the theorem to closed stored arities: closedness is not
preserved under binders, the metadata is.

**State.** DONE: `nested/PCUICNestedPositivityTransport.v` is repaired and
builds; `nested_reduction_metadata` at an arity lift is
`arity_pushable T && nested_reduction_metadata f`, and the users in the
nested group (`nested_metadata_step_prefix`, `nested_metadata_reduction_guard`)
split it.

---

## 105. The check is inference followed by the Cumul comparison; the pushes into lambdas, lets and redex spines are retired (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 102 to 106 and retire the eta fallback after".

**Problem.** Step 5 of the arity lift plan: the checker should accept inner
cumulativity (`f (h 0)` where `h 0 : nat -> Type@{0}` is used at
`nat -> Type@{1}`) by elaborating one arity lift, not by eta. The check
`direct_check_with` pushed the expected type into lambdas, lets and beta
redex spines, and compared rigid terms by a head reading followed by
conversion. Its completeness invariant (`direct_ready_spec`) said that the
type `P` a term is checked against is bounded above by the annotated type
`A` (`Raise P A`, or `P` is a sort), and that a rigid term's inferred type
is chained to `A`. Both are false under `type_UpA`: for a rigid `f : T`, the
term `tUpA T s' f` erases to `f`, its annotated type `arity_up T s'` is a
product at a higher sort, not chained to `T`, and the rigid comparison (by
conversion) rejects it. The syntactic raise used by the redex spine
interpolation (`SynRaise`) is not closed under arity lifts either. So the
`type_UpA` case of the completeness induction
(`direct_erasure_complete_env`) cannot be proved for the pushing check.

**Decision.**

1. `direct_check declarations universes Γ inferred A` runs the inference,
   then `template_backend_cumul` on the inferred and the expected type, and
   accepts exactly when a plan comes back. `direct_check_with` is that check
   on the inferred type of the term: no recursion on the term, no push.
2. Soundness (`direct_check_correct`, statement unchanged): `cumul_sound`
   gets a third conjunct, `∥ Raise Σ Γ B A ∥`, proved along the existing
   induction; the elaborated term is given by `PCUICRaiseLift.raise_lift`,
   which is the term itself or one lift node `up_at P b t` on it, and both
   erase to the raw term (`trans_up_at`).
3. Completeness: the invariant is the inferred type alone,
   `exists B sB, ∥ B : tSort sB × Raise Σ Γ B A ∥ /\ infer ↦ Some (trans B)`.
   A check is accepted from the raise by the contract field
   `direct_model_cumul_complete`. The cases: a lambda by `raise_prod`, a let
   and an application by `raise_substitution`, a sort lift by `raise_up`, an
   arity lift by `raise_arity_up` (new case), `type_Conv`, `type_Raise` and
   `type_Lower` by `raise_chain_right`. The interpolation machinery, the
   rigidity predicate and the zeta lemmas of
   `typing/TemplateDirectCheckCompleteness.v` are deleted (about 850 lines).
4. The declaration checker's eta elaboration (`template_cumul_elaborate`,
   `template_eta_expansion`, `direct_constant_eta_*`) is kept: the roots
   mention it, and removing it would change their statements. With the new
   check the fallback is taken only when the first check fails, on the same
   comparison; whether to retire it is left to the user. Ruled: retired
   after the port (its own final step, once the groups, the set model, the
   tests and the gate are green).
   Done in note 111.

**Consequences.** The checker accepts strictly more (every raise the Cumul
comparison accepts, at every position, including under a lambda whose
expected codomain is a wider arity) and the completeness theorems hold of
terms that use `tUpA`. No root statement changes. The checker side push
functions (`direct_check_lambda`, `direct_check_let`, `direct_interpolate`,
`direct_spine_interpolant`, `direct_check_spine`, `direct_redex_head`) and
their soundness lemmas are no longer called by the checker; they still
compile and can be deleted in a cleanup.

**Alternatives rejected.** Keeping the pushes and adding the Cumul comparison
at the rigid leaves only: completeness of the pushes needs the upper bound
that `type_UpA` breaks, so the invariant would have to be weakened to the one
above anyway, and then the pushes prove nothing more.

**State.** DONE in `typing/TemplateDirectCheck.v`,
`typing/TemplateDirectCheckEliminations.v`,
`typing/TemplateDirectCheckCompleteness.v`,
`template/TemplateConversionCumulSound.v`. Tests in
`typing/TemplateDirectDeclarationTests.v`:
`environment_accepts_top_level_arity_lift`,
`environment_accepts_inner_arity_lift` (`f (h 0)`),
`environment_accepts_dependent_arity_lift` (`Q (h 0) p`, the term of note
46), `environment_accepts_binary_arity_lift`,
`environment_accepts_inner_binary_arity_lift` (two binders),
`environment_rejects_inner_arity_lowering`; each accepted declaration is
returned unchanged.

---

## 106. The spec relations that read a term through root lifts read through arity lifts too (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 102 to 106 and retire the eta fallback after".

**Problem.** Three relations of `common/theories/EnvironmentTyping.v` read a
TERM through its root lifts, because the kernel has no lifts and reads the
erasure: `up_rel` (an index that is a variable, note 55), `up_of` (a uniform
argument that is its parameter, note 56) and `up_reduct` (reduction of a
uniform argument, note 58). All three read through `tUp` only. With the
arity lift this is no longer enough, on both sides.

- The elaboration produces such terms. In
  `Inductive I : (nat -> Type@{1}) -> SProp := c (x : nat -> Type@{0}) : I x`
  the index `x` is raised, so the elaborated index is
  `tUpA (nat -> Type@{0}) Type@{1} (tRel 0)`. The Template test of the
  singleton elimination sees `tRel 0`; the specification saw no variable.
  The lemma relating the two tests (`direct_rel_test_trans`,
  `safechecker/theories/typing/TemplateDirectInductive.v`) is false at
  that term.
- The proofs read arbitrary typed terms. `nested_skeleton_variable`
  (`safechecker/theories/nested/PCUICNestedPositivityTransport.v`) says that
  a term whose annotation skeleton is `tRel n` is `tRel n` under root lifts;
  the skeleton erases the arity lift since note 92 (b), so the statement is
  false for `up_of` as it was.

**Decision.**

1. `up_rel` gains `up_rel_upA T s' t : up_rel k t -> up_rel k (tUpA T s' t)`,
   `up_of` gains `up_of_upA T s' r : up_of p r -> up_of p (tUpA T s' r)`, and
   `up_reduct` gains
   `up_reduct_peelA T s' a b : up_reduct Σ Γ a b -> up_reduct Σ Γ (tUpA T s' a) b`.
2. `up_of_map` and `up_reduct_map` take a second hypothesis for the arity
   lift, next to the one for `tUp`.
3. In `pcuic/theories/PCUICIndexedSingleton.v`, `up_rel_index`,
   `up_rel_depth` and `peel_ups` gain the `tUpA` arm.

**Why it is harmless.**

- `up_rel` is used only by `constructor_indices_cover`, whose two consumers
  are the lemma "covered and no indices, hence all fields are proofs"
  (`PCUICIrrelevantFields.v`) and the Template test. No reduction rule reads
  the recovered argument (`recover_constructor_index_argument` has no user
  in a reduction proof).
- At a uniform position a typed arity lift is trivial: the argument and the
  parameter are typed at the parameter's type, so the lifted arity and the
  source arity are chained and their sorts agree. A trivial arity lift is
  convertible to its body in `cumulSpec0` (function eta `cumul_η_fun`, then
  `cumul_upA_beta`, by induction on the arity, ending with `cumul_up_refl`).
  So the typed consequences of `up_of` (`nested_up_of_squeeze` and the
  parameter walk of `PCUICNestedPositivityAbstraction.v`) keep their
  statements. No conversion rule is added.

**Consequences.** A declaration whose uniform argument or covered index sits
under an arity lift is now accepted by the specification, as its erasure is
by the kernel. On declarations without arity lifts nothing changes. The set
model's reading of `up_of` (`ModelNestedTypedReduction.v`) needs the
interpretation of an arity lift to be that of its body (plan step 4).

**Alternatives rejected.**

- Keep the relations and have the checker reject an index or a uniform
  argument under an arity lift: the Template checker cannot see lifts.
- Normalize the elaboration so that no arity lift sits at these positions:
  an index can need a genuine raise (the example above), so the lift cannot
  always be removed.

**State.** The three relations, the two map lemmas and
`PCUICIndexedSingleton.v` are edited, and the nested group of the
safechecker builds with them. `nested_up_of_squeeze` is proved by lift
coherence (`erasure_coherence`), so `Section Typed` and `Section Restoration`
of `nested/PCUICNestedPositivityAbstraction.v` take
`hComparison : DeclarativeComparisonInjectivity Σ`. Their users followed:
in `nested/TemplateNestedPositivityTermination.v`, `Section Opening` now
takes `source_comparison : DeclarativeComparisonInjectivity Σ` in place of
`neutral_heads : DeclarativeNeutralInjectivity Σ` (which it derives by
`comparison_neutral_injectivity`), so
`nested_opening_restored_representative_at`,
`nested_typed_opening_restored_representative_at` and
`nested_typed_open_restored_representative_at` take the comparison
hypothesis where they took the neutral one. Their three callers already
held the comparison hypothesis, and no root statement changed. The kernel
group and the set model follow as their groups are rebuilt.

---

## 107. The lambda test of a fixpoint body reads through root lifts (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 107 to 111"

**Problem.** `wf_fixpoint_gen` (`pcuic/theories/PCUICCumulativitySpec.v`)
required `isLambda` of every body, a test on the root constructor. Since
note 105 the check is inference followed by the Cumul comparison, and the
comparison raises a function at an arity by ONE arity lift at the root. So a
body checked against a type whose conclusion is a larger sort is elaborated
to an arity lift of a lambda. Example: in

    fix F (n : nat) : Type@{1} := nat

the body `fun n => nat` infers `nat -> Type@{0}` and is checked against
`nat -> Type@{1}`; the elaborated body is
`tUpA (nat -> Type@{0}) Type@{1} (fun n => nat)`. It is well typed, it erases
to a lambda, and `isLambda` is false on it. Hence:

- `direct_isLambda_typed : Σ ;;; Γ |- t : T -> Ast.isLambda (trans t) = isLambda t`
  (`safechecker/theories/typing/TemplateRecursiveWellformed.v`) is FALSE at
  that body;
- `direct_wf_fixpoint_sound`, and with it `template_guard_sound`, are false
  as stated: `direct_recursive_guard_spec` quantifies over every typed block
  whose erasure the Template guard accepts, and must conclude
  `wf_fixpoint`.

The kernel accepts the erased fixpoint, and a typed elaboration with a
lambda at the root exists (`fun n => tUp nat`), so the roots stay true; only
the certificate the checker builds was refused by the specification.

**Decision.** The lambda test of a recursive body reads through the lifts at
its root, like the other checks of a recursive definition already read a
type through lifts (`strip_up`, `decompose_prod_assum_up`, notes 37 and 57).

Old text:

    forallb (isLambda ∘ dbody) mfix && ...

New text:

    Fixpoint isLambda_up (t : term) : bool :=
      match t with
      | tLambda _ _ _ _ _ _ => true
      | tUp _ _ A => isLambda_up A
      | tUpA _ _ f => isLambda_up f
      | _ => false
      end.

    forallb (isLambda_up ∘ dbody) mfix && ...

Nothing else changes in `wf_fixpoint_gen`. `wf_cofixpoint_gen` has no lambda
test and is unchanged.

**Why it is harmless.**

- No proof of the development consumes the lambda shape of a fixpoint body:
  every user of the first conjunct either transports it (renaming,
  instantiation, universe instances, raised blocks, environment extension)
  or drops it. The reduction of a fixpoint (`unfold_fix`, `is_constructor`)
  does not look at the body, and an unfolded body under an arity lift is
  pushed by the arity lift rules that exist for every function.
- `tUp` is read through as well, so that the test equals the Template one
  on EVERY term: `direct_isLambda_up t : Ast.isLambda (trans t) = isLambda_up t`.
  No typed term has a `tUp` over a lambda (a sort lift is typed at a sort),
  so this adds no typed fixpoint.
- Soundness and completeness of the Template test are now the same untyped
  equation; `direct_isLambda_typed` and `direct_isLambda_complete` are
  removed.

**Consequences.** A fixpoint whose body is a lambda under arity lifts is well
formed, as its erasure is for the kernel. On blocks without a lift at the
root of a body nothing changes. The statements of the roots are unchanged.

**Alternatives rejected.**

- Keep `isLambda` and restrict `direct_recursive_guard_spec` to blocks whose
  bodies have no root arity lift, the checker replacing its certificate by
  the pushed one (`tUpA T s' (fun x => t)` becomes `fun x => up_at B s' t`).
  The replacement needs the chain between two products rebuilt from the
  chains of their parts, which the development has only under
  `DeclarativeComparisonInjectivity` (`product_chain_lifted`), an assumption
  the checker does not have.
- Have the check push into the lambda of a fixpoint body: this brings back
  the pushing check that note 105 retired, with its completeness proof.

**State.** `PCUICCumulativitySpec.v` and the four transport lemmas of pcuic
(`isLambda_up_subst_instance`, `isLambda_up_rename`, `isLambda_up_inst`,
`wf_fixpoint_raised`) are edited; `TemplateRecursiveWellformed.v` uses
`direct_isLambda_up`; pcuic and the safechecker build with it. The set
model's renaming lemma `wffix_rn` (`NestedInductiveRenamingTyping.v`) is
NOT DONE: the set model has no arity lift yet (plan step 4).

---

## 108. The abstraction and uniform-source relations follow an arity lift (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 107 to 111"

**Problem.** Notes 101 (A) and 106 gave the positivity relations
(`npa_upA`, `cpa_upA`) and the lift relations (`up_rel`, `up_of`,
`up_reduct`) a rule at an arity lift. Five relations of the nested and
uniform-parameter specification were left with a rule for the sort lift
`tUp` only:

- `abstract_nested_constructor` and `comparison_abstract_nested_constructor`
  (`common/theories/EnvironmentTyping.v`),
- `uniform_source` and `declaration_source`
  (`common/theories/NestedUniformParameters.v`),
- `typed_abstract_nested_constructor`
  (`safechecker/theories/nested/PCUICNestedPositivityAbstraction.v`).

Since note 105 the checker elaborates an argument checked against an arity
with a larger conclusion to one arity lift at the root. So a constructor
field such as

    c : D (fun n => C P)        with D : (nat -> Type@{1}) -> Type

is elaborated with the argument
`tUpA (nat -> Type@{0}) Type@{1} (fun n => C P)`, a typed non-proof term
that mentions the owner. The Template check erases the lift and abstracts
the lambda. On the annotated side no rule applied: the closed rule does not
(the owner occurs), no positivity step fires on an unapplied arity lift
whose body is a lambda (the only root step there, `pos_upA_up`, drops a sort
lift under it), and the relation had no rule for `tUpA`. Hence `nested_typed_peel_lifts` and
with it `nested_typed_raw_abstraction_reflect`
(`safechecker/theories/nested/TemplateNestedPositivitySoundness.v`) were
FALSE at that source, and the same for `declaration_peel_lifts` and
`declaration_uniform_reflect`
(`safechecker/theories/kernel/TemplateDeclarationUniformityKernel.v`).

**Decision.** Each of the five relations gains the arity-lift twin of its
`tUp` rule. The rule keeps the stored arity `T` and the target sort `s'`
unchanged and works on the body, as `tanc_lambda` keeps the stored codomain
annotation.

New rules (the `tUp` rules are unchanged):

    anc_upA parameters Γ T s' f f' :
      abstract_nested_constructor .. parameters Γ f f' ->
      abstract_nested_constructor .. parameters Γ (tUpA T s' f) (tUpA T s' f')

    canc_upA parameters Γ T s' f f' :
      nested_comparison_nonproof Σ Γ (tUpA T s' f) ->
      comparison_abstract_nested_constructor .. parameters Γ f f' ->
      comparison_abstract_nested_constructor .. parameters Γ (tUpA T s' f) (tUpA T s' f')

    us_upA parameters Γ T s' f :
      nonproof Γ (tUpA T s' f) ->
      uniform_source nrec parameters Γ f ->
      uniform_source nrec parameters Γ (tUpA T s' f)

    dus_upA parameters Γ T s' f :          (same shape, for declaration_source)

    tanc_upA parameters Γ T s' f f' :
      nested_typed_nonproof Σ Γ (tUpA T s' f) ->
      typed_abstract_nested_constructor .. parameters Γ f f' ->
      typed_abstract_nested_constructor .. parameters Γ (tUpA T s' f) (tUpA T s' f')

`uniform_render` renders `us_upA` as `tUpA T s' (render inner)`.

Together with this, `nested_restore_marker` at an arity lift restores the
body only:

    old:  | tUpA T s' f => tUpA (restore T) s' (restore f)
    new:  | tUpA T s' f => tUpA T s' (restore f)

The stored arity is an annotation: `no_ind_occ kn (tUpA _ _ f)` is
`no_ind_occ kn f` (as at `tApp`), so the marker never has to be restored in
it, and the old line contradicted `nested_restore_marker_absent`. The old
line was written with note 101 and had never been compiled.

**Consequences.**

- The reflection theorems above are true again with their statements
  unchanged; the peel lemmas get the `tUpA` case.
- The restoration theorems (`nested_abstraction_restoration`,
  `nested_typed_abstraction_restoration`) conclude at an arity lift by
  `cumul_UpA` with the stored arity compared by reflexivity.
- The annotation transports (`nested_constructor_abstraction_annotations`,
  the swap lemmas of `PCUICNestedPositivityTransport.v`) use `le_upA` with
  `arity_shape` reflexivity or `arity_shape_map_names`.
- The set model must interpret an arity lift in these relations as its body
  (plan step 4).
- No root statement changes. No new assumption.

**Alternatives rejected.**

- Reject, or normalize away, arity lifts under inductive arguments in the
  checker: the Template checker cannot see lifts, and a raise at an
  argument is genuine (the argument is typed at the smaller arity only).
- Restrict the reflection theorems to sources without arity lifts: a false
  fragment hypothesis, and it breaks the soundness root, whose certificate
  is the elaborated term.

**State.** The common rules and their transports are compiled with the
`common` package, and the nested group of the safechecker builds with them.
The kernel group sites follow, the set model sites with plan step 4.

Two proof-internal relations follow the same reading and are listed here
for review: `nested_type_descent` gains `ntd_upA` (child `f` of
`tUpA T s' f`, mapped to `nsd_upA`; refuted on a sorted term by
`upA_not_type`), and the step inversion at an arity lift,
`positivity_step_upA_inv`, has two cases, a step of the body or the drop of
a sort lift under the arity lift (`pos_upA_up`); the second case is closed
by the inversions `nested_abstraction_up_inv` and
`nested_positive_argument_up_inv`.

---

## 109. The nested rank ignores arity lifts too (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 107 to 111"

**Problem.** Note 70 made the rank of the nested positivity termination
arguments transparent to sort lifts: the descent edge `nsd_up` from
`tUp s s' A` to `A` keeps `nf_core_size`, and the accessibility proofs
(`nested_source_normal_accessible`, `nested_typed_source_normal_accessible`)
recurse on the number of root lifts at that edge. Note 101 (A) added the
edge `nsd_upA` from `tUpA T s' f` to `f`. An arity lift is a weak head value
whose normal form is the eta expansion of its pushes, so no existing lemma
bounded the rank of `f` by the rank of `tUpA T s' f`: `Chain T (arity_up T s')`
is false in general, and `nested_chain_core_size` does not apply.

**Decision.** The rank is transparent to arity lifts as well, and this is
proved, not assumed.

- `nested_upA_child` (`nested/PCUICNestedPositivityNormalization.v`): a
  certificate of `tUpA T s' f` and a certificate of `f` have the same
  `nf_core_size`. The proof is by induction on the product depth of `T`. Both
  certificates are opened at their product types
  (`nested_function_core_parts`); the domains agree by `deep_type_unique`; the
  codomains `B` and `arity_up B s'` have equal core sizes
  (`nested_arity_up_type_core`, since an arity differs from its raise only at
  the final sort); the bodies are the applications to the fresh variable, and
  the application of the lift converts to the pushed term by the typed push
  rule (`upA_beta_step_comparison_sound`), so the comparison theorem
  (`joint_comparison_induction`, through `nested_normal_core_conv`) gives equal
  core sizes; the pushed term is a sort lift (note 70, `nested_up_child`) or a
  smaller arity lift (induction).
- `nested_root_lifts` counts `tUpA` as well as `tUp`.
- The third alternative of `nested_source_descent_rank` and of
  `nested_source_exact_context_rank` was
  `(Δ = Γ) * (∑ s s', t = tUp s s' child) * ∑ m U nU su, cert * (nf_core_size m = nf_core_size n)`
  and is now
  `(Δ = Γ) * (source_surface_core child = source_surface_core t) * (nested_root_lifts child < nested_root_lifts t) * ∑ m U nU su, cert * (nf_core_size m = nf_core_size n)`.
- A positivity step of a term under root arity lifts is either a step of its
  surface core or the drop of a sort lift under an arity lift, which keeps
  the surface core and removes a root lift (`nested_step_core_cases`); the
  accessibility proofs use the head induction in the first case and the lift
  induction in the second.

The statements of the accessibility theorems are unchanged.

**Also in this step.**

- `nested_trans_let_inv` (`nested/TemplateNestedPositivitySoundness.v`)
  excludes a root `tUpA` as well as a root `tUp` in its hypothesis; its
  callers pass `source_surface_core_not_lift` and are unchanged.
- `direct_positivity_reduct_real_ind` (`typing/TemplateDirectPositivity.v`)
  is stated in `Section Reflection`, over a `template_positivity_view`, which
  is what its callers hold; the statement is otherwise unchanged.
- The native typing tests list the quoted constructors of `typing` and of
  the conversion relation, so they gained the cases of the new rules:
  `typing_type_UpA_positive`, `native_cumul_UpA_constructor_positive`,
  `native_cumul_upA_beta_constructor_positive`, and the round trip examples
  `actual_type_UpA_preserved`, `quoted_type_UpA_preserved`.

**Alternative rejected.** Wrapping the head induction so that the head
relation reads a term under any stack of lifts would avoid the size lemma,
but the edge `nsd_upA` itself still needs a rank for the body, so the size
equality cannot be avoided.

**State.** DONE; the nested group builds.

---

## 110. The untyped checker's head obligations exclude a root sort lift only (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 107 to 111"

**Problem.** The completeness proof of the untyped checker
(`untyped/UntypedCompletenessSteps.v`, `values_complete`) splits on the roots
of the two weak head normal forms with
`PCUICErasureNormalDeterminism.not_up`. Since note 89 that predicate excludes
both `tUp` and `tUpA`. The branch for a root that is not `not_up` argues that
"a lifted head is a type", which holds for a sort lift and is false for an
arity lift: `tUpA T s' f` is a function, a weak head value at a product type.
Two helper lemmas of that branch were therefore false at an arity lift:
`lift_core_whnf` (the core of a `tUpA` root is the term itself, which is not
`not_up`) and `up_sorted` (a `tUpA` root has no sort as type). These files
had not been compiled since `tUpA` exists.

Peeling the arity lifts of both operands before the head step is not an
option either: `tUpA (A -> Type0) 2 (fun x => Nat)` and
`tUpA (A -> Type1) 2 (fun x => up 0 1 Nat)` are convertible at `A -> Type2`,
while their bodies have no common type, so the head obligation would be
called outside the typed relation.

**Decision.** An arity lift is treated as what it is, a value at a product
type, and is compared through its erasure by the type directed head step
(eta at a product), exactly as an opaque function.

- New predicate `unlifted t := match t with tUp _ _ _ => False | _ => True end`
  (`UntypedCompletenessSteps.v`), with `not_up_unlifted` and
  `lift_core_unlifted`.
- `values_complete` splits on `unlifted`. The lifted branch is unchanged in
  content: a root sort lift is a type.
- The field `obligation_head` of `untyped_head_obligations` took
  `not_up t -> not_up u` and now takes `unlifted t -> unlifted u`; the fields
  `hi_nu`, `hi_nu'` of `head_input` (`UntypedHeadCompleteness.v`) change in
  the same way. The obligation is stronger (it covers arity lift roots) and
  it is still discharged by `head_step_complete`.
- `lift_core_whnf` gains the hypothesis that the root is no arity lift
  (callers prove it from `sorted_not_upA`: a term typed at a sort is no arity
  lift); `up_sorted` takes `~ unlifted t`.
- The shape lemmas of the head step are stated for typed unlifted terms
  (`typed_trans_shape`, `typed_is_prod_trans`, `typed_shape_not_up`): the
  erasure of an arity lift is the erasure of a function, which is neither a
  sort nor a product (`function_trans_shape`).
- In the neutral case the type head is not a product, so neither operand is
  an arity lift (`nonproduct_not_upA`); `product_shape_opaque` and
  `eta_descent` take that root fact as a hypothesis, since an applied arity
  lift is not opaque (it steps by the push).
- The readers that need a plain spine (note 99) get it from
  `whnf_spine_plain`, after the root lifts of the right operand are peeled by
  `whnf_lift_cases` (`ind_complete`, `prim_complete`, the fixpoint, cofixpoint
  and case shape lemmas). `whnf_upA_core` peels the arity lifts of a weak
  head normal form whose root is `unlifted`.
- `neutral_answer_sound` takes `unlifted` and `plain` for both operands,
  because the soundness graph induction of note 99 reads plain spines.
- `inversion_tSort` moved from `UntypedNeutralCompleteness.v` to
  `UntypedHeadCompleteness.v` and is closed with `Proof using Type`, so it
  no longer captures the section; as a consequence `eta_descent` takes the
  section arguments `wfΣ hInj hNorm hComparison` only.

**Alternatives.** (B) Keep `not_up` in the obligations and add a third
branch to `values_complete` for arity lift roots, duplicating the eta step
of the head lemma there. Rejected: the head step already handles every value
at a product through its erasure.

**State.** DONE; the untyped group builds. `untyped_complete`,
`untyped_complete_from_tops` and `untyped_complete_from_obligations` keep
their statements.

## 111. The eta fallback of the declaration checker is retired; the checked constant is read back unchanged (RULED 2026-11-10)

Ruling (user, 2026-11-10): "go with 107 to 111"

Final step of the ruling "go with 102 to 106 and retire the eta fallback
after". It supersedes notes 63 (the elaboration at declaration checks),
69, 74 and 76, and item 4 of note 105.

**Why it is safe.** Since note 105 the term directed check of a constant is
inference followed by the Cumul comparison (`template_backend_cumul`) of the
inferred type with the declared one. The fallback of note 69
(`direct_constant_eta`) ran the same sort check, the same relevance test,
the same inference and the same comparison, and then elaborated the body by
the plan. So it could only be reached when it was going to fail. This was
proved against the tree before the removal (scratch lemma, not kept in the
tree):

```
Lemma direct_constant_eta_dead decls universes
    `{backend : template_split_backend decls universes}
    valid_sort valid_instance guard retro kn raw b' :
  direct_constant_declaration decls universes valid_sort valid_instance
    guard retro kn raw ↦ None ->
  direct_constant_eta decls universes valid_sort valid_instance guard raw
    ↦ Some b' -> False.
```

Its `Print Assumptions` shows the primitive integer, float and string
axioms only.

**Removed.**
- `typing/TemplateDirectDeclarationCheck.v`: `direct_constant_eta`,
  `direct_constant_eta_view`, `direct_constant_check` and their soundness
  lemmas `direct_constant_eta_correct`, `direct_constant_check_correct`;
  `typing/TemplateDirectDeclarationCheckCompleteness.v`:
  `direct_constant_check_complete`. The callers use
  `direct_constant_declaration_correct` and
  `direct_constant_declaration_complete`, which are unchanged.
  `typing/TemplateDirectEnvCheck.v` calls
  `direct_constant_declaration` again and returns
  `ConstantDecl (direct_constant_view decls valid_instance c)`.
- `template/TemplateConversionCumul.v`: `template_cumul_elaborate`,
  `template_eta_expansion`, `template_cumul_elaborate_expansion`. The plan of
  `template_backend_cumul` is kept; only whether there is one is read.
- `typing/TemplateDirectEnvCheck.v`: `template_eta_adaptation`,
  `direct_decl_adaptation`, `constant_adaptation_eta`,
  `direct_constant_check_adaptation`.
- `kernel/TemplateKernelView.v`: `kernel_constant_eta`, `kernel_universes`
  (used by it only), `kernel_decl_rel`, `kernel_decls_rel`, `kernel_env_rel`,
  `kernel_decls_view_rel`, `kernel_env_view_rel`,
  `kernel_constant_check_inv`.
- The files `pipeline/TemplateKernelEtaView.v` and
  `pipeline/TemplateKernelEtaExport.v` whole (`eta_rel`, `norm_rel`,
  `decl_body_rel`, `env_body_rel`, `kernel_env_rel_view`,
  `kernel_env_rel_exportable`, `exportable_cumul_elaborate` and the helper
  lemmas that served them only), and their two lines of
  `safechecker/_RocqProject.in`.
- `pipeline/TemplateRocqRoundtrip.v`: `rocq_decl_in_eta`,
  `kernel_same_types_body`, `kernel_decls_rel_names` (replaced by
  `kernel_decls_view_names`), and the view only forms `rocq_roundtrip_view`,
  `rocq_decls_in_view`, `rocq_decls_cover_view`, which the `_of_view`
  theorems below now subsume.
- `pipeline/TemplateLeanRoundtrip.v`: `lean_roundtrip_of_rel`.

**Statements, old and new.** Every change replaces a statement up to eta by
the same statement with equality; none is weaker.

1. `check_template_kernel_environment_view` and
   `run_template_nested_kernel_environment_view`
   (`kernel/TemplateKernelView.v`, `kernel/TemplateNestedKernel.v`).
   Old conclusion: `kernel_env_rel raw Σt /\ kernel_env_ok raw`.
   New conclusion: `Σt = kernel_env_view raw /\ kernel_env_ok raw`.
2. `direct_declarations_adaptation` and `direct_global_declaration_correct`
   (`typing/TemplateDirectEnvCheck.v`).
   Old: `direct_decl_adaptation raw checked`.
   New: `global_decl_adaptation template_adaptation raw checked`.
3. `Driver.streamed_roundtrip` and
   `TemplateNestedExportPipeline.run_unified_roundtrip`.
   Old: `kernel_env_rel raw Σt /\
   env_body_rel eta_rel (kernel_env_view raw) Σt /\ ...`, the round trip
   conjuncts being stated about `kernel_env_view raw`.
   New: `Σt = kernel_env_view raw /\ ...`, the round trip conjuncts being
   stated about `Σt`: `back_d (spec_of d) f Σt = Some (norm_d (spec_of d) f)`,
   `forall Σ', back_d (spec_of d) f Σ' = Some (norm_d (spec_of d) f) ->
   back_equiv_d (spec_of d) Σt Σ'`, `decls_in_d d f Σt` and
   `decls_cover_d d f Σt`.
4. `TemplateNestedExportPipeline.run_unified_roundtrip_rocq`.
   Old: `kernel_env_rel f Σt /\ env_body_rel eta_rel (kernel_env_view f) Σt`
   followed by conjuncts about `kernel_env_view f`.
   New: `Σt = kernel_env_view f` followed by `back_rocq f Σt = Some
   (norm_template f)`, `env_erased f Σt` and the declaration conjuncts about
   `Σt`.
5. `pipeline/TemplateLeanRoundtrip.v`. The hypothesis
   `kernel_env_rel raw Σt /\ kernel_env_ok raw` becomes
   `Σt = kernel_env_view raw /\ kernel_env_ok raw`. The root
   `lean_roundtrip_proved` (hypotheses unchanged: `lean_admissible f = true`,
   `import_lean f ↦ ImportOk raw`,
   `run_template_nested_kernel_environment sprop raw ↦ Some Σt`) concluded
   `exists Σv, env_body_rel eta_rel Σv Σt /\ back_lean f Σv = Some (norm_lean
   f)`; it concludes `back_lean f Σt = Some (norm_lean f)`.
   `lean_roundtrip_of_rel`, which had the old conclusion from the relation,
   is removed; `lean_roundtrip_of_view` (a `Lemma` before) is the `Theorem`
   the root is proved from.
6. `pipeline/TemplateRocqRoundtrip.v`. The `rocq_*_of_rel` theorems are
   named `rocq_*_of_view` again, with hypothesis
   `Σt = kernel_env_view f /\ kernel_env_ok f`
   (`rocq_checked_exportable_of_view`, `rocq_view_norm_of_view`,
   `rocq_roundtrip_proved_of_view`, `rocq_erased_of_view`,
   `rocq_decls_in_of_view`, `rocq_decls_cover_of_view`,
   `rocq_decls_verbatim_of_view`, `rocq_named_erased_of_view`).
   The root `rocq_roundtrip_proved` (hypotheses unchanged) and
   `rocq_roundtrip_proved_of_rel` concluded `exists g, back_rocq f Σt = Some g
   /\ env_body_rel (norm_rel eta_rel) (norm_template f) g`;
   `rocq_roundtrip_proved` and `rocq_roundtrip_proved_of_view` conclude
   `back_rocq f Σt = Some (norm_template f)`. `rocq_erased_of_rel` concluded
   `env_erased f (kernel_env_view f) /\
   env_body_rel eta_rel (kernel_env_view f) Σt`; `rocq_erased_of_view`
   concludes `env_erased f Σt`.
7. `cumul_sound` (`template/TemplateConversionCumulSound.v`), the soundness
   invariant of `template_backend_cumul`.
   Old: `(plan = cumul_conv -> ∥ Chain Σ Γ B A ∥) /\
   (forall t0, typing Σ Γ t0 B -> ∥ ∑ t', typing Σ Γ t' A ×
   (trans t' = template_cumul_elaborate plan (trans t0)) ∥) /\
   ∥ PCUICArityRaise.Raise Σ Γ B A ∥`.
   New: `(plan = cumul_conv -> ∥ Chain Σ Γ B A ∥) /\
   ∥ PCUICArityRaise.Raise Σ Γ B A ∥`.
   The middle conjunct had no user once the fallback was gone: the check
   reads the raise only (`typing/TemplateDirectCheck.v`,
   `direct_check_sound`). This is the one place where a conjunct is dropped
   and not strengthened; it is an internal invariant, not a root.

**Roots.** `check_template_kernel_environment_sound`,
`check_template_kernel_environment_complete`, `isconv_template_split_total`,
`isconv_template_iff`, and the nested and untyped soundness and completeness
roots keep their statements. The round trip roots change as in 3 to 6 above
and only by becoming equalities.

**Tests.** No test statement and no expected answer changes. In
`typing/TemplateDirectDeclarationTests.v` only the unfolding list of
`environment_test_exec` loses the removed names.

**State.** DONE.

## 112. The set model cannot interpret `type_UpA`: nothing fixes the stored codomain sorts of the arity (RULED 2026-11-11: option A)

Ruling (user, 2026-11-11): "accept 112 to 114 and push"

Decision (coordinator, 2026-11-10): option A.

Found while porting `setmodel` to the arity lift (the port is the semantic
check of the lift rules). It was first written as a stop: the port of
`ModelSound.v` could not go on, and every file after it depends on it. The
coordinator then decided option A so that the port could resume; what was
changed for it is in "What was changed" at the end of this note, and the
text in between is the finding as it was written before the decision.

**The statement that fails.** The model reads a lift as its body
(`interp g v γ (tUpA T s' f) = interp g v γ f`, as for `tUp`). The case of
`type_UpA` in `model_sound` (`setmodel/theories/ModelSound.v`, between
`type_Lower` and `cumul_Trans`) then has to prove, for every valuation `v`
and environment `γ` satisfying `Γ`,

    interp g v γ f ∈ interp g v γ (tProd na sA sB A B)
    -> interp g v γ f ∈ interp g v γ (arity_up (tProd na sA sB A B) s')

from the induction hypotheses of the three typing premises of the rule
(`f : T`, `T : tSort sT`, `arity_up T s' : tSort sU`). The interpretation of
a product depends on its stored codomain sort:

    interp (tProd _ s1 s2 A B) =
      if Sort.is_propositional s2 then propPi (interp A) (interp B)
      else setPi (lvl v (sort_of_product s1 s2)) (interp A) (interp B)

and `arity_up` recomputes that sort instead of reading it:

    arity_up (tProd na sA _ A B) s' = tProd na sA (arity_up_sort B s') A (arity_up B s')

where `arity_up_sort B s'` is a chain of `sort_of_product` ending in
`Sort.super s'`, which is never propositional. So the raised arity is always
read as a set of functions, while the stored arity `T` is read as a
proposition as soon as one stored codomain sort `sB` is propositional. The
inclusion holds when every stored codomain sort of `T` is not propositional
(by induction on `B`, with the bound on the raised codomain taken from
`headok` of `arity_up T s'`, which is already hereditary at products). It is
false otherwise.

**Counterexample (semantic).** Take `A` with a nonempty interpretation, `E`
with an empty one, and

    T  = tProd a sA sProp A (tProd x sE sProp E (tSort Type@{0}))
    f  = a variable of type T

Then `interp T = propPi A (fun _ => propPi ∅ _) = {∅}`, so `interp f = ∅`,
while `interp (arity_up T s') = setPi _ A (fun _ => setPi _ ∅ _)` is the
singleton of the constant function `A × {∅}`, which is not `∅`. Every
invariant the model carries (`Pty` with `wfm` and `headok`, `PabsT`,
`PArgs`, `PHd`) holds in this configuration: they are statements about the
environments that satisfy the context, and under the binder `x : E` there
is none. The configuration needs the judgement

    Γ ,, a : A ,, x : E |- tSort Type@{0} : tSort sProp

(through `type_Conv`), which is of course not derivable, but which the
model cannot refute: a conversion between two sorts in a context that no
environment satisfies is semantically vacuous. The development refutes it
only through `arity_sorted_nonproof`
(`safechecker/theories/nested/TemplateNestedPositivityReflection.v`),
`staged_arity_nonproof` (`typing/TemplateStaged.v`) and
`arity_sort_relevant` (`untyped/UntypedRelevance.v`), all three by
`sort_is_prop_unique wfΣ hNorm hInj`, that is under normalization and
injectivity. The set model has neither, and must not.

So this is not an unsoundness of the rule on real derivations. It is a rule
the model cannot check, because its soundness rests on a syntactic fact
(a sorted arity never has a propositional sort) that is proved only under
the two assumptions the model exists to do without.

**Why the older lift rules do not have the problem.** `type_Up` moves a code
between two sorts, with no product. `cumul_up_Prod` and `cumul_up_dom` carry
the typing of the codomain at its stored sort as a premise and compute the
new annotation from the stored one (`sort_of_product_up`,
`leq_sort_propositional`), so the two sides agree on propositionality by
syntax. `cumul_beta` with two different annotations is closed by proof
irrelevance in the model (`close_prop`). `type_UpA` is the first rule whose
conclusion carries annotations (those of `arity_up T s'`) that are not
compared with the stored ones.

**The conversion rules.** `cumul_UpA` is sound in the model without more
(both sides are in the raised arity by the two typing premises, and equal by
the hypothesis on `f`). `cumul_upA_beta` compares
`if propositional sB then ∅ else app f a` with
`if propositional sB' then ∅ else app f a` (`sB` on the outer application,
`sB'` stored in the arity): fine when `sB` is propositional (proof
irrelevance), fine when both are not, and stuck in the same way when only
the stored `sB'` is.

**What was tried on the model side.** (1) Deriving the fact semantically
from `headok`: fails exactly under an empty domain, as above. (2) Reading
the lift in a way that survives a bad annotation, by eta expansion along
the stored arity (`coe T x`: at a product with a propositional stored sort
the function `a ↦ coe B ∅`, otherwise `a ↦ coe B (x a)`, and `x` at the
core). `type_UpA` becomes provable by induction on `B`, and `cumul_UpA`
can probably be closed with its second typing premise (under a
propositional stored sort the raised arity is a singleton), although the
model only has the semantic equality of `T` and `T'`. It is rejected for
another reason: the stored arity stops being an annotation. The
interpretation of `tUpA T s' f` would depend on the domains stored in `T`,
while `no_ind_occ`, `all_ind_occ` and `noccur_plain` skip `T` at `tUpA`
(PCUICAst.v, "the arity is an annotation, as at `tApp`"), so
`interp_genv_noocc_box` (ModelInterp.v, stated on raw terms under
`no_ind_occ kn t`) becomes false, and with it every reading of the lift
through its body in the nested part (notes 98, 101 A, 102, 106, 108).
Repairing that means changing the occurrence checks in pcuic, a larger
spec change than option A. (3) Reading a product into an arity as a set of
functions whatever its annotation: breaks `type_Prod` (`product_sorted`)
in the same configuration.

**Options.**

A. (recommended) `type_UpA` gains a decidable side premise on the stored
   arity: every stored codomain sort is not propositional.

       Fixpoint arity_relevant (T : term) : bool :=
         match T with
         | tProd _ _ sB _ B => negb (Sort.is_propositional sB) && arity_relevant B
         | _ => true
         end.

       | type_UpA : forall Σ Γ na sA sB A B s s' sT sU f,
           Σ ;;; Γ |- f : tProd na sA sB A B ->
           Σ ;;; Γ |- tProd na sA sB A B : tSort sT ->
           arity_concl B = Some s ->
           arity_relevant (tProd na sA sB A B) ->
           wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
           Σ ;;; Γ |- arity_up (tProd na sA sB A B) s' : tSort sU ->
           Σ ;;; Γ |- tUpA (tProd na sA sB A B) s' f : arity_up (tProd na sA sB A B) s'

   The premise compares a stored annotation, it forces nothing. It is
   stable under renaming, substitution and universe instantiation by
   computation (a sort keeps its propositionality), so the pcuic
   transports cost one line each. The checker does not need to test it:
   where a `type_UpA` is built from a typed arity, the premise follows from
   `arity_sorted_nonproof`, under the hypotheses those proofs already
   have. With it the model proves the case by induction on `B`, and gets
   the stored `sB'` of `cumul_upA_beta` by recording `arity_relevant T` in
   its syntactic invariant `wfm`. Cost: one edit of `PCUICTyping.v`, hence
   a full rebuild, and every site that builds `type_UpA`.

B. Compare each stored codomain sort with the recomputed one
   (`eq_sort φ sB (arity_up_sort B s)` at every level). Stronger than A and
   closer to what typing proves, but the premise mentions the constraints,
   so every transport needs a constraint lemma. More work for the same
   semantic effect.

C. Leave the rule and make `arity_up` keep a propositional stored sort
   (`if is_propositional sB then sB else arity_up_sort B s'`). The model
   then reads both arities the same way whatever the annotation. Rejected
   as a recommendation: the new branch is dead on every typed arity, which
   is the kind of dead spec the project removes, and every lemma on
   `arity_up` changes.

D. Give the model the fact as a hypothesis (`arity_sorted_nonproof` as a
   section variable of `ModelSound`). Forbidden: it is a new hypothesis on
   the roots, and it is one that the roots are meant to stand without.

**What was changed (option A, 2026-11-10).**

The test, in `pcuic/theories/PCUICAst.v`. It differs from the text of
option A above in one place: the default arm is `false`, not `true`, so
that the test implies that the term is a syntactic arity.

    Fixpoint arity_relevant (T : term) : bool :=
      match T with
      | tSort _ => true
      | tProd _ _ sB _ B => negb (Sort.is_propositional sB) && arity_relevant B
      | _ => false
      end.

Why `false`: with `| _ => true` the test is not stable under substitution
(a variable at the end of the telescope is relevant, the product it is
replaced by need not be), so every transport would need the side fact
`arity_concl T = Some s`. With `false` the transports are unconditional:
`rename_arity_relevant` and `lift_arity_relevant` (equalities),
`inst_arity_relevant` and `subst_arity_relevant` (implications) in
`PCUICSigmaCalculus.v`, `subst_instance_arity_relevant` (equality) in
`PCUICUnivSubstitutionConv.v`, `rn_arity_relevant` in
`setmodel/theories/NestedInductiveRenamingTyping.v`. On `type_UpA` the two
variants say the same thing, because the rule already has
`arity_concl B = Some s`.

The typing rule, `pcuic/theories/PCUICTyping.v`. Old:

    | type_UpA : forall na sA sB A B s s' sT sU f,
        Σ ;;; Γ |- f : tProd na sA sB A B ->
        Σ ;;; Γ |- tProd na sA sB A B : tSort sT ->
        arity_concl B = Some s ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        Σ ;;; Γ |- arity_up (tProd na sA sB A B) s' : tSort sU ->
        Σ ;;; Γ |- tUpA (tProd na sA sB A B) s' f : arity_up (tProd na sA sB A B) s'

New (one premise more, after `arity_concl`):

    | type_UpA : forall na sA sB A B s s' sT sU f,
        Σ ;;; Γ |- f : tProd na sA sB A B ->
        Σ ;;; Γ |- tProd na sA sB A B : tSort sT ->
        arity_concl B = Some s ->
        arity_relevant (tProd na sA sB A B) ->
        wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
        Σ ;;; Γ |- arity_up (tProd na sA sB A B) s' : tSort sU ->
        Σ ;;; Γ |- tUpA (tProd na sA sB A B) s' f : arity_up (tProd na sA sB A B) s'

The same premise is in the `type_UpA` case of the induction principles
(`typing_ind_env` and its companion in `PCUICTyping.v`, case T18 of
`typing_cumulSpec0_ind` in `PCUICCumulSize.v`).

The conversion rules are NOT changed. `cumul_UpA` and `cumul_upA_beta`
both carry the typing of their lift nodes, and the premise is read from it
by a new inversion lemma, which needs nothing but the derivation:

    Lemma typing_tUpA_relevant {Σ Γ T s' f X} :
      Σ ;;; Γ |- tUpA T s' f : X -> arity_relevant T.

For `cumul_upA_beta` the right endpoint is a lift at `B' {0 := a}`: its
relevance is `subst_arity_relevant [a] 0 B'` applied to the second half of
the relevance of the stored arity `tProd na' sA' sB' A' B'`, itself
`typing_tUpA_relevant` of the fifth premise.

One derived lemma changed with the rule,
`ComputationalSoundness.type_up_at`
(`pcuic/theories/Conversion/PCUICComputationalNormalSound.v`). Old:

    Lemma type_up_at {Γ X sX s s' sU g} :
      typing Σ Γ g X -> typing Σ Γ X (tSort sX) -> PCUICAst.arity_concl X = Some s ->
      wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
      typing Σ Γ (PCUICAst.arity_up X s') (tSort sU) ->
      typing Σ Γ (PCUICAst.up_at X s' g) (PCUICAst.arity_up X s').

New: the premise `PCUICAst.arity_relevant X ->` after the `arity_concl`
one. The inversion lemmas `inversion_tUpA` and `inversion_tUpA_parts` keep
their statements (about a hundred sites destruct them);
`typing_tUpA_relevant` supplies the new fact next to them.

Builder sites, and how each discharges the premise.

- By `typing_tUpA_relevant` of a lift typing that the proof already has
  (rebuilding a lift at the same stored arity): `PCUICAlphaAdmissible.v`
  (two), `PCUICComputationalNormalSound.v` (three, and the caller of
  `type_up_at` in `upA_beta_step_comparison_sound`),
  `PCUICFixArgumentRelevance.v`, `PCUICErasureNormalDeterminism.v`,
  `UntypedConversionStepSoundness.v`, `UntypedNeutralCompleteness.v`,
  `PCUICSafeConversionView.v`, `TemplateDirectDeclarationCheck.v`,
  `TemplateConversionSplitTotality.v`, `TemplateConversionSplitNeutrals.v`
  (two), `TemplateConversionSimulations.v` (two),
  `PCUICNestedPositivityNormalization.v`,
  `PCUICNestedPositivityAbstraction.v` (six),
  `setmodel/theories/ModelNestedExpandedSource.v` (two).
- By the premise of the case, in a proof by induction on typing:
  `PCUICContextConversionTyp.v`, `PCUICUnivInstanceCongr.v`,
  `PCUICSubstCongr.v`, `TemplateDirectCheckCompleteness.v`, and, through a
  transport lemma, `PCUICRenameTyp.v`, `PCUICInstTyp.v`,
  `PCUICUnivSubstitutionTyp.v`,
  `setmodel/theories/NestedInductiveRenamingTyping.v`; by `eassumption` in
  `PCUICWeakeningEnvTyp.v`, `PCUICCompletion.v` and
  `TemplateAnnotationSearch.v`. `setmodel/theories/FreshNameInvariance.v`
  has an induction case that ignores the premise (one more `_`).
- The one site that builds a lift at an arity that was not under a lift
  before is `raise_lift` in `safechecker/theories/typed/PCUICRaiseLift.v`
  (Section `RaiseLift`, which has `wfΣ`, `hNorm`, `hInj`). Two new lemmas
  there, proved from `sort_of_type_compare wfΣ hNorm hInj`:

      Lemma arity_sort_nonpropositional P : forall Γ a sP,
        arity_concl P = Some a -> typing Σ Γ P (tSort sP) ->
        Sort.is_propositional sP = false.
      Lemma typed_arity_relevant P : forall Γ a sP,
        arity_concl P = Some a -> typing Σ Γ P (tSort sP) -> arity_relevant P.

  The three older lemmas (`arity_sorted_nonproof`, `staged_arity_nonproof`,
  `arity_sort_relevant`) could not be reused as they are: they conclude
  `Sort.is_sprop sT = false` or `relevance_of_sort sT = Relevant`, which
  leaves `Prop` possible, while the model branches on
  `Sort.is_propositional`. No root gains a hypothesis: `raise_lift` already
  had `hNorm` and `hInj`.

The model. `interp`, `headok` and `wfm` are as in the port (the lift is its
body; `wfm` was NOT extended with `arity_relevant T`, because the two cases
that need the fact have the typing derivation of the lift node at hand and
read it by `typing_tUpA_relevant`). New in `setmodel/theories`:

    Lemma setPi_incl n m A B B' :                              (* ModelSets.v *)
      (∀ a ∈ A, B a ⊂ B' a) -> (∀ a ∈ A, B a ⊂ 𝕍 n) -> (∀ a ∈ A, B' a ⊂ 𝕍 m) ->
      setPi n A B ⊂ setPi m A B'.
    Lemma arity_up_incl v s s' :                               (* ModelSound.v *)
      satisfies v (global_ext_constraints Σ) ->
      leq_sort (global_ext_constraints Σ) s s' ->
      forall B γ, arity_relevant B -> arity_concl B = Some s ->
        headok g v γ B -> headok g v γ (arity_up B s') ->
        interp g v γ B ⊂ interp g v γ (arity_up B s').

`setPi_incl` needs no order between the two levels (both products are
compared at the maximum), so the level bound asked about in the decision
comes from `headok` of the arity and of the raised arity alone, through
`product_cod_incl`. `type_UpA` is `arity_up_incl` at the stored arity,
with `headok` from the inductive hypotheses of the second and last
premises. `cumul_UpA` is the equation of the bodies. `cumul_upA_beta`: the
right endpoint denotes `app ⟦f⟧ ⟦a⟧` because the stored `sB'` is not
propositional; if the sort `sB` of the left node is propositional, the
type `B {0 := a}` denotes a subset of the one point set and both endpoints
are its point.

**State.** With this change `utils`, `common`, `pcuic`, `template-rocq`,
`template-pcuic` and `safechecker` build, and so does
`setmodel/theories/ModelSound.v` with its three new cases. The files that
depend on `ModelSound.v` are ported in the commits that follow this one.

## 113. The set model's guard lemmas follow the checker through arity lifts; the two decompositions agree on spines with no arity lift (RULED 2026-11-11)

Ruling (user, 2026-11-11): "accept 112 to 114 and push"

**Problem.** The guard checker reads a constructor argument type in two
ways. `FixShape.decompose_prods` (pcuic `PCUICInductiveRenaming.v`) reads
through both lifts, a sort lift `tUp` and an arity lift `tUpA` (note 92).
`FixShape.strip_prods` and `FixShape.strip_prods_s` strip sort lifts only
(through `strip_up`). The index and parameter comparisons of the guard strip
both lifts (`strip_lifts`, note 92). The set model's fixpoint files
(`ModelFix.v`, `ModelFixOk.v`, `ModelFixSol.v`, `ModelFixType.v`) were
written when the only lift was `tUp`, so several of their internal statements
were stated with `strip_up` and two of them are false at an arity lift:

    Lemma decompose_prods_strip t s Δ T s' :
      FixShape.decompose_prods t s = (Δ, T, s') ->
      ∑ T', (FixShape.strip_prods #|Δ| t = Some (Δ, T')) × (strip_up T' = T).

    Lemma decompose_prods_strip_s t s Δ T s' :
      FixShape.decompose_prods t s = (Δ, T, s') ->
      ∑ T'' s'', (FixShape.strip_prods_s #|Δ| t s = Some (Δ, T'', s'')) ×
        (FixShape.strip_up_s T'' s'' = (T, s')).

Counterexample: `t = tUpA X s1 (tProd na sA sB A B)`. `decompose_prods`
returns one product and the conclusion of `B`; `strip_prods 1 t` is `None`,
because `strip_up t = t` is not a product.

A typed type is never an arity lift, and the checker says so
(`decompose_prods_not_upA`, `typed_arity_lift_spine_not_inductive`), but
through `hInj` and `hNorm`. The model has neither, and no semantic argument
can replace them: under a context no environment satisfies, every model
invariant holds of any term.

**Decision.** No injectivity, no new hypothesis on a root. The two lemmas
gain the syntactic side condition that makes them true, and their three
callers discharge it from a fact they already hold: the guard's own
`strip_prods_s` succeeded on the branch context's instance of the same type
and reached an inductive type, and `strip_prods_s` cannot cross an arity
lift.

New definition and lemmas (`ModelFixOk.v`):

    Fixpoint type_spine (t : term) : bool :=
      match t with
      | tProd _ _ _ _ B => type_spine B
      | tUp _ _ A => type_spine A
      | tUpA _ _ _ => false
      | _ => true
      end.

    Lemma type_spine_lift n k t : type_spine (lift n k t) = type_spine t.
    Lemma type_spine_subst_instance u t : type_spine (subst_instance u t) = type_spine t.
    Lemma type_spine_subst l k t : type_spine (subst l k t) -> type_spine t.
    Lemma type_spine_inst_ty pp pu params d t : type_spine (inst_ty pp pu params d t) -> type_spine t.
    Lemma strip_up_type_spine t : type_spine (strip_up t) = type_spine t.
    Lemma strip_prods_type_spine n t Δ T :
      FixShape.strip_prods n t = Some (Δ, T) -> type_spine T -> type_spine t.
    Lemma recarg_type_spine pp pu params d t n s Δ T sT ind u args sI :
      FixShape.strip_prods_s n (inst_ty pp pu params d t) s = Some (Δ, T, sT) ->
      FixShape.strip_up_s T sT = (tInd ind u args, sI) -> type_spine t.

New statements (the hypothesis `type_spine t` comes first, nothing else
changes):

    Lemma decompose_prods_strip t s Δ T s' :
      type_spine t ->
      FixShape.decompose_prods t s = (Δ, T, s') ->
      ∑ T', (FixShape.strip_prods #|Δ| t = Some (Δ, T')) × (strip_up T' = T).

    Lemma decompose_prods_strip_s t s Δ T s' :
      type_spine t ->
      FixShape.decompose_prods t s = (Δ, T, s') ->
      ∑ T'' s'', (FixShape.strip_prods_s #|Δ| t s = Some (Δ, T'', s'')) ×
        (FixShape.strip_up_s T'' s'' = (T, s')).

Callers, all discharging the hypothesis by `recarg_type_spine`: `recarg_corr`
in `ModelFixOk.v`, and the recursive argument steps of `ModelFixSol.v`
(Section FixProp) and `ModelFixType.v` (Section FixType), both branches each.

**Statements that follow the checker (`strip_up` becomes `strip_lifts`).**
The guard states these comparisons with `strip_lifts` since note 92
(`FixShape.def_shape_lk`, `recarg_prefix_ok`), so the model's copies of them
are restated to match; they are what the checker hands over, not a choice of
the model.

- `ModelFix.v`, `decompose_prods_concl`.
  Old: `FixShape.decompose_prods t s = (Δ, T, s') -> strip_up (dconcln #|Δ| t) = T`.
  New: `FixShape.decompose_prods t s = (Δ, T, s') -> PCUICInductiveRenaming.strip_lifts (dconcln #|Δ| t) = T`.
  `dconcln` gains the arm `| tUpA _ _ f => go f`, as `decompose_prods` has.
  New lemma `interp_strip_lifts g v γ t : interp g v γ (PCUICInductiveRenaming.strip_lifts t) = interp g v γ t`.
  `decompose_prods_concl_interp` is unchanged in statement.
- `ModelFixOk.v`, record `shape_facts`, field `sf_idx`.
  Old: `map strip_up (skipn sh.(FixShape.fs_nup) sf_args) = List.rev (map tRel (seq 0 sh.(FixShape.fs_nidx)))`.
  New: the same with `map PCUICInductiveRenaming.strip_lifts`.
  Lemma `sf_idxT` likewise. New lemma
  `interp_lift_strip_lifts g v γ n k t : interp g v γ (lift n k (PCUICInductiveRenaming.strip_lifts t)) = interp g v γ (lift n k t)`.
- `ModelFixSol.v`: the section hypothesis of Section FixProp
  (`map strip_up (firstn nup args') = firstn nup (to_extended_list_k ..)`) and
  the matching field of record `block_hyps`; `ModelFixType.v`: the section
  hypothesis of Section FixType and the matching field of record
  `fix_block_checks`. Old: `map strip_up (firstn .. args') = ..`. New:
  `map PCUICInductiveRenaming.strip_lifts (firstn .. args') = ..`.
  These records are filled from the checker's reflection lemmas
  (`ModelGlobal.v`, `ModelRealizedEnvironment.v`, `ModelGenericBlocks.v`),
  which compile unchanged: the checker already produced the `strip_lifts`
  form, so the old form could not have been supplied.

No root statement changes. Since the model interprets both lifts as their
bodies (`interp_strip_up`, `interp_strip_lifts`), the semantic content of
every restated equation is the same.

**Other arity lift twins added in the dependents of `ModelSound.v`**
(mechanical, same content as the sort lift case next to them):
`interp_genv_eq_box` and `mpos_of_comparison` (`ModelRecursive.v`),
`interp_noccur_box` (`ModelRel.v`), `ind_occ_ok`, `interp_rename_box`,
`interp_rename_on_box` (`ModelGenericBlockRealization.v`), `headok_ext` and
`dconcln_add` (`ModelFixType.v`), `inst_ty_strip_sort` (`ModelFixSol.v`),
`nested_up_reduct_typed`, `nested_up_reduct_interpretation`,
`nested_up_of_interpretation` (`ModelNestedTypedReduction.v`),
`decompose_prods_noocc`, `decompose_prods_rename` (`ModelNestedNewInd.v`),
`nested_abstraction_interpretation` (`ModelNestedAbstraction.v`),
`nested_comparison_abstraction_interpretation` and
`nested_comparison_constructor_observation`
(`ModelNestedComparisonAbstraction.v`),
`nested_constructor_abstraction_observation`
(`ModelNestedConstructorAbstraction.v`), `uniform_abstraction_owner_absent`
(`ModelNestedUniformLocality.v`), four destruct patterns of
`NestedMvpTarget.v`.

Fixpoints over type shapes that have a default arm (`dom_noocc`, `pshape`,
`dsetn`, `curn`, `uncn`, `dsetp`) get no arity lift arm: no proof needed one.

**Alternatives rejected.**
(a) Assume injectivity in the model, to say a typed type is never an arity
lift: forbidden (a new hypothesis on the model roots).
(b) Make `strip_prods` and `strip_prods_s` read through arity lifts, so the
two decompositions agree everywhere: a pcuic and checker edit that changes
what the guard accepts, for a case typing excludes.
(c) Make `decompose_prods` stop at an arity lift: reverses note 92.

**State.** With this, all 335 files of `setmodel/theories` build.

## 114. The extracted typing block test counted 15 typing constructors; typing has 19 (RULED 2026-11-11)

Ruling (user, 2026-11-11): "accept 112 to 114 and push"

**Problem.** The full mode of `tools/test-nested-positivity.py` runs
`safechecker/tests/NestedPositivitySmoke.ml`, which feeds every quoted
constructor of `typing` to the nested positivity checker and then checks how
many it saw. The expected number was the literal 15, written on 2026-11-04
(commit `e6ebf5e2d`), before the lift rules `type_Up`, `type_Raise`,
`type_Lower` and `type_UpA` were added. The list is computed from the real
inductive (`nt_native_types` in
`safechecker/theories/kernel/TemplateNestedKernelTests.v`), so the run accepted
all 19 constructors and then stopped with

    Fatal error: exception Failure("expected 15 PCUIC typing constructors, found 19")

before reaching the exhaustive fixtures that follow. The failure is older than
the arity lift work: the constant was already stale at `70b8c3cb8`. It was not
seen because only the `--environment-only` mode had been run.

**Decision.** The constant is now 19, in the test and in its message.

Old text:

    if index <> 15 then
      failwith (Printf.sprintf "expected 15 PCUIC typing constructors, found %d" index);

New text:

    if index <> 19 then
      failwith (Printf.sprintf "expected 19 PCUIC typing constructors, found %d" index);

This does not weaken the test: every constructor is still run and must be
accepted, and the count is still checked, against the number of constructors
`typing` has today.

**Alternative rejected.** Drop the count. It guards against a silently
truncated constructor list, so it stays.

**State.** The full mode passes: 19 typing constructors accepted, all
exhaustive and block fixtures pass, including the two fixtures of note 108.

## 115. The arity lift branch is rebased onto the mode free upstream (RULED 2026-11-11)

Ruling (user, 2026-11-11): "go with 115, delete trans_nonlambda_source"

**Problem.** `arity-lift` (41 commits on the merge base `9b2008b03`) had to be
rebased onto `origin/fully-annotated-syntax` at `98e8e0c1d` (14 commits). Since
the base, upstream renamed the checker directories, renamed the injectivity
assumptions, removed the PCUIC conversion modes, merged the two Template
packages into one, added `NatLit`, and added the delta height and lazy delta
comparison. Several of these touch the arity lift, so the rebase needed
decisions. They are recorded here; the earlier notes keep their text, with the
names and paths they had when they were written.

**What was done.** A real `git rebase`, commits and messages kept. 40 of the 41
commits are on top of `98e8e0c1d`. The commit "Match the dialect rejection
tests to the exporter's dialect version" (`e82eebf74` before the rebase) became
empty and was skipped: upstream rewrote these tests of `pipeline/run_tests.sh`
so that they no longer depend on the version number, and upstream's text was
taken. The rebased commits are not expected to build one by one. Three new
commits repair the tip, one per package group (PCUIC, the checker, the set
model), and one records this note.

**Name mapping used.**

Directories (ours follow upstream's layout):

| before | after |
| --- | --- |
| `safechecker/theories/untyped` | `safechecker/theories/almost-untyped-template-checker` |
| `safechecker/theories/kernel` | `safechecker/theories/environment-checker` |
| `safechecker/theories/nested` | `safechecker/theories/nested-checker` |
| `safechecker/theories/typed` | `safechecker/theories/pcuic-typechecker` |
| `safechecker/theories/template` | `safechecker/theories/template-cumulativity-checker` |
| `safechecker/theories/typing` | `safechecker/theories/template-typechecker` |
| `template-rocq`, `template-pcuic` | `template` (one package) |

Our three new files went where upstream moved their directory:
`almost-untyped-template-checker/UntypedSpineNormal.v`,
`nested-checker/PCUICNormalCoreSize.v`, `pcuic-typechecker/PCUICRaiseLift.v`,
each with its entry in `safechecker/_RocqProject.in` next to the file it
followed before.

Identifiers, in every line our commits added:

| before | after |
| --- | --- |
| `Property1` | `DeepTypeCtorInjStatement` |
| `Property2App` | `NeutralAppInjStatement` |
| `cumulSpec0 typing Σ Γ pb t u A`, `≤s[pb]` | `convSpec0 typing Σ Γ t u A`, `=s` |
| `cumul_X` (rules and lemmas) | `conv_X` |
| `cumul_UpA`, `cumul_upA_beta` | `conv_UpA`, `conv_upA_beta` |
| `compare_sort Σ Conv`, `compare_universe Σ Conv` | `eq_sort Σ`, `eq_universe Σ` |
| `typing_cumulSpec0_ind`, `Pcumul Γ pb`, `cumulT Γ Conv` | `typing_convSpec0_ind`, `Pconversion Γ`, `conv_relationT Γ` |
| `cumul_typing w _ _ _ _ _ c` | `conv_typing w _ _ _ _ c` |
| `context_cumulativity_typing` | `context_conversion_typing` |
| `direct_model_cumul_complete`, `_total`, `_sound` | `direct_model_conv_complete`, `_total`, `_sound` |
| `untyped_complete` (reference checker) | `untyped_reference_complete` |
| `cumul_complete` | `conv_complete` |

Where a mode argument stood (`Conv`, or a bound `pb`), it is dropped.

**Statements that differ from both parents.** Upstream has no arity lift and
our side had modes, so the arity lift rules exist in neither parent in the form
they have now.

1. The two conversion rules, in `pcuic/theories/PCUICCumulativitySpec.v`.

   Before the rebase:

       cumul_UpA : forall T T' s' t' f f' sU,
         typing Σ Γ (tUpA T s' f) (arity_up T s') ->
         typing Σ Γ (tUpA T' t' f') (arity_up T s') ->
         Σ ;;; Γ ⊢ T ≤s[Conv] T' : tSort sU ->
         compare_sort Σ Conv s' t' ->
         Σ ;;; Γ ⊢ f ≤s[Conv] f' : T ->
         Σ ;;; Γ ⊢ tUpA T s' f ≤s[pb] tUpA T' t' f' : arity_up T s'

   Now:

       conv_UpA : forall T T' s' t' f f' sU,
         typing Σ Γ (tUpA T s' f) (arity_up T s') ->
         typing Σ Γ (tUpA T' t' f') (arity_up T s') ->
         Σ ;;; Γ ⊢ T =s T' : tSort sU ->
         eq_sort Σ s' t' ->
         Σ ;;; Γ ⊢ f =s f' : T ->
         Σ ;;; Γ ⊢ tUpA T s' f =s tUpA T' t' f' : arity_up T s'

   `cumul_upA_beta` becomes `conv_upA_beta` with the same six premises and the
   conclusion written with `=s` in place of `≤s[pb]`. Nothing is lost: the
   premises were already at `Conv`, and upstream has one relation where there
   were two modes. Both rules stand after `conv_cofix_up`, as cases 41 and 42
   of the two principles of that file and of `typing_convSpec0_ind`
   (`pcuic/theories/PCUICCumulSize.v`). The typing rule `type_UpA`, with its
   premise `arity_relevant` of note 112, is unchanged.

2. The syntactic comparison, `pcuic/theories/PCUICEquality.v`:

       eq_UpA T T' s' t' f f' :
         Σ ⊢ T ==[ 0 ] T' -> cmp_sort s' t' -> Σ ⊢ f ==[ 0 ] f' ->
         Σ ⊢ tUpA T s' f ==[ napp ] tUpA T' t' f'

   (before: `<==[ Conv , 0 ]` on the premises, `cmp_sort Conv s' t'`,
   `<==[ pb , napp ]` on the conclusion).

3. `alpha_UpA` and its helpers `alpha_arity_up_sort`, `alpha_arity_up`
   (`pcuic/theories/PCUICAlphaAdmissible.v`) lose the mode: their hypotheses
   read `eq_term_upto_univ_napp empty_global_env (eq_universe Σ) (eq_sort Σ) 0 X X'`
   and `eq_sort Σ s' t'`, the conclusion `convSpec0 typing Σ Γ (tUpA T s' f) (tUpA T' t' f') X`.

4. Upstream's `trans_nonlambda_source`
   (`template-cumulativity-checker/TemplateConversionDeltaHeightSoundness.v`)
   is deleted, by the ruling above. It said that a term which is neither a
   lambda nor a sort lift does not erase to a lambda:

       (match t with tLambda _ _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
       Ast.isLambda (trans t) = false

   This is false at an arity lift, which erases to its body, and its only
   caller, `beta_apply_single_sound`, no longer uses it (item 2 of the next
   list). The rebase first kept it with `tUpA _ _ _` added to the excluded
   shapes; with no caller left it is removed instead.

5. Upstream's delta height lemmas take one argument fewer. In the same file
   `beta_apply_single_sound`, `expose_beta_sound`, `unfold_beta_sound`,
   `next_sound`, `steps_sound`, `schedule_sound`, and in
   `TemplateConversionDeltaHeightCorrectness.v` `delta_height_progress`,
   `delta_height_common`, `delta_height_types`, `delta_height_sound`, no
   longer depend on the section hypothesis
   `hHeads : DeclarativeNeutralInjectivity Σ`. Their statements are upstream's;
   they are stronger, not weaker.

6. New lemma, `almost-untyped-template-checker/UntypedSpineNormal.v`:

       Lemma strip_lifts_typing {Γ t T} :
         typing Σ Γ t T -> ∑ T', typing Σ Γ (strip_lifts t) T'.

No root statement differs from both parents. The roots listed for the gate
were compared one by one at the tip, at upstream and before the rebase: each
is either upstream's statement or ours. The eight roots that note 111 put in
equality form (`check_template_kernel_environment_view`,
`lean_roundtrip_of_view`, `lean_roundtrip_proved`, `run_unified_roundtrip`,
`run_unified_roundtrip_rocq`, `run_template_nested_kernel_environment_view`,
`rocq_roundtrip_proved`, `rocq_roundtrip_proved_of_view`) keep that form;
upstream had not changed their statements since the base. The two eta pipeline
files stay deleted. Upstream's changes to them since the base were read first:
split import lines, the helper renames `backend_cumul_plan_exportable` to
`backend_conv_plan_exportable` and `exportable_cumul_elaborate` to
`exportable_conv_elaborate`, and the new field `cst_height` copied in a
constant body. None is a statement change, so nothing was carried over.

**Upstream definitions and proofs that gained an arity lift case with real
content.**

1. `unfold_head_sound` and `expose_beta_sound`
   (`TemplateConversionDeltaHeightSoundness.v`), inductions on a PCUIC term
   whose erasure is unfolded or beta exposed at the head. New case: the lift
   node is inverted (`inversion_tUpA_parts`), the induction hypothesis is
   used on the body, and the result is the same lift around the new body,
   related by the congruence `upA_step_comparison_sound`. This mirrors
   upstream's sort lift case, which uses `conv_Up`.

2. `beta_apply_single_sound` (same file). Upstream took the head `f` of the
   application apart by cases: a lambda gives a beta step, a sort lift is
   refuted by typing, anything else is not a lambda after erasure. An arity
   lift fits none of these: `tUpA T s' (tLambda ..)` is typed at a product and
   erases to a lambda, so the erased application does take a beta step. The
   proof now reads the head below its lifts (`source_surface_core`) and, when
   a lambda is found there, uses `source_beta_sound`, the lemma of
   `TemplateConversionSimulations.v` that moves each arity lift to the reduct
   with `conv_upA_beta` and then takes the beta step. The statement is
   upstream's. This is why `hHeads` is no longer needed (item 5 above).

3. Upstream's lazy delta proofs follow note 99. That note gave
   `neutral_sound`, `trans_const_inv` and `ordinary_application_origin` the
   hypothesis that the source's spine is plain (no arity lift at an applied
   head), because an erased application may come from a source whose head is
   lifted. Upstream's new files were written against the statements without
   it. Adapted, with no statement of theirs changed:
   `lazy_delta_constant_heads`, `lazy_delta_application_congruence`,
   `lazy_delta_neutral_comparison`
   (`TemplateConversionLazyDeltaSoundness.v`), `lazy_delta_initial_spine`,
   `lazy_delta_types_complete` (`TemplateConversionLazyDeltaCompleteness.v`),
   and the two acceptance theorems of
   `almost-untyped-template-checker/UntypedLazyDeltaSoundness.v`. The neutral
   comparison goes through `neutral_join`, which first replaces each source by
   its plain normal form (`spine_normal`). `lazy_delta_initial_spine` does the
   same before reading the spine, and types the result with
   `strip_lifts_typing`.

Mechanical cases, for the record: the size function and the cases 41 and 42 of
the principles; the renaming, instantiation and universe substitution cases
of `conv_UpA` and `conv_upA_beta`; `sort_of_type_compare` now concludes
`eq_sort`, read as such by `arity_sort_nonpropositional` of note 112. The new
upstream files on Template terms (constant argument comparison before delta
unfolding, definition heights, `NatLit`) have no arity lift case: a Template
term has no lift node.

**Alternatives rejected.**

- Merge instead of rebase. The request was a rebase, and it keeps one commit
  per step of the arity lift.
- Keep `hHeads` on the delta height lemmas, to leave upstream's argument lists
  alone. The proofs do not use it any more, and a section hypothesis that a
  proof does not use is not an argument of the lemma.
- Restate upstream's lazy delta lemmas with plain spine hypotheses. Their
  callers have typed sources and nothing else, so the hypothesis would have
  reached `untyped_checker_sound` and `untyped_complete`. Normalising inside
  the proof costs nothing and leaves every statement as upstream wrote it.
- Refute an arity lift at the head of `beta_apply_single_sound`, as upstream
  does for a sort lift. It is false: a lifted lambda is typed at a product.

**State (2026-11-11).** The seven packages of upstream's layout build from a
clean tree (utils 48 files, common 26, pcuic 142, template 20, export 41,
safechecker 207, setmodel 335; upstream folded `template-rocq` and
`template-pcuic` into `template`, so the eight packages of the earlier gate
are now seven). The `.v` diff against `98e8e0c1d` adds no `Admitted`, `admit`
or `Axiom`; its seven `Parameter` and `Hypothesis` lines (a module type field
for `tUpA` and section hypotheses of local principles) are the seven the
branch had before the rebase. `Print Assumptions`, root by root against the
outputs taken before the rebase: the 27 checker roots, the 6 pipeline roots
and the 30 set model roots have the same axiom sets (34 names on the checker
side, the primitive integer, float and string axioms and
`ProofIrrelevance.proof_irrelevance`; 74 names on the set model side).
Upstream's two new roots, `UntypedLazyDeltaCompleteness.untyped_complete` and
`UntypedLazyDeltaSoundness.untyped_checker_sound`, depend on 33 names, the
primitive ones only, which is the count upstream reports. `make -C pipeline
test` passes (0 failures, 278 streaming cases; the Lean reader part is skipped
by the harness, no `lean4export` on this machine). The full mode of
`tools/test-nested-positivity.py` passes (56 checks, the typing block with its
19 constructors, the two fixtures of notes 107 and 108). The arity lift
examples of `TemplateDirectDeclarationTests.v` (`d_simple`, the top level,
inner `f (h 0)`, dependent `Q (h 0) p`, binary and inner binary lifts) compile
with the checker.

## 116. Inductive cumulativity by explicit lifts: the irrelevant fragment of Timany and Sozeau (decided, to review, 2026-11-11)

Request (user, 2026-11-11, relayed): "now do the cumulative inductive part
using the work of Timany and Sozeau". Scope decision (the coordinator's, not
a ruling of yours): phase 1 is the irrelevant fragment, written as equations
between codes in the style of `conv_up_Prod` and `conv_up_dom`; strict
covariance is note 117 (OPEN, section 1.0).

This note revises the ruling recorded in section 2 ("Inductive cumulativity
is ruled out (49, 50, 53)"). The reason of that ruling still binds and is
respected here: no rule below reads its conclusion type off one side, both
nodes are typed in the premises, and the conclusion sits at a sort both sides
are lifted to. What changes is that two inductive types at different
instances are no longer always distinct.

**State on 2026-11-11.** This note and note 117 were written before any
code, as asked. Done and built: the two notes and 116.2 (the stronger
declaration check). NOT done: the rules themselves (116.3), the model lemma
(116.4), the new case of the open assumption (116.1), the normal forms and
the checker (116.6), the tests of accepted examples. So the checker does not
accept inductive cumulativity yet, and nothing that exists today has changed
its meaning. The items are marked (done), (planned) or (not started); nothing
marked (planned) or (not started) is in the tree. The order of what remains,
and why the pieces cannot land one by one, is in 116.8. The work continues
with the model lemma (116.4); the choice it held is closed there, by the
coordinating agent and not by you, so it is yours to overrule.

**Ruling on the shape of the rules (user, 2026-11-11, relayed):** "you need to
implement it with the lift commuting with inductive type constructor using a
conversion rule for cumulative inductive type". This rules the SHAPE of the
rules of 116.1 and 116.3 only; the note as a whole stays decided, to review.
Sections 116.1, 116.3, 116.5 and 116.6 below were rewritten on 2026-11-12 to
the commuting shape, as it stands in the tree; the two sided design written
before this ruling (two lifted nodes compared at a common sort) is kept in
each of them as a rejected alternative. Section 116.4 (the model lemma) is
the same lemma for both shapes and is not affected.

**Second ruling, on the instance to instance rule (user, 2026-11-11, relayed):**
asked whether to keep, next to the commutation rule, a rule relating two
`tInd` nodes of one block at two instances, the user answered "only if needed
for now". So the design is the commutation rule ONLY; an instance to instance
rule is added only for a pair shown not derivable from commutation and the
existing lift rules AND needed by one of the examples of the task; a pair that
is not derivable and that no listed example needs is left out and recorded as a
known incompleteness. No rule of this note is the rule of Timany and Sozeau
taken as is: in their system subtyping between instances is the primitive and
one argument list serves both instances, whereas here `nat` and `tUp 0 1 nat`
are neither convertible nor at one type.

**State of step 3 (2026-11-11):** the model lemma of 116.4 is proved for every
plain block (variants, propositional and relevant recursive blocks) as the new
field `bo_var` of `block_ok` in `setmodel/theories/ModelGlobal.v`, with no
specification change and every root unchanged. It is carried by the
environment models as the fields `em_var` (`env_model`) and `rm_var`
(`realized_env_model`), and proved for the generic blocks too
(`ModelGenericBlocks.v`). A nested block of the supported fragment has no
variance (`mvp_block_okb` asks `ind_variance = None`), so the field is vacuous
there (`ni_var_new`). Step 3 of 116.8 is done; all thirty set model roots are
unchanged.

**Acceptance target (user, 2026-11-11, relayed):** "Also make sure that it will
allow to typecheck PCUICTyping", narrowed the same day: "no I mean the
definition of typing in PCUICTyping only". So the target is that the checker
accepts the inductive declaration `typing` of `pcuic/theories/PCUICTyping.v`
(the mutual block as Rocq declares it). The environment given to the checker is
the dependency closure of that one declaration; the lemmas, the induction
principles and the other definitions of the file are out of scope. It is a
requirement of this note and a test of the final gate. What is rejected today,
declaration by declaration, sorted by cause, is recorded in note 119.

### 116.1 A change to the CONTENT of an open assumption is forced (needs your eye first)

**Rewritten 2026-11-12 to the commutation design (notes 118, 126, 128). The
two sided design is at the end, as a rejected alternative.**

The task says the open assumptions keep their text. For
`DeepTypeCtorInjStatement` the statement keeps its text; the relation it
concludes, `deep_type_ctor_agree`, gains ONE case. That is a change of the
content of an open assumption, and it is forced by the commutation rule
`conv_up_Ind` (116.3), whatever else is decided.

Counterexamples to the old relation once `conv_up_Ind` exists. Each pair is
weak head normal on both sides, typed, convertible, and related by no old
case:

1. `tUp 0 1 (list@{0} nat)` and `list@{1} (tUp 0 1 nat)` at `Type@{1}`: this
   is the conclusion of the rule itself. A stuck lift against a node; there
   was no mixed case.
2. `prod@{1,0} (tUp 0 1 nat) nat` and `prod@{0,1} nat (tUp 0 1 nat)`: two
   nodes at `Type@{1}` with different instances, both convertible to
   `tUp 0 1 (prod@{0,0} nat nat)` by the rule, hence to each other by
   symmetry and transitivity. `dtca_Ind` wants equal instances.
3. `tUp 0 2 (list@{0} nat)` and `tUp 1 2 (list@{1} (tUp 0 1 nat))`: two stuck
   lifts with different source sorts (the rule on the left, the rule under
   `conv_up_up` on the right). `dtca_Up` wants equal source sorts.

The lift over a node stays weak head normal: the rule is a conversion rule
and not a reduction step (ruling; note 118.3 gives the reason it cannot be a
step in this tree: the target instance is not a function of the lift, for
`prod@{u,v}` at `Type@{max(u,v)}` the lift from 0 to 1 has the targets
`{1,0}`, `{0,1}` and `{1,1}`).

The added case, as it is in `pcuic/theories/Conversion/PCUICNormalInjectivity.v`
(note 128; `dtca_Ind` and `dtca_Up` keep their text and remain the only
cases for a block whose `ind_var` is `None`, in particular every block
without a variance):

    Inductive lift_pair (X Y : term) : term -> term -> Type :=
    | lift_pair_here : lift_pair X Y X Y
    | lift_pair_left sa s' : lift_pair X Y (tUp sa s' X) Y
    | lift_pair_right sb s' : lift_pair X Y X (tUp sb s' Y)
    | lift_pair_both sa s' sb s'' : lift_pair X Y (tUp sa s' X) (tUp sb s'' Y).

    | dtca_Ind_irr i u u' args args' mdecl idecl v A B :
        declared_inductive Σ i mdecl idecl ->
        ind_var i mdecl idecl = Some v ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance_variance (eq_universe Σ) v u u' ->
        ind_args_chain Σ Γ mdecl idecl u u' args args' ->
        lift_pair (tInd i u args) (tInd i u' args') A B ->
        deep_type_ctor_agree Σ Γ A B.

`ind_var i mdecl idecl` is the variance of a MOVABLE block and `None`
otherwise (note 126, extended to arity entries by note 127, to the
constructors by note 130, narrowed by notes 131 and 134). `ind_args_chain`
walks the declared telescope: two arguments at a sort entry are related by
`Chain`, at an arity entry by `Chain` at every argument, at any other entry
by a conversion (note 128).

Until this case existed the old relation was refutable in any environment
declaring a movable block and inhabiting two of its instances, so the rule
and the case landed in one series (note 121).

`DeclarativeNeutralInjectivity` and `DeepNormalizationIn` keep text and
content. `DeclarativeComparisonInjectivity` keeps its text; its field
`coinductive_constructor_arguments` is the reason coinductive blocks are not
movable (note 134).

**Rejected alternative: the two sided design (written before the ruling).**
No oriented rule; one rule `conv_Ind_irr` relating
`tUp s S (tInd i u args)` and `tUp s' S (tInd i u' args')` at a sort `S`
above both, with a premise `args_up_conv` relating the arguments up to one
lift on either side, and the case

    | dtca_Ind_irr i u u' args args' mdecl idecl v A B :
        declared_inductive Σ i mdecl idecl -> ind_variance mdecl = Some v ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance_variance (eq_universe Σ) v u u' ->
        args_up_conv (fun Δ x y T => convSpec0 typing Σ Δ x y T) Γ args args' ->
        under_lift (tInd i u args) A -> under_lift (tInd i u' args') B ->
        deep_type_ctor_agree Σ Γ A B

Rejected by the ruling ("the lift commuting with inductive type constructor
using a conversion rule"). Its technical weaknesses, found later: the
premise relates the arguments with no reference to the declared telescope,
so nothing said at which type two arguments are compared (the present case
walks the telescope); and it fired on every block with a variance, including
those whose arguments cannot be raised (a let in the telescope, an entry
whose type reads an irrelevant level in a way no lift follows), for which
the two nodes are not typed at a common sort by any derivation
(note 126).

### 116.2 The irrelevance condition is too weak: let bound parameters (done)

`irrelevant_variance_ok` (`pcuic/theories/PCUICAst.v`) checks constructor
arguments, result indices and projection types. It does not look at the
BODY of a let bound parameter, which constructor arguments may mention.

Counterexample. `Inductive I@{u} (A := Type@{u}) : Type@{u+1} := c : A -> I.`
The only constructor argument is `x : tRel 0`, free of `u`, so the variance
`[Irrelevant]` passes. But `I@{0}` is `{ c X | X : Type@{0} }` and `I@{1}` is
`{ c X | X : Type@{1} }`. The type equation would give
`tUp 1 2 I@{0} = I@{1} : Type@{2}`, then `type_Lower` gives
`c@{1} Type@{0} : I@{0}`, a closed normal term of `I@{0}` that is not a
constructor of `I@{0}` applied to well typed fields: a match on it is stuck
(canonicity fails), and in the set model `I@{0}` and `I@{1}` are different
sets, so the equation is not valid. The condition was sound so far only
because no rule used it.

Old text:

    Definition irrelevant_variance_ok_body (irr : nat -> bool) (own : inductive -> Instance.t -> bool)
        (idecl : one_inductive_body) :=
      forallb (fun c => irr_free_context irr own c.(cstr_args)
                       && forallb (irr_free irr own) c.(cstr_indices)) idecl.(ind_ctors)
      && forallb (fun p => irr_free irr no_own p.(proj_type)) idecl.(ind_projs).

New text:

    Definition irr_free_let_bodies (irr : nat -> bool) (Γ : context) : bool :=
      forallb (fun d => option_default (irr_free irr no_own) d.(decl_body) true) Γ.

    Definition irrelevant_variance_ok_body (irr : nat -> bool) (own : inductive -> Instance.t -> bool)
        (params : context) (idecl : one_inductive_body) :=
      forallb (fun c => irr_free_let_bodies irr params
                       && irr_free_context irr own c.(cstr_args)
                       && forallb (irr_free irr own) c.(cstr_indices)) idecl.(ind_ctors)
      && forallb (fun p => irr_free irr no_own p.(proj_type)) idecl.(ind_projs).

`irrelevant_variance_ok` passes `mdecl.(ind_params)`. The bodies are checked
once per constructor, because a constructor's telescope is the parameters
followed by its arguments: a block with no constructor, in particular the
arities stage of a declaration, stays constrained by the shape of its
variance list only, and `pcuic_inductive_variance_ok_arities` keeps its
statement. The Template decision `template_variance_okb`
(`template/translation/PCUICToTemplateVariance.v`) gains the same test on
`ind_params`, and `template_variance_okb_trans` (the two decisions agree)
keeps its statement. Fixtures: `let_parameter_body_rejected`,
`let_parameter_body_accepted_when_invariant`,
`let_parameter_body_free_of_the_level_accepted`,
`let_parameter_body_unread_without_constructor`
(`pcuic/theories/Conversion/PCUICTemplateVarianceTests.v`) and their Template
twins (`template/translation/PCUICToTemplateVarianceTests.v`).

What the quoter does with let bound parameters (checked by quoting, the
quoter is NOT changed). The stronger test could have rejected a block that
Rocq itself declares with an irrelevant or template level in a let body. It
does not, on the shapes I tried, for two independent reasons:

- a template block. `#[universes(template)] Inductive letw (A : Type)
  (B := wrap A) : Type := mklw : B -> letw A.` gets NO template level from
  Rocq (warning "This inductive type has no template universes"): Rocq never
  makes template a level that occurs in a let parameter body. Its quoted
  variance is `Some []` and `template_variance_okb` accepts it. So
  `template_variance` (`template/src/quoter.ml`), which computes `Irrelevant`
  for a template level that no constructor argument, result index or
  projection type uses, needs no extra case for let bodies;
- a polymorphic cumulative block. For
  `Inductive letI@{u v | u < v} (A : Type@{v} := Type@{u}) : Type@{v} :=
  mkI : A -> letI.` Rocq infers `u` Covariant (the quoted variance is
  `[Covariant; Irrelevant]`), and Covariant is not an irrelevant position, so
  the block is accepted and `u` is treated as Invariant by phase 1. For
  `Inductive letJ@{u} (A : Type@{u}) (B := A) : Type@{u} := mkJ : B -> letJ A.`
  the let body does not mention the level, the variance is `[Irrelevant]`
  and the block is accepted. The counterexample `I@{u} (A := Type@{u}) :
  Type@{u+1}` itself is not accepted by Rocq in that form (the algebraic
  sort), and its accepted form is `letI`.

The three blocks are quoted and checked in
`safechecker/theories/pipeline/TemplateQuoteTemplateTests.v` (`letw_variance`,
`letI_variance`, `letJ_variance`). So the stronger check rejects only
declarations written by hand in the PCUIC or Template syntax with a variance
that Rocq would not infer.

What stays allowed to mention an irrelevant level, and why it is harmless:
the TYPES of parameters and indices and the sort of the block. A fully
applied node supplies the parameters and indices, the rule compares them, and
both nodes are typed, so the values fit both telescopes. An inhabitant
stores its fields and exposes its indices, nothing else; index TYPES and let
bodies of the index context are never read by a constructor argument. The
comment above `irr_free` says in one place that index types are checked and
in another that they are not; they are not, and the comment is to be
corrected with this change.

I looked for a second hole and found none, but two of the facts below are
semantic and their proof needs typing, which matters for 116.4. Stored
annotation sorts, the motive sort of a match and the instance of a projection
node are not read by `irr_free`. The set model reads the motive sort and the
sorts stored in a lambda, an application and a projection only through
`Sort.is_propositional`, which no instance changes, and it does not read the
instance of a projection node. A nested occurrence through another block at
an instance that mentions the level (`list@{u} (rose@{u} A)`) fails
`irr_free` and the quoter declares it `Invariant`. Two places are true only
of a well typed declaration:

- the two sorts stored in a product. The model reads them as the level bound
  of `setPi`. The bound does not bind on a well sorted product (`setPi_level`
  in `setmodel/theories/ModelSets.v`, the fact that validates
  `conv_up_Prod`), so a field type `forall x : A, B` has the same functions
  at both instances, but `setPi_level` asks that the codomain be small at the
  lower bound, and that is the sorting of `B` at the other instance, not a
  fact about the syntax;
- the parameters of an own occurrence. A field `c : T (F A) -> T A` with a
  non uniform parameter is `irr_free`, and the occurrence `T (F A)` is
  inhabited at the other instance only if `F A` fits the parameter telescope
  there, which is again the typing of the constructor at the other instance.

Both hold for a declaration that is well typed at every valuation of its
constraints, so neither is a counterexample. They decide how the model lemma
is proved (116.4).

### 116.3 The rules

**Rewritten 2026-11-12 to the rules as they are in
`pcuic/theories/PCUICCumulativitySpec.v`. The two sided rules are at the
end, as a rejected alternative.**

Instances are compared by the existing
`cmp_universe_instance_variance (eq_universe Σ) v u u'`
(`pcuic/theories/PCUICEquality.v`): any two levels at an `Irrelevant`
position, `eq_universe` at an `Invariant` or `Covariant` one. A `Covariant`
position is therefore treated as `Invariant` in phase 1.

The commutation rule (ruling; notes 118 and 126). A lift on a node of a
movable block goes into the node: the instance may move at the irrelevant
positions and each argument is itself or itself under one lift.

    Inductive up_shape : term -> term -> Type :=
    | up_shape_id : forall a, up_shape a a
    | up_shape_up : forall s s' a, up_shape a (tUp s s' a)
    | up_shape_upA : forall T s' a, up_shape a (tUpA T s' a).

    | conv_up_Ind : forall i u u' args args' mdecl idecl v s',
        All_local_env (lift_typing1 (typing Σ)) Γ ->
        declared_inductive Σ i mdecl idecl ->
        mdecl.(ind_variance) = Some v ->
        ind_movable i mdecl idecl = true ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance_variance (eq_universe Σ) v u u' ->
        ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
        ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
        All2 up_shape args args' ->
        wf_sort Σ s' ->
        leq_sort (global_ext_constraints Σ) (idecl.(ind_sort)@[u]) s' ->
        eq_sort Σ (idecl.(ind_sort)@[u']) s' ->
        Σ ;;; Γ ⊢ tUp (idecl.(ind_sort)@[u]) s' (tInd i u args) =s tInd i u' args' : tSort s'

Both nodes are typed by the premises (the two `ctx_inst`), and the
conclusion type is the sort of the right node, stated by `eq_sort` and not
read off a side. Typed instance: `i = list`, `u = [0]`, `u' = [1]`,
`args = [nat]`, `args' = [tUp 0 1 nat]`, `s' = Type@{1}`:
`tUp 0 1 (list@{0} nat) =s list@{1} (tUp 0 1 nat) : Type@{1}`. This is the
equation the accepted example needs: `l : list@{0} nat` is moved by
`type_Raise` to `tUp 0 1 (list@{0} nat)` and then by conversion to the
domain of `f`.

No rule relates two nodes at two instances directly ("only if needed for
now"). Two nodes at one sort are related through a common lower node by the
rule, symmetry and transitivity when such a node exists; the pairs that are
not derivable are recorded in notes 118.2 and 124 (the common instance is
the join).

The rule does not fire on a block that is not movable (`ind_movable`,
notes 126, 127, 130, 131, 134): a telescope entry that cannot be raised, a
let, an eta record, a body with primitive projections, a coinductive block.
Such a block behaves as if every level were invariant.

The constructor rule (notes 129 and 132), as it is in the tree:

    | conv_Construct_irr : forall i k u u' pars pars' fields fields' mdecl idecl cdecl v T,
        All_local_env (lift_typing1 (typing Σ)) Γ ->
        declared_constructor Σ (i, k) mdecl idecl cdecl ->
        mdecl.(ind_variance) = Some v ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance_variance (eq_universe Σ) v u u' ->
        #|pars| = mdecl.(ind_npars) ->
        #|pars'| = mdecl.(ind_npars) ->
        typing Σ Γ (tConstruct i k u (pars ++ fields)) T ->
        typing Σ Γ (tConstruct i k u' (pars' ++ fields')) T ->
        conv_ctx_inst (fun Γ t u A => Σ ;;; Γ ⊢ t =s u : A) Γ
          (pars ++ fields) (pars ++ fields')
          (List.rev (cstr_telescope i mdecl cdecl u)) ->
        Σ ;;; Γ ⊢ tConstruct i k u (pars ++ fields) =s tConstruct i k u' (pars' ++ fields') : T

Both nodes are typed at the type `T` the rule concludes at; the parameters
are not compared (they are determined by `T` up to lifts), the fields are
compared along the LEFT node's telescope. Typed instance:
`cons@{0} nat a l` and `cons@{1} (tUp 0 1 nat) a l` at
`T = list@{1} (tUp 0 1 nat)`. The rule is guarded by the variance and not by
movability; note 134.5 says why that is harmless on a block that is not
movable.

No rule fires on a block with `ind_variance = None`, and `conv_Ind`,
`conv_Construct` keep their text.

Iota and projections need no new declarative conversion rule: a match at
`puinst` on a constructor built at another instance is first rewritten by
`conv_Construct_irr` under the scrutinee congruence, then `conv_iota_rel`,
`conv_iota_irrel` or `conv_proj` fires with its present text (note 129;
field retyping is note 120). The normal form judgment follows by one
relaxed premise of `dn_iota` (note 141).

Unicity of typing up to `Chain` is untouched: no typing rule is added, terms
still move only by `type_Raise`, `type_Lower` and conversion, and a
conversion step is a `Chain` step.

**Rejected alternative: the two sided rules (written before the ruling).**

    | conv_Ind_irr : forall i u u' args args' mdecl idecl v S,
        ... (* both nodes typed, as above *) ->
        args_up_conv (fun Γ x y T => Σ ;;; Γ ⊢ x =s y : T) Γ args args' ->
        wf_sort Σ S ->
        leq_sort Σ (idecl.(ind_sort)@[u]) S ->
        leq_sort Σ (idecl.(ind_sort)@[u']) S ->
        Σ ;;; Γ ⊢ tUp (idecl.(ind_sort)@[u]) S (tInd i u args)
              =s tUp (idecl.(ind_sort)@[u']) S (tInd i u' args') : tSort S

with `args_up_conv` relating each pair of arguments up to one lift (`tUp`
or `tUpA`) on either side at any type both sides have, and a constructor
rule with the same premise on all arguments. The oriented equation was the
instance `S := sort of the right node` followed by `conv_up_refl`. Rejected
by the ruling. What it had that the present rules lack: it related two
nodes that disagree on which argument carries the lift
(`prod@{1,0} (tUp 0 1 nat) nat` and `prod@{0,1} nat (tUp 0 1 nat)`) in one
step, where the commutation rule goes through the common lower node. What
it lacked: the premise did not follow the declared telescope, and the
constructor rule compared parameters that the typing of the two nodes at
`T` already determines.

### 116.4 The set model (planned, not started; what the proof needs)

Lifts are interpreted as the identity (`ModelInterp.v`), so
`args_up_conv` gives equal argument values, and `conv_Construct_irr` is
immediate: `ctor_val` does not read the instance. The type rule needs the
model lemma of Timany and Sozeau: for a block that passes
`irrelevant_variance_ok`, two valuations `w`, `w'` that satisfy its
constraints and agree outside its irrelevant levels, and parameter values
that fit both telescopes, `g_ind` has the same elements at both. Stated on
the model's environment it would be a new field of `env_model`
(`setmodel/theories/ModelGlobal.v`), next to `em_ind` and `em_sub`, and the
case of `conv_Ind_irr` in `model_sound` would read it through one new
hypothesis of `Section Sound`, discharged from `env_model` like the others,
so that no root gains a hypothesis.

What I found when reading the model, to be honest about the size of this
step:

- The proof is an induction on the least fixed point (`block_lfp`,
  `setmodel/theories/ModelRecursive.v`, `Section Block`) with the family
  `R' w := fun j args x => forall w', w and w' agree outside the irrelevant
  levels -> the parameters among args fit at w' -> block_lfp w' j args x`.
  The existing induction principle on values, `em_rec`, is not enough: its
  hypothesis `rec_ih` covers direct recursive arguments only.
- The step transfers `ctor_fits` from `w` to `w'`. Today's transfer lemmas
  (`Section Pos2`: `noocc_eq2`, `pos_arg_sub2`, `postel_sub2`, used by
  `ctor_fits_vmono`) compare two interpretations of the block at ONE
  valuation. A two valuation version is needed, over the telescope of a
  constructor: parameters fit at `w'` by hypothesis, let bodies of parameters
  have the same value by 116.2, a field type with no own occurrence has the
  same interpretation, an own occurrence is the induction hypothesis.
- "A field type with no own occurrence has the same interpretation at `w`
  and `w'`" is syntactic for every node except a product (116.2, first
  bullet), and the induction hypothesis applies to an own occurrence only if
  its parameters fit at `w'` (116.2, second bullet). Both need the semantic
  typing of the constructor's telescope at `w'`, deeper than what `block_ok`
  records today (`bo_small` gives the smallness of each field type as a
  whole, not the sorting of the codomain of a product inside it, and not the
  fit of the parameters of an own occurrence).
- Smallness of the element in the carrier bound at `w'` is `bo_small` at
  `w'`, once the fields fit there.
- The fact has to be proved for each construction of a block's
  interpretation: the plain recursive blocks (`Section Rec` of
  `ModelGlobal.v`), the generic blocks (`ModelGenericBlocks.v`,
  `ModelBlocks.v`) and the nested ones (`ModelNestedNewInd.v`,
  `ModelNestedGenv.v`).

Two ways to close the two typed places:

(a) carry the typing: add to `block_ok` the two semantic facts for every
    valuation of the constraints (the codomain of every product inside a
    field type is small at its stored sort; the parameters of every own
    occurrence fit), proved from the typing of the constructor by the
    soundness theorem on the environment before the block, as `bo_small` is;
(b) restrict the syntax: `irr_free` reads the two sorts stored in a product,
    and an own occurrence in a block with an irrelevant level must repeat the
    parameters. The lemma becomes syntactic. Cost: a block with a functional
    field at a sort that mentions the level (a W type), or with a non uniform
    parameter, is declared `Invariant` and loses cumulativity, where Rocq
    grants it.

Decision (taken on 2026-11-11 by the coordinating agent of this run, not by
you; to review): (a). Reason: the request is the fragment of Timany and
Sozeau, and (b) would silently take cumulativity away from W types and from
blocks with a non uniform parameter. (b) stays the fallback for one
construction only if (a) is shown impossible there, with the obstacle
written here. Either way the lemma is a theorem about the model as it is
today, with no change to the specification, so it is proved and merged
before the rules. If the lemma cannot be proved without a hypothesis on the
model, that is a stop condition and is reported as such.

### 116.5 What phase 1 does not identify

**Rewritten 2026-11-12. Not re-verified against the tree in this pass: the
first item is the text of 2026-11-11 carried over.**

1. Two STUCK matches (or projections) that differ only at irrelevant
   positions of their instance stay distinct: `conv_Case` and `conv_Proj`
   compare the instance and the parameters as before. Rocq identifies them.
   This keeps `DeclarativeNeutralInjectivity` (`dna_case`, `dna_proj`) true
   as written; it is incomplete with respect to Rocq only for a conversion
   problem between two neutral matches at different instances, which
   elaboration by lift does not produce (it raises the scrutinee to the
   instance of the match it elaborates).
2. Two nodes of a block that is not movable, at two instances (116.3):
   never related, whatever the variance says.
3. Two nodes of a movable block at one sort that have no common lower node
   under the constraints in force (notes 118.2 and 124).
4. A `Covariant` position: compared by `eq_universe`. A lift into a strictly
   covariant position (`Box@{u} := box : Type@{u} -> Box`) is phase 2,
   note 117.

**Rejected alternative (two sided design).** With the rule between two
lifted nodes, item 3 would not exist: the two nodes are compared directly at
a sort above both. The ruling "only if needed for now" leaves item 3 as a
known incompleteness until an example of the task needs it.

### 116.6 Normal forms and the checker

**Rewritten 2026-11-12 to what is in the tree, with pointers to the notes
that give the statements. The two sided plan is at the end, as a rejected
alternative. State: pcuic and the `pcuic-typechecker` group are built; the
Template and untyped checkers are NOT (notes 146 and 147).**

Which side is normal: both. `tUp s s' (tInd i u args)` stays weak head
normal and so does `tInd i u args`; no reduction step is added, so step
determinism (note 95) is not touched. What changes is the FORM recorded for
a node of a movable block, and the comparison of two such forms:

- Deep normal forms (`pcuic/theories/Conversion/PCUICDeepNormal.v`): a node
  of a block with `ind_var = Some v` has the masked form
  `nfIndV i (ind_sort@[u]) (masked_instance v u) args`, and a constructor of
  such a block a masked constructor form (notes 127, 132, 135). A block with
  `ind_var = None` keeps the plain form, unchanged.
- The instance premise of `dn_iota` is masked on a movable block (note 141).
- Completeness of the comparison of two masked forms goes through the chain
  comparison at a node (notes 133 to 135) and the canonical forms of
  note 127.
- The PCUIC conversion view (`safechecker/theories/pcuic-typechecker`):
  instance tests masked (note 142); two nodes of a movable block are
  compared by a walk of the declared telescope, a sort entry by the chain
  comparison, an arity entry under its binder, any other entry by an
  ordinary request (notes 143 and 145.1); the head tags separate a lifted
  node from a plain one (notes 144, 145.2); two constructors of a
  cumulative block are compared by their fields (note 145.3).
- Template and untyped checkers: the same masked comparison is needed at
  `tInd` and `tConstruct` heads and at the iota test (note 140). The mask is
  `ind_var`, which is NOT a function of the erased declaration (note 146.2),
  and the environment checker has no annotated declaration to read it from
  (note 147). Not implemented; work stopped there.

What a Rocq inductive looks like after quoting (found, not changed): a
template polymorphic block becomes a polymorphic block with one level per
template level, declared `Irrelevant`, or `Invariant` when the level occurs
in a constructor argument, index or projection type; each occurrence carries
the instance Rocq computed (`list nat` is `tInd list [0] [nat]`,
`list (list A)` under a binder is `list@{max(0,s)} (list@{s} A)`); a Prop
lowered occurrence is a copy of the block; `nat` has no variance.

**Rejected alternative: the plan of the two sided design.** The form of a
node of ANY block with a variance recorded the instance with its irrelevant
positions erased and the arguments in `el` form (top lifts stripped, the
carried sorts dropped at parameter positions whose telescope type is a sort
or an arity); `el_gen` at two such cores did not compare the carried core
sorts; the Template comparison of two inductive heads ignored irrelevant
positions in Conv as well as in Cumul, decided from `ind_variance` alone.
Rejected with the two sided rules; and wrong as planned on a block that is
not movable, where the mask must not apply (note 146.2 gives a block with
the variance `[Irrelevant]` whose two instances are not convertible).

### 116.7 Alternatives rejected

- Oriented type rule `tUp s s' (tInd i u args) =s tInd i u' args' : tSort s'`
  only. It derives the two sided rule only through a join instance, which
  needs the arguments rewritten; the two sided rule gives the oriented one by
  `conv_up_refl`.
- Computed arguments (`args'` a function of `args`, in the style of
  `arity_up`). The right arguments of a real term are whatever the user
  wrote; a computed form would need a congruence by `conv_Ind` on top, at a
  telescope read off one side.
- Relaxing `conv_Ind` itself to compare instances up to irrelevant positions
  at the left sort. That is the rule you ruled out: its conclusion type is
  pinned by the left side only.
- Erasing all lifts in the arguments before comparing. Unsound with respect
  to derivability for a contravariant parameter.
- A reduction rule in either direction: 116.1.

### 116.8 Order of work and what is verified

State on 2026-11-11: steps 1 and 2 are done and built; steps 3 to 6 are not
started. No rule of 116.3 is in the specification, so the checker still
rejects every use of inductive cumulativity, and every root and every open
assumption has the text and the content it had before this note.

1. (done) this note and note 117.
2. (done) 116.2, alone: it only strengthens a declaration check. Verified by
   the build of the five packages that depend on it and by the fixtures named
   in 116.2.
3. (not started) 116.4, the model lemma, alone: a theorem about the model as
   it is, no change to the specification. It comes before the rules, because
   `model_sound` inducts on conversion: a rule without the lemma would put a
   hypothesis on the model in every root of the set model.
4. (not started) 116.3 in the specification with its cases in the inductions
   over conversion. They are few: the principles of
   `PCUICCumulativitySpec.v`, `PCUICCumulSize.v`, the six files of
   `pcuic/theories/Typing/` that have a case for `conv_up_dom`
   (`PCUICInstTyp.v`, `PCUICRenameTyp.v`, `PCUICUnivSubstitutionTyp.v`,
   `PCUICWeakeningEnvTyp.v`, `PCUICContextConversionTyp.v`,
   `PCUICCompletion.v`), `setmodel/theories/ModelSound.v` and
   `setmodel/theories/NestedInductiveRenamingTyping.v`. No completeness proof
   inducts on conversion.
5. (not started) 116.1 and 116.6: the new case of `deep_type_ctor_agree` and
   its consumers, the two normal form judgments (`dn_normal_construct`,
   `dn_iota`, `dn_proj` and their twins in `PCUICNormalCertificate.v`), the
   forms and the comparator (`normal_form_eqb` is used in 51 files), the
   Template comparison and the elaboration by lift.
6. (not started) tests: the accepted examples of the request; rejected: a
   lift across a non irrelevant level, a block with no variance, the
   covariant `Box` of note 117 at a higher instance.

Steps 4 and 5 are one change for the reason given at the end of 116.1: with
the rules and without the new case, the old text of the open assumption is
refutable on every environment with a variance block, and the roots are
vacuous there. If they are committed as a series on this branch, the branch
is not to be merged between the first and the last commit of the series.

# Block merged from `fully-annotated-syntax` (merge of 2026-11-09)

On `fully-annotated-syntax` the file above was shortened (`bf14eba40`) to the
condensed summary below. Both are kept. Its numbers clash with the numbering
above, so they are renumbered with an `F` prefix. Mapping: their section
`1` is `F1` and their items `1.1` to `1.12` are `F1.1` to `F1.12`; their
section `2` is `F2`; their section `3` is `F3`. Their own title line
`# Spec changes awaiting review` became the subsection title below. The text
is otherwise unchanged.

## 118. Inductive cumulativity as ONE commutation rule; the lift over a variance block stays stuck, because the erasure reads the instance (decided, to review, 2026-11-11)

This note carries out the two rulings recorded at the head of note 116 ("you
need to implement it with the lift commuting with inductive type constructor
using a conversion rule for cumulative inductive type", and "only if needed for
now" for a rule between two instances). It REPLACES the two sided design of
116.1 (the pairs and the reading of them), 116.3, 116.5 and 116.6 wherever they
differ; those sections are kept as the rejected alternative, the reason being
the ruling. 116.2 (done) and 116.4 (the set model lemma) are unchanged. Phase 1
only: an `Irrelevant` position may move, `Invariant` and `Covariant` positions
are compared by `eq_universe`.

**Needs your eye first.** Two points, both decided here by me and open to
reversal:

1. The commutation rule is a CONVERSION rule and not a reduction step: the
   lift over a variance block stays weak head normal. The coordinating agent
   read the ruling as also making it a step (118.3 says why that fails in the
   tree as it is, with the counterexample, and what it would cost).
2. Hence the content of the open assumption `DeepTypeCtorInjStatement` gains
   the one case planned in 116.1 (118.4, old and new text). `dtca_Ind` and
   `dtca_Up` keep their text.

### 118.1 The rule

One rule in `convSpec0`, in the family of `conv_up_Prod` and `conv_up_dom`. No
typing rule, no rule between two `tInd` nodes, no constructor rule.

    Inductive up_shape : term -> term -> Type :=
    | up_shape_id a : up_shape a a
    | up_shape_up s s' a : up_shape a (tUp s s' a)
    | up_shape_upA T s' a : up_shape a (tUpA T s' a).

    | conv_up_Ind : forall i u u' args args' mdecl idecl v s',
        All_local_env (lift_typing1 (typing Σ)) Γ ->
        declared_inductive Σ i mdecl idecl ->
        mdecl.(ind_variance) = Some v ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance_variance (eq_universe Σ) v u u' ->
        ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
        ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
        All2 up_shape args args' ->
        wf_sort Σ s' ->
        leq_sort (global_ext_constraints Σ) (idecl.(ind_sort)@[u]) s' ->
        eq_sort Σ (idecl.(ind_sort)@[u']) s' ->
        Σ ;;; Γ ⊢ tUp (idecl.(ind_sort)@[u]) s' (tInd i u args)
            =s tInd i u' args' : tSort s'

Reading: a lift on an inductive type of a block with a variance goes into the
node. The target is any well typed node of the block whose instance agrees
with the source outside the irrelevant positions and whose arguments are the
source arguments, each one unchanged, under a `tUp` (a type parameter) or under
a `tUpA` (a family parameter). Term parameters and indices are unchanged terms:
they are retyped by `type_Raise`, which does not change a term. No annotation
is forced: both nodes are typed by premises and the arguments are compared by
shape. The rule does not fire at `ind_variance = None`, so every Lean block is
as today.

The target is NOT a function of the source (for `prod@{u,v} : Type@{max(u,v)}`
the lift from 0 to 1 has the targets `{1,0}`, `{0,1}`, `{1,1}`). This is the
objection of 116.1; in a conversion rule it is harmless, all targets are
identified by symmetry and transitivity. It is what stops the rule from being a
step (118.3).

### 118.2 What the rule derives (the pairs of 116.1), and what it does not

With `conv_up_refl`, `conv_up_up`, `conv_Up`, symmetry and transitivity:

- pair 4, `tUp 0 1 (list@{0} nat)` and `list@{1} (tUp 0 1 nat)`: the rule.
- pair 1, `prod@{1,0} (tUp 0 1 nat) nat` and `prod@{0,1} nat (tUp 0 1 nat)`:
  both are targets of `tUp 0 1 (prod@{0,0} nat nat)`.
- pair 3, `tUp 0 2 (list@{0} nat)` and `tUp 1 2 (list@{1} (tUp 0 1 nat))`:
  `conv_Up` over pair 4, then `conv_up_up`.
- pair 2, the `Prop` sorted `eq@{0} nat 0 0` and `eq@{1} (tUp 0 1 nat) 0 0`:
  the rule at `s' = Prop` gives `tUp Prop Prop (eq@{0} nat 0 0) =s eq@{1} ..`
  and `conv_up_refl` removes the trivial lift.
- two nodes with no common lower instance (a constrained level, a phantom
  level): both are sources of the JOIN node, the instance that is the
  pointwise sup with every argument lifted where either side lifts it. The
  sort of a block is a sup of level expressions, so the sort at the join is the
  sup of the two sorts; when the two nodes have one sort the two lifts to the
  join are trivial and `conv_up_refl` closes. (Reasoned, not mechanized.)

So no instance to instance rule is needed, and none is added ("only if needed
for now").

Known incompleteness, recorded and not repaired:

- constructors. `cons@{0} nat 0 nil` and `cons@{1} (tUp 0 1 nat) 0 nil` both
  have the type `list@{1} (tUp 0 1 nat)` (the first by `type_Raise` and the
  rule) and are not convertible. Rocq identifies them. No example of the task
  needs it: typing a constructor at the lower instance and matching on it need
  only `type_Raise`, the rule, and iota, which does not read the instance. The
  set model would validate a constructor rule (the value of a constructor does
  not read the instance), so it can be added later without a model change.
- strict covariance (note 117, ruled option B, its own series).

### 118.3 Why the rule is not a reduction step

The coordinating agent's reading was: orient the rule, so that a lift over a
variance block is no longer weak head normal, pairs 3 and 4 disappear, and
`deep_type_ctor_agree` keeps its content. Checked against the tree, this
fails on two counts.

(a) Steps are syntactic (`normal_derivation`, `PCUICDeepNormal.v`: a step
reads booleans and declarations, never a typing derivation) and deterministic,
so the target must be a function. A function exists (raise every irrelevant
level to its sup with the level of `s'`, lift each parameter by `up_at` at its
instantiated type, fire when the block sort at the new instance is `s'`), and
with it a `tInd` node whose irrelevant levels are not saturated must also step
(pair 1 stays derivable through `tUp 1 1`). That much is workable.

(b) The erasure keeps the instance. `erase_annotations`
(`PCUICErasureSimulation.v`) maps `tUp _ _ A` to the erasure of `A` and
`tInd ind u args` to `tInd ind u (map erase_annotations args)`, and the
simulation that the untyped checker rests on is

    erase_step_property (nj_step Γ t u) :=
      (ea t = ea u) + erased_step Σ (erase_context Γ) (ea t) (ea u)

Counterexample: the step `tUp 0 1 (list@{0} nat)` to `list@{1} (tUp 0 1 nat)`
has erasures `list@{0} nat` and `list@{1} nat`. They are not equal, and no
erased step relates them; an erased step that did would have to invent `s'`,
which the erasure has dropped, so it could not be deterministic. Every
orientation moves the instance, so every orientation has this problem.

Options:

- A (taken): the rule is a conversion rule only. Weak head normal forms are
  as today (`dn_whnf_ind`, `dn_whnf_up_ind` keep their text); the agreement
  relation gains one case (118.4); the comparator compares the instances of a
  variance block up to its irrelevant positions and the arguments up to lifts,
  which it does on erased terms already for every other lift rule.
- B: orient the rule. Needs the erasure to forget the irrelevant positions of
  a variance block, so `erase_annotations` takes the environment (it is a
  closed function used by every file of the erasure series, about 15000 lines),
  or `ea t = ea u` is weakened to an equivalence in all of them. Keeps the
  content of `deep_type_ctor_agree`. Changes the erased calculus that the
  untyped checker's completeness is stated on.
- C: no cumulativity for a block that stores nothing at the level in its type
  arguments. Not what was asked.

A is taken because it is the only one that touches no proved theorem of the
erasure series, and the declarative rule, its set model case and the model
lemma are the same under A and B, so B stays reachable.

### 118.4 The change to the content of `DeepTypeCtorInjStatement`

The statement keeps its text. `deep_type_ctor_agree` gains one case. Old text
of the two neighbouring cases, which keep it and stay the only cases for a
block with `ind_variance = None`: see 116.1. New case:

    Inductive under_lift : term -> term -> Type :=
    | under_lift_here X : under_lift X X
    | under_lift_up s s' X : under_lift X (tUp s s' X).

    Inductive args_up_conv (conv : context -> term -> term -> term -> Type)
        (Γ : context) : list term -> list term -> Type :=
    | args_up_nil : args_up_conv conv Γ [] []
    | args_up_cons a a' x y T l l' :
        up_shape a x -> up_shape a' y -> conv Γ x y T ->
        args_up_conv conv Γ l l' -> args_up_conv conv Γ (a :: l) (a' :: l').

    | dtca_Ind_irr i u u' args args' mdecl idecl v A B :
        declared_inductive Σ i mdecl idecl ->
        ind_variance mdecl = Some v ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance_variance (eq_universe Σ) v u u' ->
        args_up_conv (fun Δ x y T => convSpec0 typing Σ Δ x y T) Γ args args' ->
        under_lift (tInd i u args) A ->
        under_lift (tInd i u' args') B ->
        deep_type_ctor_agree Σ Γ A B

Why it is forced: pairs 1, 3 and 4 of 116.1 are weak head normal, typed,
convertible by 118.2, and no old case relates them. Until the case is added the
old content is refutable on any environment with a variance block inhabited at
two instances, so the rule and the case land in one commit or not at all.
`args_up_conv` is the right comparison for the arguments because two
convertible nodes share a join (118.2): each pair of arguments has a common
lift. This is the same move as `dtca_Prod`, which compares by `Chain` since
note 37.

### 118.5 The set model

`conv_up_Ind` is sound by the model lemma of 116.4: lifts are the identity, so
the two argument lists have one interpretation, the two instances give
valuations that agree outside the irrelevant positions, and the block's
interpretation ignores those (`bo_var`, proved for plain blocks; the
environment field and the generic and nested constructions are the open part of
step 3). It is read through one new hypothesis of `Section Sound`.

### 118.6 Phase 2 (note 117) does not change this

The coercion node of note 117 adds a term former and its own rules. It leaves
`conv_up_Ind` as the case where no stored field moves; the model lemma is its
ingredient (`fib_lfp_irr` is already stated for any transitive relation on
valuations, so that a directed relation gives the inclusion). The Template
elaboration keeps one place where "raise then commute" fails, where the
coercion will be inserted.


## 119. What the commutation rule costs downstream: the match on a constructor at another instance, and the acceptance target `typing` (decided, to review, 2026-11-11)

**Needs your eye first.** Note 118 adds ONE conversion rule. This note
records what that rule forces in the rest of the development, found by
reading the code after note 118 was written. Nothing in this note is
implemented. The model side (118.5) is proved, see 119.4.

### 119.1 The rule makes a new redex well typed

With `conv_up_Ind`, `type_Raise` and `type_Conv`, a constructor node
at the lower instance is typed at the higher instance of its block:

    tConstruct list cons [0] [nat; x; l] : tInd list [0] [nat]
                                         : tUp 0 1 (tInd list [0] [nat])     (type_Raise)
                                         : tInd list [1] [tUp 0 1 nat]       (conv_up_Ind)

So `tCase` at `puinst = [1]`, `pparams = [tUp 0 1 nat]` over this
scrutinee is well typed. This is one of the tests the task lists as
accepted (a match on a scrutinee built at the lower instance).

Today this redex is stuck, for two separate reasons:

* `dn_iota` (`Conversion/PCUICDeepNormal.v`) fires only when
  `normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true`.
* `conv_iota_rel` (`PCUICCumulativitySpec.v`) has the premise
  `cmp_universe_instance (eq_universe Σ) u p.(puinst)`, and its
  soundness lemma `iota_reduct_typing_checked_instance` also asks
  `cstr_node_type ind md cd p.(puinst) args = tInd ind p.(puinst) (p.(pparams) ++ p.(pindices))`,
  a SYNTACTIC equation which fails when the node holds `nat` and the
  predicate holds `tUp 0 1 nat`.

A stuck well typed closed match would falsify the normalization
assumption on the fragment, so the rule of note 118 cannot land
without relaxing both. The same holds for `tProj` on a primitive
record with a variance.

### 119.2 The statement the relaxation needs (syntactic irrelevance of fields)

Old text of the two premises:

    cmp_universe_instance (eq_universe Σ) u p.(puinst)                                   (conv_iota_rel)
    normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true            (dn_iota)

Planned text, for a block with `ind_variance = Some v` only (a block
with `None` keeps the old text):

    cmp_universe_instance_variance (eq_universe Σ) v u p.(puinst)                        (conv_iota_rel)
    the same comparison on normal instances, skipping the positions `Irrelevant` in v    (dn_iota)

`conv_iota_rel` takes the walk of the arguments at the predicate's
instance as a PREMISE (`ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind mdecl cdecl p.(puinst)))`),
so the declarative rule itself needs no new idea, and its model case
is immediate (`ctor_val` does not read the instance). The cost is in
the soundness of the step (`reduction_comparison_sound`), which must
PRODUCE that walk from the typing of the redex. Today it does so by
`constructor_telescope_at_compared_instance` (equal instances). The
relaxed version is:

    Field retyping. Let the block of `ind` have variance v, let u, u'
    agree outside the positions Irrelevant in v, let `pars`, `pars'`
    be parameter lists typed at u and at u' with `All2 up_shape pars pars'`
    after conversion. If `ctx_inst typing Γ (pars ++ fields) (cstr_telescope .. u)`
    then `ctx_inst typing Γ (pars' ++ fields) (cstr_telescope .. u')`.

For one field of type `F` this reads: `a : F[u, pars]` implies
`a : F[u', pars']`. It is proved field by field from the declaration
side check `irr_free irr own F`, by showing that `F[u', pars']` is
reached from `F[u, pars]` by a lift (so that `type_Raise` and
`type_Conv` give the typing):

* `F` closed and free of the level: the two types are equal.
* `F` a parameter of sort `Type@{i}`, i irrelevant: `pars'` holds
  `tUp s s' A` where `pars` holds `A`: `type_Raise`.
* `F` an own occurrence `I@{abstract} params ..`: `conv_up_Ind` itself
  after `type_Raise`.
* `F = tProd na sA A B`: by `conv_up_Prod` when only the codomain
  moves. When the DOMAIN moves (`A -> A` with `A` a lifted parameter)
  the two types are `nat -> nat` and `tUp 0 1 nat -> tUp 0 1 nat`,
  related by `conv_up_dom`; the annotation `sA` of the node moves too.
* in general: a binary relation on types indexed by the derivation of
  `F`, closed under the formers; this is the syntactic twin of the
  parametricity lemma `irr_parametric` of `ModelSound.v` and has the
  same case list.

The lemma is not proved. It is the main open piece of steps 4 and 5.
Unknown until tried: whether every former has the commutation rule
the lemma needs (in particular `tCase`, `tFix`, `tProj` nodes inside
a field type do not commute with a lift today; a field whose type is
such a node at a moving parameter would be a counterexample, and then
`irr_free` must reject that field or the level becomes Invariant).

### 119.3 The indivisible unit

The following must land in ONE commit, because each alone leaves
either an open assumption false or a proof broken:

1. `conv_up_Ind` in `convSpec0` with its case in both induction
   principles and in the size function (about 30 files have one case
   per conversion rule; the rule has typing premises only, so most
   cases are one line).
2. the case `dtca_Ind_irr` of `deep_type_ctor_agree` (note 118.4),
   and a new branch in every proof that destructs it
   (`PCUICConstructorObserver.v`, `PCUICNormalAppInjectivity.v`,
   `PCUICComputationalNormalSound.v` at iota, projection and fixpoint,
   `PCUICNormalFixCongruenceComplete.v`, `PCUICNormalStructuralComplete.v`,
   `PCUICNormalContextComplete.v`).
3. the relaxed `conv_iota_rel` and `dn_iota` of 119.2, with field
   retyping.
4. the set model cases: `up_ind_sem` (proved, 119.4) wired through
   one new hypothesis of `Section Sound`, discharged by `em_var` and
   `rm_var`; and at the arities stage of a recursive block the family
   under construction must be invariant under the irrelevant levels,
   which needs the bound of `Section BlockIrr` moved into the family
   (its hypothesis `hsmall` is today proved from soundness at the
   least fixed point, which would become circular).
5. comparator, checker and Template comparison (116.6 as amended by
   118.3 option A).

### 119.4 What is proved of this today

`setmodel/theories/ModelSound.v`, additive, no statement of the
specification changed:

* `irr_agree_cmp_variance`: two instances related by
  `cmp_universe_instance_variance (eq_universe Σ) vr` give valuations
  that agree outside the irrelevant positions.
* `up_ind_sem`: under the hypothesis which `em_var` provides, the two
  sides of `conv_up_Ind` denote the same set, and the left side is in
  the sort. So the rule of note 118 is valid in the set model.

### 119.5 The acceptance target, measured (2026-11-11)

Target (user, relayed): the checker accepts the inductive declaration
`typing` of `pcuic/theories/PCUICTyping.v` with its dependency
closure. Measured with the extracted checker of `pipeline/`
(`checker.exe --prop --rocq --bisect`) on environments quoted by
`MetaRocq Quote Recursively` and printed by `ExportJsonEnv.print_env`:

* the closure has 2733 declarations and 152 inductive blocks, 14 of
  them with a variance (`sigma`, `sig`, `DefaultRelation`, `PExpr`,
  `VarMap.t`, `Pol`, `Params`, `sigT`, `option`, `ex`, `list`, `eq`,
  `prod` Irrelevant; `RingMicromega.Formula` Invariant). No block is
  Covariant, so note 117 is not needed for this target as far as the
  declarations go.
* the earliest 300 declarations are ACCEPTED today.
* the first rejection is declaration 301,
  `MetaRocq.Common.Universes.LevelExprSet.Raw.Ok`, and the cause is
  isolated by variants: `fun s : LevelExprSet.Raw.t => LevelExprSet.Raw.isok s`
  is rejected, the same body with `s : list LevelExpr.t` is accepted.
  `Raw.t` is `list@{max(Set,u0)} elt` with `elt : Type@{u0}` the sort
  of a functor argument, and `isok` takes `list@{Set} (prod Level.t nat)`.
  Two instances of the Irrelevant block `list` with no lift at the
  root: class (i), derivable by the commutation rule read right to
  left followed by `type_Lower`.
* a minimal second case: with `p7 (A : Type) (x : A) : x = x`, the
  declaration `p7 bool true : true = true` is rejected; `eq@{u}` at
  the lifted `bool` against `eq@{Set} bool`: class (i), pair 2 of
  116.1 (rule at `s' = Prop`, then `conv_up_refl`).

Not measured: everything after declaration 301 (the first failure
hides the rest; the export of more than about 1000 declarations in
one piece runs out of memory at 48 GB, so the gate test for this
target needs the extracted exporter or a chunked export). No
rejection of class (ii) instance to instance, (iii) strict
covariance, or (iv) unrelated, has been seen so far.

## 120. Field retyping: what the proof needs, and a restricted grammar of field types as the fallback (decided, to review, 2026-11-11)

Status: analysis only, nothing implemented. Written before any
attempt at the lemma of 119.2, because it decides the size of the
fragment.

### 120.1 No counterexample found; why the general lemma is large

`irr_free` (`PCUICAst.v`) reads sort nodes and instances and skips
annotations. So in a field type the irrelevant level `i` can only
enter through (a) a parameter whose own type mentions `i`, (b) an own
occurrence of the block, (c) an annotation sort. Every other use of
such a parameter `A : Type@{i}` at a fixed sort must go through a
lift `tUp i k A` (otherwise a sort node with `i` would be needed), and
two such lifts at the two instances are related by `conv_up_up`
(`tUp 1 k (tUp 0 1 nat)` and `tUp 0 k nat`). I tried the shapes named
by the coordinator:

* a `tCase` with branches `tUp i k A`: the motive is a sort node, so
  it is at a fixed level `k`; the two instances are convertible by
  congruence and `conv_up_up`. Not a counterexample.
* a `tLambda` whose DOMAIN is the moving parameter, inside an argument
  of a constant, `P (tUp i k A) (fun x : A => x)`: the two instances
  hold `fun x : nat => x` and `fun x : tUp 0 1 nat => x`, which no
  congruence relates (the domains are not convertible); they are
  equal only through function eta at the common type. Open: whether
  the eta rule of `convSpec0` closes it.

So the lemma is true in the model in general (it is `irr_parametric`),
and I found no field accepted by `irr_free` for which it fails
syntactically. But its proof in general is a binary relation over
ALL typing rules ("the two instances of a term are convertible at the
lifted type"), with a context version (a hypothesis of type `A`
replaced by one of type `tUp s s' A`, which the context conversion
lemmas do not cover), i.e. a development of the size of
`PCUICContextConversionTyp.v` plus `PCUICInstTyp.v`.

### 120.2 Decision: prove it on a grammar of field types, and make the check reject the rest

Old text (Stage A, per constructor):

    irr_free_let_bodies irr params && irr_free_context irr own c.(cstr_args)
      && forallb (irr_free irr own) c.(cstr_indices)

New text (planned): the same, and each argument type must be in the
grammar `F`, where "moving" means a parameter whose type mentions an
irrelevant level, or an earlier argument whose type is moving:

    F ::= tProd na _ _ F F
        | tSort s                      (s free of the irrelevant levels)
        | a moving parameter, applied to arguments that are variables
        | an own occurrence of the block at its parameters
        | any term in which no moving variable occurs

Retyping is then direct: `conv_up_Prod` and `conv_up_dom` for the
first line, `type_Raise` for a parameter, `conv_upA_beta` for an
applied family parameter, `conv_up_Ind` for an own occurrence, and
equality for the last line. A field outside `F` makes the level
Invariant for the quoter and rejected for the checker; nothing is
shrunk silently, and the grammar can grow with the proof.

Checked by reading (not by a run): the 14 variance blocks of the
closure of `typing` (119.5) stay inside `F`: `list`, `option`, `prod`,
`VarMap.t`, `Pol`, `PExpr` store parameters and own occurrences;
`sigT`, `sig`, `ex`, `sigma` store `x : A` and `P x` with `P` a family
parameter applied to a variable; `eq`, `DefaultRelation`, `Params`
have no argument at a moving type. To be confirmed by running the new
check on the quoted closure before it is committed.

### 120.3 The request on `dtca_Ind_irr` (two lifts)

When both sides are under a lift, `A = tUp s1 s' X` and
`B = tUp s2 s'' Y`: the statement `DeepTypeCtorInjStatement` gives
both typed at sorts and convertible at one `tSort S`, and
`A : tSort s'`, `B : tSort s''` are their principal types, so `s'`
and `s''` are related by `Chain` to `S` through unicity of typing up
to `Chain`. The case will carry it explicitly, so that no user has to
rederive it: add the premise `eq_sort Σ s' s''` to a constructor
`under_lift_both`, replacing the two independent `under_lift`
premises of 118.4 by one relation

    lift_pair X Y A B ::= (A = X, B = Y, same sort)
                        | (A = tUp sX s' X, B = Y, ind_sort@[u'] = s')
                        | (A = X, B = tUp sY s' Y, ind_sort@[u] = s')
                        | (A = tUp sX s' X, B = tUp sY s'' Y, eq_sort Σ s' s'')

This is a change to the text planned in 118.4 only; nothing of it is
in the tree.

## 121. The series for the commutation rule: S1 (rule and model) then S2 (injectivity case, constructors, normal forms); what S2 needs (decided, to review, 2026-11-12)

Note 119.3 called the rule, the new case of `deep_type_ctor_agree`, the relaxed
iota and the comparator one indivisible unit. It is split here into a series on
this branch, each commit green, **not mergeable in between**.

**S1** (rule and model): `up_shape` and `conv_up_Ind` (text of note 118.1) as the
last constructor of `convSpec0`, its case in both induction principles, in the
size, in `typing_convSpec0_ind`, in every induction over the rules (pcuic
`Typing/*`, `Conversion/PCUICOnFreeVarsSpec.v`, setmodel
`NestedInductiveRenamingTyping.v`), and its case in `model_sound`, read through
ONE new hypothesis `hvar` of `Section Sound` of `ModelSound.v` (the text of
`em_var` unboxed). `hvar` is discharged by `em_var`, `rm_var` at the
environment models. At the stage environment in which a block's constructors
are typed (`arities_rec_sound_source`) the block itself declares no variance
(note 122), so the rule cannot fire on it there and the case is closed by the
induction hypothesis on the older declarations. No root gains a hypothesis:
the check is the Print Assumptions comparison.

**With S1 alone the open assumption `DeepTypeCtorInjStatement` is false** on
environments with a variance block: `tUp 0 1 (list@{0} nat)` and
`list@{1} (tUp 0 1 nat)` are two whnf types, convertible by the new rule, and no
case of `deep_type_ctor_agree` relates them. S1 must never be merged without
S2. Blocks with `ind_variance = None` are untouched by S1.

**S2**, what was found while starting it (the start is parked as a patch, it is
not in the tree):

1. *The case.* `dtca_Ind_irr` with `lift_pair` (note 120.3) compiles, and the
   inversion lemmas `deep_ind_agreement_left`, `type_ctor_inj_ind_left`,
   `type_ctor_inj_ind_injective` then conclude a SUM (old conclusion, or the
   variance conclusion). 44 call sites in 21 files consume them (8 files of
   `pcuic/theories/Conversion`, 13 of safechecker).
2. *The argument relation must be an equivalence.* `PCUICChainCollapse.v`
   (`lagree`) composes agreements, and `args_up_conv` (one conversion with a
   lift allowed on each side) is not transitive. Planned text: replace it in
   `dtca_Ind_irr` by `All2 (uchain Σ Γ)`, where `uchain` is the equivalence
   closure of "convertible at some type" and `up_shape` in both directions.
   This changes the planned text of 118.4 and 120.3 only, nothing landed.
3. *The constructor rule is needed*, contrary to 118.2. Evidence, internal
   rather than from an example: `converted_constructor_results` and
   `typed_constructor_inductive_instances`
   (`Conversion/PCUICNormalValueInjectivity.v`) derive from type injectivity
   that two convertible constructors, or a constructor and its stored type,
   have EQUAL instances; with the new case they only agree up to irrelevant
   positions, so `cons@{0} nat 0 nil` and `cons@{1} (tUp 0 1 nat) 0 nil` are two
   normal values at one type that nothing identifies and nothing separates.
   The comparator's completeness for constructors would then need a new
   assumption. The rule `conv_Construct_irr` of 116.3 removes the gap (sound in
   the model: `ctor_val` does not read the instance). The user's "only if
   needed" is met by this, to be confirmed by the user.
4. *Normal forms.* A form is the output of a typed derivation, and the form of
   a node of a variance block must be canonical: instance erased at irrelevant
   positions, arguments with a head lift stripped, the same form for the bare
   node and for the node under its stuck lift (the judgment carries the sort).
   "Equal forms imply equal sorts" then fails for these nodes and its users
   must take the sort from the judgment.
5. *Comparator soundness needs a common instance.* Two nodes with equal
   canonical forms are joined through the node at the pointwise supremum of the
   irrelevant positions, and that instance must satisfy the block's
   constraints. Fine for the 14 blocks of the acceptance target (no constraint
   on an irrelevant level); open for a cumulative block with a constraint
   between an irrelevant level and another one. Candidate restriction: the
   check refuses `Irrelevant` at a level that occurs in the block's
   constraints.
6. *Field retyping* (note 120) for the relaxed iota and projections.

Order inside S2: 2 and 3 as text, then the case with all users, then forms,
then iota.

## 122. A block is not cumulative inside its own declaration: `arities_decl` declares no variance (decided, to review, 2026-11-12)

**Decided by the agent, to review.** A change to a definition of `common`.

Old text (`common/theories/Environment.v`, `arities_decl`):

```coq
       ind_universes := mdecl.(ind_universes);
       ind_variance := mdecl.(ind_variance) |}.
```

New text:

```coq
       ind_universes := mdecl.(ind_universes);
       ind_variance := None |}.
```

`arities_decl mdecl` is the copy of a block, without constructors, in whose
environment the constructors of `mdecl` are typed (`on_constructor`). With the
old text the commutation rule `conv_up_Ind` of note 118 could fire on the
block's own type while its constructors were being typed.

**Why.** The set model proves soundness at a stage environment for a
*candidate family* `X` standing for the block (`arities_rec_sound_source`). If
the rule can fire on the block there, soundness needs the fibres of `X`
unchanged when an irrelevant level moves. That holds for the least fixed point
(`fib_lfp_irr`), for the trivial family and for a family inside the fixed
point induction, and I wired it that way first (patch kept at
`/tmp/claude-1004/r77/wip_s1_hxv.patch`). It is NOT available where the nested
positivity development re-derives constructor typing at an arbitrary invariant
family below the fixed point of a *container* that has a variance, such as
`list` (`supported_uniform_specialization_exact` in
`ModelNestedSupportedSlices.v`, through the callback `local` of
`invariant_region_exact`). Restricting those results to containers without a
variance would have weakened roots, so that route was abandoned.

**What it means.** Inside its own declaration a block is used at its abstract
instance only (already forced by `own_occurrence` in the irrelevance check of
note 116.2), so nothing typable is lost in the fragment the checker accepts.
This is also Rocq's order: the variance of a block is established after its
constructors are typed. Blocks with `ind_variance = None` are unchanged.

**Statements that changed with it.**

- `pcuic/theories/PCUICAst.v`, `pcuic_inductive_variance_ok_arities`: old
  `pcuic_inductive_variance_ok kn (arities_decl mdecl) = variance_universes_ok mdecl`,
  new `pcuic_inductive_variance_ok kn (arities_decl mdecl) = true`.
  `inductive_variance_ok_arities_decl` keeps its statement.
- `pcuic/theories/Typing/PCUICCompletion.v`, `completes_inductive` gains a last
  component (it had none about the variance before this branch):
  `forall v, md.(ind_variance) = Some v -> md'.(ind_variance) = Some v`.
- `safechecker/theories/template-typechecker/TemplateStaged.v`: new
  `signature_no_variance s` (the signature with `signature_variance := None`);
  `trans_arities_signature d`: old
  `trans_mutual_signature (arities_decl d) = trans_mutual_signature d`, new
  `trans_mutual_signature (arities_decl d) = signature_no_variance (trans_mutual_signature d)`;
  `stage_arities raw kn signature`: old
  `(kn, template_pending signature) :: stage_completed raw`, new
  `(kn, template_pending (signature_no_variance signature)) :: stage_completed raw`;
  `staged_translate_pending` and `staged_translation_arities` follow. The
  completed block still gets its variance from the signature passed to the
  finishing function (`direct_finished_block`), so no declared variance is lost.

**Alternative for the reviewer.** Keep the variance at the stage and carry the
invariance of the candidate family through the nested positivity development
(a stronger notion of invariant family in `ModelNestedInvariantFixedPoint.v`
and its clients).

## 123. S2 after S1: what was established by reasoning, and the order of the work (decided, to review, 2026-11-12)

**Decided by the agent, to review.** Nothing here is mechanized except the two
lemmas named in the last paragraph. State of the branch: S1 is committed and
gated (rule, model, note 122); S2 is not started in the tree. With S1 alone
`DeepTypeCtorInjStatement` is false on an environment with a variance block,
so the branch must not be merged before S2.

**1. The commutation rule alone is enough; the ruling "commutation only" need
not be reversed.** Two nodes `I@{u} args` and `I@{u'} args'` that the model
identifies at a common sort are both images of a common lower node: strip the
head lift of every argument that has one, and put at each irrelevant position
the least level above the principal levels of the stripped arguments and the
lower bounds of the block's constraints. That instance satisfies the
constraints because the pointwise lower of two satisfying instances that
agree elsewhere does. The conversion then follows from the rule used twice
(`conv_Ind_irr_common`), with `conv_Ind` and `conv_up_up` when an argument is
lifted in two stages. Proving the existence of the lower instance in general
is heavy. Candidate simplification for phase 1 (not applied): refuse
`Irrelevant` at a level that occurs in the block's constraints, so that the
lower instance is read off the arguments. The 13 irrelevant blocks of the
closure of `typing` come from the quoter and have no constraints.

**2. Field retyping is a congruence of `Chain`.** `type_Raise` and
`type_Lower` do not change the term, so retyping the fields of
`c@{u} pars fields` at `(u', pars')` needs, for each field type `T` in the
grammar of note 120.2, that `T` at `(u, pars)` and at `(u', pars')` are
related by `Chain`. Parameter: by hypothesis. No moving variable: congruence
of universe instances (`PCUICUnivInstanceCongr.v`), since an `irr_free` type
does not mention the irrelevant levels. Product: `conv_up_Prod`,
`conv_up_dom`. Own occurrence: `Chain` related arguments give convertible
nodes at a common sort, through `chain_collapse` (lift cores) and point 1.

**3. Normal forms.** Forms are compared by `normal_form_eqb` modulo the
constraints. For a block with a variance the form of a type node must be
canonical: irrelevant instance positions masked, the head `nfUp` or `nfUpA`
of each argument form stripped, and a stuck lift over the node given the form
of the node (the judgment carries the sort). Soundness of equal forms is
point 1. Constructor forms need the same masking, and then the constructor
rule of note 116.3 (note 121, point 3). 77 files mention `normal_instance`;
each executable checker computes forms and proves them sound and complete, so
this is the bulk of S2.

**Order.** (a) point 1 for blocks without constraints on irrelevant levels,
as a lemma from stripped arguments; (b) point 2; (c) `dtca_Ind_irr` with the
relation of note 120.3 and an equivalence on arguments, with its inversion
lemmas (patch kept at `/tmp/claude-1004/r77/wip_dtca_case.patch`); (d) the
canonical forms in `PCUICDeepNormal.v` and the twin certificate, then
determinism, soundness and completeness; (e) relaxed iota and projection;
(f) checkers, Template comparison, elaboration by lift; (g) tests and the
acceptance target.

**Mechanized so far for S2** (`pcuic/theories/Conversion/PCUICIndCommutation.v`):
`conv_Ind_irr_sort` (two nodes whose sorts agree, one carrying the arguments
of the other under lifts, are convertible; this is the case measured on
`p7 bool true` in note 119.5) and `conv_Ind_irr_common` (two images of one
lower node are convertible).

**Correction to note 121, point 3 (2026-11-12).** The evidence given there
for the constructor rule was wrong as stated. Without a constructor rule no
lemma of the tree becomes false: `converted_constructor_instances` stays true
(no rule relates `cons@{0} nat 0 nil` and `cons@{1} (tUp 0 1 nat) 0 nil`),
and constructor forms that keep their instance stay sound and complete. What
does become false, with S1 and independently of any constructor rule, is
`typed_constructor_inductive_instances`
(`Conversion/PCUICNormalValueInjectivity.v`): `cons@{0} nat 0 nil` has the type
`list@{1} (tUp 0 1 nat)` by `type_Raise` and `conv_up_Ind`, with instances
`[0]` and `[1]`. That is the iota question of note 119, to be repaired by the
relaxed instance premise. The real case for the constructor rule is a Rocq
one, reasoned and not yet measured: a monomorphic lemma over a template
polymorphic type, such as `app_nil_r : forall A (l : list A), l ++ [] = l`,
used at `nat` gives `nil@{g} (tUp 0 g nat)` where the user's statement has
`nil@{Set} nat`, and the two must be convertible at `list@{g} (tUp 0 g nat)`.
The coordinating agent allows the rule on real evidence, under the user's
"only if needed for now"; it is to be added when a declaration of the closure
of `typing` is measured to need it, with the two terms written out.

## 124. No restriction on the constraints of a cumulative block: the common instance is the JOIN (decided, to review, 2026-11-12)

**Decided by the agent, to review. It does not take a decision of the
coordinating agent (not a user ruling).** The coordinating agent decided to
take the simplification of note 123.1 (refuse `Irrelevant` at a level that
occurs in the block's constraints), on condition that none of the 13
irrelevant blocks of the closure of `typing` is lost.

**Measured** (`/tmp/claude-1004/r77/pt/Q10.v`): 13 of the 14 variance blocks
of the closure have no constraint. One would be lost:
`Corelib.Classes.SetoidTactics.DefaultRelation`, variance `[Irrelevant]`, one
level, constraint `lvar 0 <= Corelib.Relations.Relation_Definitions.21`. So
the condition fails and the simplification is not taken.

**No check is needed at all.** Note 123.1 looked for a common LOWER instance
of two nodes `tInd i u args` and `tInd i u' args'`, and a lower instance can
violate a lower bound. Take the common UPPER instance instead: `u ⊔ u'`,
the pointwise supremum at the irrelevant positions (the two agree elsewhere),
with each argument raised by a lift. Reasoned, not yet mechanized:

- consistency: a universe expression is a supremum of `level + n`, and that
  commutes with the pointwise maximum of two valuations. So for a constraint
  `l <= r` (or `l = r`) valid at `u` and at `u'`, the value of `l` at
  `u ⊔ u'` is the maximum of its two values, and the same for `r`; the
  constraint holds. Any constraint set is preserved, including lower bounds
  and equations;
- arguments: raising is always typable (`type_Up` on a type argument,
  `tUpA` on a family, `type_Raise` on a term), whereas lowering needs the
  stripped argument typed at the lower sort;
- the two nodes are then related through the join `J`: `tUp s s' A =s J` and
  `tUp t s' B =s J` by `conv_up_Ind`, so `A` and `B` are related by `Chain`
  (`chain_raise`, then `chain_lower`), and convertible when their sorts are
  equal (`conv_up_refl`, as in pair 2 of 116.1).

`variance_universes_ok` and `template_variance_universes_ok` keep their text.
A first version of this note restricted lower bounds and equations on
irrelevant levels (definition `irr_lower_free`); it was withdrawn before any
build, the join making it unnecessary.

**Next step:** the join lemma in `Conversion/PCUICIndCommutation.v`
(`consistent_instance_ext` of the pointwise supremum of two consistent
instances that agree outside the irrelevant positions; the raised argument
list and its `ctx_inst`), replacing the lower instance of note 123 order
item (a).

## 125. Raising the arguments of a node to the join: what is proved, and what the parameters must allow (open, 2026-11-12)

**State.** Proved (`pcuic/theories/Conversion/PCUICIndCommutation.v`): the
join of two consistent instances is consistent for any constraint set
(`consistent_instance_ext_join`), each instance is related to the join by
the variance (`cmp_variance_join_l`, `cmp_variance_join_r`), sorts grow to
the join (`leq_sort_join_l`, `leq_sort_join_r`), and two nodes whose
arguments both lift to one argument list typed at the join are equal once
lifted to the sort of the join node (`conv_Ind_irr_join`).

**What is missing** is the argument list at the join. Given `tInd i u args`
typed, the list `argsJ` with `All2 up_shape args argsJ` typed at
`ind_telescope mdecl idecl (join_instance u u')` has to be built, parameter
by parameter. For a parameter of type `T`:

- `T` a sort: the argument becomes `tUp s sJ a` (`type_Up`);
- `T` an arity: `tUpA T sJ a` (`type_UpA`);
- otherwise the argument is kept, and its type must move:
  `T@[u] σ` to `T@[uJ] σJ` by a `Chain` (`type_Raise`, then conversion).
  This holds for a product (`conv_up_Prod`, `conv_up_dom`), for a node of a
  cumulative block (`conv_up_Ind`), for a transparent constant whose body
  moves (delta), and for a type with no moving variable and no irrelevant
  level.

**It does not hold for an arbitrary parameter type.** Example:
`Axiom F@{i} : Type@{i} -> Type@{i}` and a block
`I@{i} (A : Type@{i}) (y : F@{i} A)` with `i` irrelevant (the check
`irrelevant_variance_ok` reads constructor arguments, indices and let bodies
of parameters, not parameter types). `F@{0} nat` and `F@{1} (tUp 0 1 nat)`
are related by no rule. This is not unsound: no rule equates the two nodes
either, and the canonical forms of note 121 must then not equate them.

**Options.**

1. A declaration check: each parameter type lies in the grammar above
   (sort, arity, product, cumulative block node, transparent constant with a
   body in the grammar, no moving variable). Needed for the closure of
   `typing`: `DefaultRelation (A : Type) (R : relation A)` needs the delta
   case. A level whose parameters fall outside is not irrelevant.
2. The general statement restricted to nodes that are typed at both
   instances with the same stripped arguments, by inversion of `Chain` on
   the parameter types (unicity of typing up to `Chain` gives the relation
   between the two types of an unchanged argument; what is needed is its
   extension to the join). Research size.
3. The comparison computes the join node and checks its arguments (the
   checker can; the pure comparison of normal forms cannot).

**Not decided.** The coordinating agent's decision 3 (grammar as a check only
if the general proof fails, then list which of the 14 blocks pass) points to
option 1 with a measured list. Next step: print the parameter telescopes of
the 14 blocks and fix the grammar on them.

### 125.1 Measured parameter telescopes, and the direction taken (decided, to review, 2026-11-12)

Measured (probe `Q11.v` on the quoted closure of `typing`, Template side, so
without lifts). The parameters of the 14 blocks with a variance are:

    sigma  (A : Type@{0}) (B : A -> Type@{0})        sig   (A : Type@{0}) (P : A -> Prop)
    sigT   (A : Type@{0}) (P : A -> Type@{1})        ex    (A : Type@{0}) (P : A -> Prop)
    prod   (A : Type@{0}) (B : Type@{1})             eq    (A : Type@{0}) (x : A)
    list, option, PExpr, Pol, VarMap.t, Formula : one parameter of type Type@{0}
    Params (A : Type@{0}) (from : A) (arity : nat)
    DefaultRelation (A : Type@{0}) (R : relation A)

No parameter is a let. Every parameter type is a sort, an arity over a
variable, a variable, a closed type, or (one case) the monomorphic constant
`relation` applied to the type parameter.

Observation that removes the need for delta (reasoned from the typing rules,
not measured on an elaborated term). In the annotated syntax a type
variable `A : Type@{i}` can be passed to a consumer expecting another sort only
through a lift: the parameter of `DefaultRelation` is `relation (tUp i g A)`
with `g` the global level of `relation`, which is where the measured constraint
`i <= g` of note 124 comes from. A consumer at the sort `Type@{i}` itself would
have to mention `i` in an instance or a sort node, which `irr_free` refuses.
And for such an occurrence the move to another instance is a CONVERSION, by
`conv_up_up`:

    tUp i' g (tUp i i' a)  =s  tUp i g a.

So raising the parameters to the join and retyping the fields (note 120) are
ONE lemma, on one grammar of telescope entries, "movable" entries:

1. a sort `Type@{l}`; the argument moves by `tUp`;
2. an arity over stable or variable domains ending in a sort; the argument
   moves by `tUpA`, after its domain is moved by `type_Raise` and `conv_up_dom`;
3. a moving type variable applied to variables (`A`, `P x`); the argument is
   kept and retyped by `type_Raise` (with `conv_upA_beta` for `P x`);
4. a STABLE type: every moving variable occurs only as `tUp s g x` with `g`
   free of irrelevant levels, and no irrelevant level occurs anywhere else,
   annotations included; its two instances are convertible, by
   `typing_subst_congr_list` (`PCUICSubstCongr.v`) applied to the type
   abstracted over its lifted occurrences, and `typing_univ_instance_congr`
   (`PCUICUnivInstanceCongr.v`); the argument is kept;
5. for fields only: an own occurrence at its parameters, and a product of
   movable types.

Decision: the declaration check for `Irrelevant` (pcuic and Template twin)
will require the parameters and the constructor arguments to be movable, in
addition to `irr_free`. Old text: `irrelevant_variance_ok_body` as in note
116.2. New text: not written yet; it is written with the lemma, so that the
check is exactly what the proof uses. By the measurement above all 13
irrelevant blocks of the closure have movable parameters; their constructor
arguments are still to be measured on the PCUIC side (the Template side does
not show the lifts). Not implemented. The counterexample of this note
(`y : F@{i} A`) is refused by `irr_free` already, since the instance of `F`
mentions `i`; with a monomorphic axiom `F` the parameter is `F (tUp i g A)`,
which is stable. I found no parameter type that is `irr_free`, well typed and
not movable except through a term former that computes on the moving variable
below a binder (a match or a fixpoint on a value of type `A`), which is the
open case of note 120.1.

## 126. Movable telescopes: the commutation rule fires only for a block whose arguments can be raised (decided, to review, 2026-11-12)

User ruling on this note, verbatim (2026-11-12): "126 should be extended to arity". The ruling asks for an extension (arity entries, a product chain ending in a sort, become movable); it does not approve the rest of the note, which stays to review. The extension is recorded in its own note once implemented.

**Amends 125.1.** Note 125.1 planned to make movability of the parameters a
part of the Irrelevant declaration check. It is a premise of the rule instead.

**Why a condition is needed at all.** `conv_up_Ind` relates a node to a node at
a larger instance. Two nodes `I@{u} args` and `I@{u'} args'` neither of which
is above the other are related only through a third node above both, at the
join of the instances (note 124), and that node exists only if the arguments
can be RAISED: retyped along the telescope at the join. For an arbitrary
telescope they cannot (an entry whose type mentions a moving level under a
constant is not reached by any lift), and then the classes of convertible nodes
are zigzags with no canonical representative, so `DeepTypeCtorInjStatement`
has no usable case for them.

**Definition** (`PCUICCumulativitySpec.v`, next to `up_shape`).

```
Definition entry_movable (k : nat) (ty : term) : bool :=
  match ty with
  | tSort _ => true
  | tRel j => j <? k
  | _ => closedn 0 ty && closedu 0 ty
  end.

Fixpoint movable_tel (k : nat) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => entry_movable k d.(decl_type)
    | Some _ => false
    end && movable_tel (S k) tel
  end.

Definition ind_movable mdecl idecl : bool :=
  movable_tel 0 (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))).
```

An entry is a sort, an earlier variable, or a type with no variable and no
universe variable; no let entry.

**Rule, old text** (note 118.1): premises `wf_local`, `declared_inductive`,
`ind_variance = Some v`, the two `consistent_instance_ext`,
`cmp_universe_instance_variance (eq_universe Σ) v u u'`, the two `ctx_inst`,
`All2 up_shape args args'`, `wf_sort s'`, `leq_sort ind_sort@[u] s'`,
`eq_sort ind_sort@[u'] s'`.

**Rule, new text:** the same with one more premise, after the variance:

```
    mdecl.(ind_variance) = Some v ->
    ind_movable mdecl idecl = true ->
```

The rule is strictly weaker than the gated S1 rule, so its set model case is
unchanged (the premise is not used). A block with `ind_variance = None`
behaves as before; a block with a variance and a telescope that is not movable
is accepted at declaration and behaves as an invariant block in conversion.

**Lemma** (`Conversion/PCUICIndMovable.v`): `movable_ctx_inst`, and for a
declared block `raise_args_ind`: arguments typed along the telescope at `u`
are raised to `raise_args u uJ tel args` typed along the telescope at the join
`uJ`; the raised argument of a sort entry `l` is `tUp l@[u] l@[uJ] a`, every
other argument is the same term, retyped by `type_Raise` (a lift of a type
does not change its terms).

**Rejected alternatives.**
- Declaration check (125.1): it rejects at declaration every block of the
  acceptance target outside the classes (`DefaultRelation`, whose parameter
  `R : relation A` mentions the moving level under a constant; `sigma` and
  `sigT` until an arity class exists), and it needs a Template twin with its
  readback. As a premise nothing is rejected and no twin is needed.
- No condition: `DeepTypeCtorInjStatement` is then false or unusable on the
  blocks that are not movable (above).

**Known limits, measured on the target's 14 variance blocks.** Movable today:
`list`, `option`, `prod`, `eq`, `PExpr`, `Pol`, `VarMap.t`, `Formula`,
`Params`. Not movable today: `sigma`, `sigT` (second parameter is an arity
`A -> Type`), `sig`, `ex` (`P : A -> Prop`: the entry type is a product whose
domain is a variable), `DefaultRelation`. They get no commutation until the
classes are extended (arity entry: the argument gains `tUpA`; stable entry);
an extension changes the three definitions and the lemma, not the rule.

## 127. Arity entries are movable; canonical forms of a cumulative node (decided, to review, 2026-11-12)

Follows the user ruling recorded at the head of note 126 ("126 should be
extended to arity"). Status: the definitions, the typing lemmas and BOTH
soundness proofs (certified, `PCUICNormalSound.v`; computational,
`PCUICComputationalNormalComparison.v`) compile. Completeness and the
injectivity case (`dtca_Ind_irr`) are not done; the tree is not green and
nothing of this note is committed yet.

### 127.1 Movable entries (extends 126)

Old text (note 126):

    entry_movable k ty := match ty with
      | tSort _ => true | tRel j => j <? k
      | _ => closedn 0 ty && closedu 0 ty end
    movable_tel k tel   (* false on a let entry *)
    ind_movable mdecl idecl := movable_tel 0 (List.rev (ind_params ,,, ind_indices))

New text (`PCUICCumulativitySpec.v`); `pre` is the list of the declared
types of the earlier entries, most recent first:

    entry_movable pre ty := match ty with
      | tSort _ => true
      | tRel j => match nth_error pre j with Some (tSort _) => true | _ => false end
      | tProd _ sA sB (tRel j) (tSort l) =>
          match nth_error pre j with
          | Some (tSort lA) => eqb sA lA && eqb sB (Sort.super l)
          | _ => false end
      | _ => closedn 0 ty && closedu 0 ty end
    entry_sort_ok d := match d.(decl_type) with
      | tProd _ _ _ _ _ => negb (Sort.is_sprop d.(decl_sort)) | _ => true end
    movable_tel pre tel   (* false on a let entry; each entry:
                             entry_movable pre ty && entry_sort_ok d *)
    ind_movable mdecl idecl := movable_tel [] (List.rev (ind_params ,,, ind_indices))

Changes against 126: (a) the new class "arity over an earlier sort entry"
(`B : A -> Type@{l}`, one product, domain a variable bound to a sort entry,
stored annotations compared, never forced); (b) a variable entry `x : A`
must now point at a SORT entry (it could point at any earlier entry
before; the stronger test is what the walk invariant carries); (c)
`entry_sort_ok` compares the stored sort of a product typed entry, so that
its argument is normalized at a sort that is not `SProp` and has a lambda
form (without it the proof form `nfProof` could not be excluded inside the
soundness file, where sort unicity is not available without the
injectivity assumption). The rule `conv_up_Ind` keeps its text: its
premise is still `ind_movable mdecl idecl = true`.

Raised arguments (`PCUICIndMovable.v`), `sJ` the raised earlier arguments:

    raise_arg u uJ sJ ty a := match ty with
      | tSort l => tUp l@[u] l@[uJ] a
      | tProd na sA sB (tRel j) (tSort l) =>
          tUpA (tProd na sA@[uJ] sB@[u] (nth j sJ (tRel 0)) (tSort l@[u])) l@[uJ] a
      | _ => a end

typed by `type_Raise`, `conv_up_dom` (domain raised first) and `type_UpA`
(lemma `arity_raise_typing`); `movable_ctx_inst`, `raise_args_ind_to`,
`conv_Ind_irr_upper` keep their statements up to the `arity_concl` form of
the well formed sort hypothesis.

Known limits, measured on the 14 variance blocks of the acceptance target
(by reading their telescopes, the blocks have not been run yet): expected
movable now: list, option, prod, eq, PExpr, Pol, VarMap.t, Formula,
Params, sigma, sigT (if their stored annotations are the syntactic
`lA` and `super l`; to be measured); `sig`, `ex` (`P : A -> Prop`:
`sB = super Prop`, the class applies with `l = Prop`, to be measured);
not movable: DefaultRelation (`R : relation A`, a constant applied to a
variable).

### 127.2 Canonical forms

New `normal_form` constructors: `nfIndV i s m a` (a node of a block with
`ind_var mdecl idecl = Some v`, where `ind_var` is `ind_variance` when the
block is movable and `None` otherwise; `s` the sort the node is read at,
`m = masked_instance v u`: `nfNil` at Irrelevant positions), `nfEl s n`
(a sort entry argument, compared up to lifts with `el_gen`) and
`nfElFam s body` (an arity entry argument: the body of its lambda form,
compared up to lifts; the domain is the earlier sort entry). `el_args`
post-processes the unchanged `nj_args` forms along the DECLARED telescope.
A stuck lift over a node form is not a new shape: `nf_up s s' n` is
`nfIndV i s' m a` on `nfIndV i _ m a` and `nfUp s s' n` otherwise, and the
three lift rules conclude with `nf_up`. Rules: `dn_type_ind` /
`dn_normal_ind` gain the premise `ind_var mdecl idecl = None`; new
`dn_type_indV` / `dn_normal_indV` (both twins). Blocks with no variance
(all Lean blocks) keep `nfInd` and today's derivations.

Rejected: a separate judgment for variance arguments (cost in every file
that matches on judgments); el comparison of every sort typed argument of
every block (changes the forms of Lean blocks); wrapping the lambda body
in `nfEl` (renaming binds one more variable under the body, hence
`nfElFam`); encoding a node as `nfUp` over `nfInd` (lift inversions would
lie).

### 127.3 Statements that changed

- `normal_derivation_comparison_sound` and
  `normal_derivation_comp_comparison_sound`: same names and statements,
  now wrappers over `..._full` versions whose property is stronger
  (el and lambda body components).
- `deep_type_whnf_ind_parts` (`PCUICNormalStructuralComplete.v`) takes
  `declared_inductive` and `ind_var = None`.
- `comp_deep_normal_whnf_ind_inv` also returns `ind_var = None`.
- Lift inversions (`type_whnf_up_inv`, `normal_whnf_up_inv`,
  `normal_whnf_at_up_inv`) state the form as `nf_up s s' nA'`.

## 128. The injectivity case `dtca_Ind_irr`, as written; statements changed in S2 so far (decided, to review, 2026-11-12)

Status: everything quoted here compiles and is committed (`5f69bf586`,
`c7089fc4c`). The tree is NOT green: the first failing file is
`Conversion/PCUICComputationalNormalSound.v` (see note 129). The text of
`DeepTypeCtorInjStatement` is unchanged; its content grows by the one
constructor below and by nothing else.

### 128.1 The case (`Conversion/PCUICNormalInjectivity.v`)

```
Definition entry_chain Σ Γ (u u' : Instance.t) (s s' : list term) (ty a a' : term) : Type :=
  match ty with
  | tSort _ => Chain Σ Γ a a'
  | tProd na sA sB (tRel j) (tSort l) =>
      forall x, typing Σ Γ x (nth j s (tRel 0)) ->
        Chain Σ Γ
          (tApp na sA@[u] sB@[u] (nth j s (tRel 0)) (tSort l@[u]) a x)
          (tApp na sA@[u'] sB@[u'] (nth j s' (tRel 0)) (tSort l@[u']) a' x)
  | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
  end.

Inductive args_chain Σ Γ (u u' : Instance.t)
  : list term -> list term -> context -> list term -> list term -> Type :=
| args_chain_nil s s' : args_chain Σ Γ u u' s s' [] [] []
| args_chain_cons s s' d tel a a' args args' :
    entry_chain Σ Γ u u' s s' d.(decl_type) a a' ->
    args_chain Σ Γ u u' (a :: s) (a' :: s') tel args args' ->
    args_chain Σ Γ u u' s s' (d :: tel) (a :: args) (a' :: args').

Definition ind_args_chain Σ Γ mdecl idecl u u' args args' : Type :=
  args_chain Σ Γ u u' [] [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))) args args'.

Inductive lift_pair (X Y : term) : term -> term -> Type :=
| lift_pair_here : lift_pair X Y X Y
| lift_pair_left sa s' : lift_pair X Y (tUp sa s' X) Y
| lift_pair_right sb s' : lift_pair X Y X (tUp sb s' Y)
| lift_pair_both sa s' sb s'' : lift_pair X Y (tUp sa s' X) (tUp sb s'' Y).

| dtca_Ind_irr i u u' args args' mdecl idecl v A B :
    declared_inductive Σ i mdecl idecl ->
    ind_var mdecl idecl = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    ind_args_chain Σ Γ mdecl idecl u u' args args' ->
    lift_pair (tInd i u args) (tInd i u' args') A B ->
    deep_type_ctor_agree Σ Γ A B.
```

`ind_var mdecl idecl` is `ind_variance` when `ind_movable mdecl idecl`
holds and `None` otherwise (note 127), so the case never applies to a
block with no variance, nor to a block whose telescope is not movable.
`dtca_Ind` is unchanged and still the only case for those.

The arguments are walked along the DECLARED telescope (no instance, no
substitution): an entry is classified by its declared type, exactly as
`entry_movable` classifies it. A sort entry is related by a chain; an
arity entry by a chain of the two applications at every argument of the
left domain (the substitution form already used by `dtca_Prod` users); any
other entry by a conversion at every type of the left argument.

### 128.2 Deviations from the drafts of notes 118.4, 120.3 and 121

1. **No `eq_sort` in the lifted cases.** Note 120.3 planned
   `lift_pair` with a sort fact in each constructor (`eq_sort Σ s' s''`
   when both sides are lifted, and the node sort against the lift target
   otherwise). They are dropped, for two reasons. (a) Where the two types
   are convertible the fact is provable and need not be assumed:
   `conv_sorts_agree` (`PCUICChainCollapse.v`) gives equal sorts for two
   convertible sorted types. (b) The agreement is also PRODUCED from a
   chain, not from a conversion (`chain_ctor_agree`, used by
   `PCUICErasureNormalDeterminism.v` and two safechecker files): two bare
   nodes `list@{0} nat` and `list@{1} (tUp 0 1 nat)` are related by a chain
   and lie at different sorts, so in the `lift_pair_here` case the planned
   fact (same sort) is false for a chain origin.
2. **The argument relation is `args_chain`, not a conversion of raised
   arguments at the join.** Note 121 point 2 asked for an equivalence.
   The first attempt (`raise_args` of both sides convertible along the
   telescope at the join instance) is what soundness produces, but it is
   not transitive without injectivity of lifts, and `lagree_conv`
   composes agreements along a chain. `Chain` is transitive and symmetric
   by construction. Cost: a consumer that needs a CONVERSION of two
   related sort arguments does not get one from this case (see note 129).
3. **`lagree` (`PCUICChainCollapse.v`) has a third constructor**
   `lagree_var T U i u u' args args' mdecl idecl v` with the same data
   (`lift_core T = tInd i u args`, `lift_core U = tInd i u' args'`,
   declaration, `ind_var`, variance comparison, `ind_args_chain`): two
   nodes of a movable cumulative block need not convert at one sort.

### 128.3 Statements changed (old text at `af037a9b2`, new text at `c7089fc4c`)

`dn_type_ind`, `dn_normal_ind` (`PCUICDeepNormal.v`, twin in
`PCUICNormalCertificate.v`): one more premise after the declaration,

    old:  declared_inductive Σ i mdecl idecl -> consistent_instance_ext Σ mdecl.(ind_universes) u -> ...
    new:  declared_inductive Σ i mdecl idecl -> ind_var mdecl idecl = None ->
          consistent_instance_ext Σ mdecl.(ind_universes) u -> ...

New rules for the other case (text for the type judgment; `dn_normal_indV`
is the same over `nj_normal_whnf .. (tSort S) (nfSort S) U`):

    | dn_type_indV Γ i u args mdecl idecl v S nargs :
        declared_inductive Σ i mdecl idecl -> ind_var mdecl idecl = Some v ->
        consistent_instance_ext Σ mdecl.(ind_universes) u -> wf_sort Σ S ->
        normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
        normal_derivation (nj_args Γ args (List.rev (ind_telescope mdecl idecl u)) nargs) ->
        normal_derivation (nj_type_whnf Γ (tInd i u args)
          (nfIndV i idecl.(ind_sort)@[u] (masked_instance v u)
            (el_args u (ind_declared_telescope mdecl idecl) nargs)) S)

`dn_type_up` and the two other lift rules: the form in the conclusion,

    old:  normal_derivation (nj_type_whnf Γ (tUp s s' A) (nfUp s s' nA) S)
    new:  normal_derivation (nj_type_whnf Γ (tUp s s' A) (nf_up s s' nA) S)

`lagree_conv`, `chain_collapse` (`PCUICChainCollapse.v`): one more
hypothesis `whnf Σ Γ W0`,

    old:  lagree Γ W0 T -> whnf Σ Γ T -> whnf Σ Γ T' -> conv Γ T T' (tSort S) -> lagree Γ W0 T'
    new:  whnf Σ Γ W0 -> lagree Γ W0 T -> whnf Σ Γ T -> whnf Σ Γ T' -> conv Γ T T' (tSort S) -> lagree Γ W0 T'
    old:  forall W0 T0 r0, whnf Σ Γ T0 -> conv Γ X T0 (tSort r0) -> lagree Γ W0 T0 -> ∑ T r, ...
    new:  forall W0 T0 r0, whnf Σ Γ W0 -> whnf Σ Γ T0 -> conv Γ X T0 (tSort r0) -> lagree Γ W0 T0 -> ∑ T r, ...

`chain_core_collapse`, `chain_ind_collapse`: the conclusion is a sum,

    old:  ... Chain Σ Γ X Y -> conv Γ X Y (tSort s0)
    new:  ... Chain Σ Γ X Y -> conv Γ X Y (tSort s0) + var_nodes Γ X Y
    old:  typing Σ Γ (tInd i u l) (tSort s0) -> Chain Σ Γ (tInd i u l) (tInd i' u' l') ->
          conv Γ (tInd i u l) (tInd i' u' l') (tSort s0)
    new:  the same hypotheses ->
          conv Γ (tInd i u l) (tInd i' u' l') (tSort s0) + var_nodes Γ (tInd i u l) (tInd i' u' l')

    var_nodes Γ X Y := ∑ i u u' args args' mdecl idecl v,
      (X = tInd i u args) × (Y = tInd i u' args') × declared_inductive Σ i mdecl idecl ×
      (ind_var mdecl idecl = Some v) × cmp_universe_instance_variance (eq_universe Σ) v u u' ×
      ind_args_chain Σ Γ mdecl idecl u u' args args'.

The old conclusions are FALSE for a movable cumulative block: one term has
the two types `list@{0} nat` and `list@{1} (tUp 0 1 nat)` (`type_Raise`,
then `type_Conv` along `conv_up_Ind`), and they do not convert at one sort.

`deep_ind_agreement_left`, `type_ctor_inj_ind_left`,
`type_ctor_inj_ind_injective` (`PCUICNormalInjectivity.v`): the old
conclusion becomes the left summand,

    old:  ∑ u' args' mdecl idecl, (Y = tInd i u' args') × declared_inductive Σ i mdecl idecl ×
            consistent u × consistent u' × cmp_universe_instance (eq_universe Σ) u u' ×
            conv_ctx_inst .. Γ args args' (List.rev (ind_telescope mdecl idecl u))
    new:  ind_agreement_eq Σ Γ i u args Y + ind_agreement_irr Σ Γ i u args Y

    ind_agreement_eq  := the old conclusion
    ind_agreement_irr := ∑ u' args' mdecl idecl v, declared_inductive Σ i mdecl idecl ×
        (ind_var mdecl idecl = Some v) × consistent u × consistent u' ×
        cmp_universe_instance_variance (eq_universe Σ) v u u' ×
        ind_args_chain Σ Γ mdecl idecl u u' args args' ×
        ((Y = tInd i u' args') + (∑ sb s', Y = tUp sb s' (tInd i u' args')))

and likewise `ind_injective_eq + ind_injective_irr` for
`type_ctor_inj_ind_injective` (`ind_injective_irr` is `ind_agreement_irr`
without the shape of `Y`).

`deep_type_whnf_ind_parts` (`PCUICNormalStructuralComplete.v`, not yet
compiled) takes `declared_inductive Σ i md0 id0` and
`ind_var md0 id0 = None`; `comp_deep_normal_whnf_ind_inv`
(`PCUICComputationalNormalComparison.v`) also returns `ind_var = None`
(note 127.3).

No root theorem is touched by any of this.

### 128.4 Rejected alternatives

- `lift_pair` with sort facts (128.2, point 1).
- Conversion of raised arguments at the join as the argument relation
  (128.2, point 2).
- Keeping the collapse lemmas with a hypothesis "the block has no
  variance": a fragment hypothesis that every caller would have to
  discharge by the same case split; the sum conclusion states the truth
  once.

## 129. The variance branch at a match or a projection needs the constructor rule and field retyping (decided, to review, 2026-11-12)

**Needs your eye first.** Status: analysis and decision; NOTHING of this
note is implemented. It explains why `pcuic` cannot be made green by
proof repairs alone after note 128, and what is added to the
specification. It uses the user ruling "instance to instance or
constructor rule only if needed for now": the need is established below
by an argument on subject reduction, not by a run of the checker.

### 129.1 What fails

`chain_ind_collapse` now concludes a sum (note 128.3). Its users are the
soundness proofs of the iota and projection steps
(`iota_step_comparison_injective`, `proj_step_comparison_injective`, the
cofixpoint and field retyping sites of
`Conversion/PCUICComputationalNormalSound.v`, 13 sites in pcuic and 15 in
safechecker). In the old branch they ALIGN the redex: the constructor's
parameters are replaced by the predicate's with `conv_Construct`, which
asks for convertible parameters, and then `conv_iota_rel` fires on the
aligned redex. In the new branch the parameters of the two nodes are
related by `args_chain` only: for

    tCase {puinst := [1]; pparams := [tUp 0 1 nat]} (tConstruct list cons [0] [nat; x; l]) ..

the parameters are `nat` and `tUp 0 1 nat`, not convertible at any type.
Even at equal instances a chain between two sort arguments of one sort is
not known to be a conversion at this point: the proof of that fact is the
size induction of the el comparison completeness
(`structural_chain_el_comparison_complete`), which itself uses the
soundness of reduction steps proved in this file.

### 129.2 The constructor rule is needed

The redex above is well typed (note 119.1) and must reduce (a stuck closed
match falsifies `DeepNormalizationIn`). With a dependent motive `P`, the
redex has type `P (cons@{0} nat x l)` and the reduct, typed through its
branch, has type `P (cons@{1} (tUp 0 1 nat) x l)`. The step is a conversion
at ONE type, so the two constructor nodes must be convertible at
`list@{1} (tUp 0 1 nat)`. No rule of `convSpec0` relates them
(`conv_Construct` asks for equal instances and convertible arguments;
`conv_up_Ind` relates types). So the constructor rule of note 116.3 is
needed for the accepted test "a match on a scrutinee built at the lower
instance", independently of any Rocq declaration.

### 129.3 Rule added (planned text)

```
| conv_Construct_irr : forall i k u u' pars pars' fields mdecl idecl cdecl v,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    mdecl.(ind_variance) = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    #|pars| = mdecl.(ind_npars) -> #|pars'| = mdecl.(ind_npars) ->
    typing Σ Γ (tConstruct i k u (pars ++ fields))
      (cstr_node_type i mdecl cdecl u' (pars' ++ fields)) ->
    ctx_inst (typing Σ) Γ (pars' ++ fields) (List.rev (cstr_telescope i mdecl cdecl u')) ->
    Σ ;;; Γ ⊢ tConstruct i k u (pars ++ fields) =s tConstruct i k u' (pars' ++ fields)
         : cstr_node_type i mdecl cdecl u' (pars' ++ fields)
```

Both nodes are typed in the premises (the left one at the right one's
type, which `type_Raise` and `conv_up_Ind` provide; the right one by the
walk of `type_Construct`), the fields are the SAME terms, and the
parameters are not compared: two lists of parameters under which the same
fields are typed at one type of the block. The rule cannot fire on a block
with `ind_variance = None`.

Typed instance: `cons@{0} nat x l =s cons@{1} (tUp 0 1 nat) x l : list@{1} (tUp 0 1 nat)`.

Model: `ctor_sem mdecl idecl k u v args = ctor_val idecl k (skipn mdecl.(ind_npars) args)`
(`setmodel/theories/ModelInductive.v`) reads neither the instance nor the
parameters, so the two sides denote the same set. To be proved; if the
case needs more than the length premises the note will be amended.

`conv_iota_rel`, `conv_proj` keep their text (this replaces the plan of
note 119.2 to relax the instance premise of `conv_iota_rel`): the step
soundness aligns the redex with the new rule where it used
`conv_Construct`, and the old reduction rule fires on the aligned redex.
Only the side condition of the normal form rules `dn_iota` and `dn_proj`
is relaxed, for a block with `ind_var = Some v`, to the comparison of
masked instances.

### 129.4 Field retyping, on a grammar checked by `ind_movable`

To use the rule the step soundness must type the fields along the
constructor telescope at the predicate's instance and parameters. This is
the field retyping of notes 119.2 and 120, with `args_chain` related
parameters. Decision, following 120.2: prove it on a grammar of field
types and make the block not movable otherwise (so `conv_up_Ind` does not
fire on it and the block behaves as an invariant block). Planned grammar,
first version:

    field type ::= a variable bound to a sort entry of the parameters
                 | an arity parameter applied to an earlier field variable   (sigT, ex, sig, sigma)
                 | the block itself at its own parameters, for a block with
                   one body and no index                                      (list, Pol, PExpr, VarMap.t)
                 | a type with no variable and no universe variable           (positive, nat)

The third line is restricted to blocks with no index because the chain
between the two own occurrences is then the chain between the two types of
the scrutinee, which unicity of typing gives; with indices it would need
the el completeness (129.1). Products and nested occurrences are outside
the first version. Old and new text of `ind_movable` will be recorded
when it is written.

### 129.5 Constructor forms

`converted_constructor_instances` and its relatives
(`Conversion/PCUICNormalValueInjectivity.v`) become false for a movable
cumulative block. The form of a constructor of such a block masks the
irrelevant instance positions and drops the parameters (the rule does not
compare them); soundness of equal forms is the rule itself. Blocks with
no variance keep today's forms.

### 129.6 Rejected alternatives

- A stronger argument relation in `dtca_Ind_irr` (a conversion when the
  sorts agree): not preserved by composition along a chain.
- Injectivity of lifts as a lemma: its proof is the same size induction
  as the el completeness.
- Moving the iota soundness after completeness: completeness uses it.
- Relaxing `conv_iota_rel` itself (note 119.2): its conclusion would
  still need the two constructor nodes convertible (129.2), so the
  constructor rule is needed either way, and with it the old iota rule
  suffices.

## 130. Movability reads the constructors, and takes the inductive's name (decided, to review, 2026-11-12)

Status: implemented in the working series (S2, not mergeable alone). It
realises 129.4: the grammar of field types is a boolean, and that boolean
is part of `ind_movable`, hence of the premise of `conv_up_Ind` and of
`ind_var`. A block that fails it behaves exactly as a block with no
variance. Blocks with `ind_variance = None` are untouched.

### 130.1 Old and new text

Old (note 127):

```coq
Definition ind_movable (mdecl : mutual_inductive_body) (idecl : one_inductive_body) : bool :=
  movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))).

Definition ind_var (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    : option (list Variance.t) :=
  if ind_movable mdecl idecl then mdecl.(ind_variance) else None.
```

New:

```coq
Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
  && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
  && forallb (ctor_movable (match idecl.(ind_indices) with [] => true | _ => false end)
       i mdecl) idecl.(ind_ctors).

Definition ind_var (i : inductive) (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    : option (list Variance.t) :=
  if ind_movable i mdecl idecl then mdecl.(ind_variance) else None.
```

with the new booleans, all in `pcuic/theories/PCUICCumulativitySpec.v`:

```coq
Definition ctor_movable (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) : bool :=
  fields_ok own i mdecl 0 (List.rev cdecl.(cstr_args))
  && forallb (index_ok mdecl #|cdecl.(cstr_args)|) cdecl.(cstr_indices).

Definition field_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (ty : term) : bool :=
  (closedn k ty && closedu 0 ty)
  || match ty with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => match d.(decl_type) with tSort _ => true | _ => false end
       | None => false
       end
     | _ => own && own_occurrence i mdecl k ty
     end.

Definition own_occurrence (i : inductive) (mdecl : mutual_inductive_body) (k : nat)
    (ty : term) : bool :=
  match ty with
  | tInd j uj args =>
    eqb j i
    && eqb uj (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))
    && is_rels k #|mdecl.(ind_params)| args
  | _ => false
  end.

Definition other_entry (ty : term) : bool :=
  match ty with
  | tSort _ => false
  | tProd _ _ _ (tRel _) (tSort _) => false
  | _ => true
  end.

Definition index_ok (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  (closedn k t && closedu 0 t)
  || match t with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => other_entry d.(decl_type)
       | None => false
       end
     | _ => false
     end.
```

`fields_ok own i mdecl k tel` walks a telescope of fields (no let entry,
`field_ok` at `k`, then `S k`); `is_rels k n args` says that `args` are the
`n` variables above the `k` most recent ones.

The rule premise of `conv_up_Ind` changes from `ind_movable mdecl idecl =
true` to `ind_movable i mdecl idecl = true`; the rules `dn_type_ind`,
`dn_normal_ind`, `dn_type_indV`, `dn_normal_indV` and the case
`dtca_Ind_irr` read `ind_var i mdecl idecl` where they read `ind_var mdecl
idecl`. No other statement text changes.

### 130.2 What a movable constructor is

A field type, under `k` earlier fields, is one of:

1. a term that mentions no parameter and no universe of the block
   (`closedn k`, `closedu 0`); it may mention earlier fields;
2. a parameter whose entry is a sort (`A` in `cons : A -> list A -> list A`);
3. the block's own type at its own parameters and universes, when the
   body has no index (`list A` in `cons`).

An index of the conclusion is a term with no parameter and no universe
of the block, or a parameter whose entry is compared by a conversion
(`x` in `eq_refl : eq A x x`). Every index entry of the block must itself
be compared by a conversion (not a sort, not an arity).

NOT YET covered at this commit, and REQUIRED before phase 1 closes: a
field whose type is an arity parameter applied to earlier fields (`P x`
in `existT`), and to parameters if `sig` or `ex` need it. Without it
`sigT`, `ex`, `sig`, `sigma` are not movable, which would undo the ruling
"126 should be extended to arity", made so that these four blocks are
cumulative. The case is added to `field_ok` and `fields_retype` right
after `pcuic` is green with the present grammar, and before the
safechecker work; this note is then amended with the new text of
`field_ok`. If the case turns out impossible, the series stops with a
counterexample in a new note.

Staying out for now (the block is then treated as having no variance):
function fields, nested occurrences (`list (tree A)`), occurrences in
mutual bodies, an own occurrence in an indexed body. The run of the
acceptance target reports every block of the closure that has a
variance and is not movable, with the field that excludes it.

### 130.3 Why the inductive's name

Case 3 must recognise the block's own type, and a declaration does not
carry its own name. The alternatives were:

- a separate rule premise `ctors_movable i mdecl idecl = true` next to
  `ind_movable mdecl idecl = true`: rejected, since `ind_var` (read by the
  canonical forms and by `dtca_Ind_irr`) would have to take the name
  anyway, and two premises that always travel together are one premise;
- no own occurrence case: rejected, `list` would not be movable, and
  `list` is the first acceptance test;
- recognising the own occurrence by position in the block
  (`inductive_ind` only): rejected, a nested occurrence of another block
  at the same position would pass.

Consequence for the nested renaming (`setmodel`
`NestedInductiveRenaming.v`): a renaming of kernel names need not be
injective, so `rename_ind_movable` is now an implication (movable before,
hence movable after) and no longer an equality. Its one user, the
`conv_up_Ind` case of `typing_rename_all`, needs that direction only.

Consequence for completion (`Typing/PCUICCompletion.v`): `arities_decl`
drops the constructors, so the case of `conv_up_Ind` no longer transports
`ind_movable` field by field. It uses the new

```coq
Lemma completes_inductive_variance Σ Σ' ind md id v : completes Σ Σ' ->
  declared_inductive Σ ind md id -> md.(ind_variance) = Some v ->
  declared_inductive Σ' ind md id.
```

(a declaration with a variance is not the arity view, note 122).

### 130.4 Lemmas the grammar buys (`Conversion/PCUICFieldRetyping.v`)

```coq
Lemma fields_retype {Γ own i mdecl u u'} {ps ps' : list term} :
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  (forall m d l, nth_error mdecl.(ind_params) m = Some d -> d.(decl_type) = tSort l ->
     Chain Σ Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  (own = true -> Chain Σ Γ (tInd i u (List.rev ps)) (tInd i u' (List.rev ps'))) ->
  forall ftel fs fields, fields_ok own i mdecl #|fs| ftel = true ->
  ctx_inst (typing Σ) Γ fields (subst_telescope (fs ++ ps) 0 (subst_instance u ftel)) ->
  ctx_inst (typing Σ) Γ fields (subst_telescope (fs ++ ps') 0 (subst_instance u' ftel)).
```

and `indices_agree` (the indices of the conclusion read at the two nodes
are related by retypable conversions). Both are proved, with no
assumption.

### 130.5 Rejected alternatives

- Field retyping for every field type by a logical relation over `Chain`:
  this is the induction of el completeness, which sits after the step
  soundness that needs the lemma (129.1).
- Checking the grammar at declaration time: same objection as in note
  126, the declaration check is not available to the conversion rules,
  and a rule premise keeps Lean blocks untouched by construction.

## 131. A body with primitive projections is not movable (decided, to review, 2026-11-12)

**Needs your eye: this leaves the primitive record `sigma` of Equations
invariant in phase 1.** `sigT`, `ex`, `sig` are not primitive records
and are not concerned.

### 131.1 What fails

A projection node stores an instance, the parameters and the sort of the
field: `tProj p u pars s c`. Its canonical derivation `dn_neutral_proj`
reads the result type off the type INFERRED for the scrutinee,
`tInd p.(proj_ind) u' args`, and connects the two nodes by a premise

```coq
convSpec0 typing Σ Γ (tInd p.(proj_ind) u' args) (tInd p.(proj_ind) u params) (tSort sr)
```

and `projection_retyping_full`
(`pcuic/theories/Conversion/PCUICProjectionRetyping.v`) retypes the
projection through `conv_Proj`, which asks for equal instances,
convertible parameters, and one sort for the field at both nodes
(`eq_sort Σ s pd.(proj_sort)@[v]`).

For a record with a variance all three fail. Take the primitive record
`sigma@{u} (A : Type@{u}) (B : A -> Type@{u})` and a scrutinee built at
level 0 and seen, by `conv_up_Ind`, at level 1. The stored node says
`u = [1]`, `pars = [tUp 0 1 A0; ..]`, `s = 1`; the inferred type says
`u' = [0]`, `args = [A0; ..]`, and the field `pr1` has sort 0 there. The
two nodes are related by a chain only, the parameters do not convert, and
`eq_sort 1 0` is false. So the statement of `projection_retyping_full`
is false for such a block, and `dn_neutral_proj` cannot be built.

### 131.2 Decision

`ind_movable` answers `false` when the body has primitive projections,
so that such a block behaves as invariant, exactly as before this work.

Old text (note 130.1):

```coq
Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
  && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
  && forallb (ctor_movable (match idecl.(ind_indices) with [] => true | _ => false end)
       i mdecl) idecl.(ind_ctors).
```

New text:

```coq
Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  match idecl.(ind_projs) with
  | [] =>
    movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
    && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
    && forallb (ctor_movable (match idecl.(ind_indices) with [] => true | _ => false end)
         i mdecl) idecl.(ind_ctors)
  | _ :: _ => false
  end.
```

New lemmas: `ind_movable_no_projs` (the spec) and

```coq
Lemma var_nodes_projection_absurd {Γ p md id cd pd u v a a'} :
  declared_projection Σ p md id cd pd ->
  var_nodes Γ (tInd p.(proj_ind) u a) (tInd p.(proj_ind) v a') -> False.
```

(`PCUICChainCollapse.v`), which closes the lifted branch at
`projection_retyping_full` and at the `dn_neutral_proj` case of the
certification. No statement about projections changes.

### 131.3 What supporting it would take (not done)

1. A rule comparing `tProj p u pars s c` and `tProj p v args s' c`
   across instances (an instance to instance rule, to be added "only if
   needed"), valid in the model since the projection reads the scrutinee
   only.
2. `dn_neutral_proj` concluding at the sort of the field at the inferred
   node, and a normal form of the projection that masks the instance and
   drops the parameters.
3. The agreement of the field types at the two nodes, which the grammar
   of note 130 gives.

### 131.4 Rejected alternatives

- Changing `conv_Proj` to compare instances by variance: it would change
  a rule for every record, and the sort premise would still fail.
- Keeping such blocks movable and leaving the projection sites open: not
  possible without an admitted statement.

### 131.5 Amendment: a record with eta is not movable either

Found at the comparison of two eta expanded record values
(`record_normal_forms_declarative_comparison_step`): the proof compares
parameters and projections at equal instances, which a node of another
instance does not give. With no projection declared (131.2), the only
record with eta left is the block with one constructor, no index and no
field (`eta_record` holds of it by the unit eta ruling). It is excluded
as well.

Old text (131.2):

```coq
Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  match idecl.(ind_projs) with
  | [] => ...
  | _ :: _ => false
  end.
```

New text:

```coq
Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  if eta_record idecl then false else
  match idecl.(ind_projs) with
  | [] => ...
  | _ :: _ => false
  end.

Lemma ind_movable_no_eta i mdecl idecl : ind_movable i mdecl idecl = true ->
  eta_record idecl = false.
```

Consequence: a universe polymorphic unit like block with a variance is
invariant in phase 1. Rejected alternative: a second eta rule comparing
the two expansions across instances (for a block with no field this is
the constructor rule of note 129 at an empty field list; it can be added
with the constructor forms if such a block is met in the acceptance
target).

## 132. The constructor rule restated on two typed nodes; the form of a constructor of a cumulative block; statements changed since notes 128 to 131 (decided, to review, 2026-11-12)

**Needs your eye first: 132.1 changes the text of a rule of `convSpec0`
that note 129.3 announced.** Status: the rule and everything below is in
the working series (S2, not mergeable alone), compiled through
`Conversion/PCUICNormalSound.v`. This note amends note 129: its 129.3
(rule text), 129.5 (constructor forms) and the last paragraph of 129.3 on
the side condition of `dn_iota` are superseded by what follows. The
justification of the rule (129.2, subject reduction of a dependent match)
is unchanged.

### 132.1 `conv_Construct_irr`: old and new text

Old (note 129.3, commit `9fc15cc08`):

```
| conv_Construct_irr : forall i k u u' pars pars' fields mdecl idecl cdecl v,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    mdecl.(ind_variance) = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    #|pars| = mdecl.(ind_npars) -> #|pars'| = mdecl.(ind_npars) ->
    typing Σ Γ (tConstruct i k u (pars ++ fields))
      (cstr_node_type i mdecl cdecl u' (pars' ++ fields)) ->
    ctx_inst (typing Σ) Γ (pars' ++ fields) (List.rev (cstr_telescope i mdecl cdecl u')) ->
    Σ ;;; Γ ⊢ tConstruct i k u (pars ++ fields) =s tConstruct i k u' (pars' ++ fields)
         : cstr_node_type i mdecl cdecl u' (pars' ++ fields)
```

New (commit `31c74ffc3`, `pcuic/theories/PCUICCumulativitySpec.v`):

```
| conv_Construct_irr : forall i k u u' pars pars' fields fields' mdecl idecl cdecl v T,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    mdecl.(ind_variance) = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    #|pars| = mdecl.(ind_npars) ->
    #|pars'| = mdecl.(ind_npars) ->
    typing Σ Γ (tConstruct i k u (pars ++ fields)) T ->
    typing Σ Γ (tConstruct i k u' (pars' ++ fields')) T ->
    conv_ctx_inst (fun Γ t u A => Σ ;;; Γ ⊢ t =s u : A) Γ
      (pars ++ fields) (pars ++ fields')
      (List.rev (cstr_telescope i mdecl cdecl u)) ->
    Σ ;;; Γ ⊢ tConstruct i k u (pars ++ fields) =s tConstruct i k u' (pars' ++ fields')
        : T
```

Three changes:

1. The right node is typed by a premise, at the type of the conclusion,
   and no longer by a walk `ctx_inst` of the MIXED list `pars' ++ fields`
   along the right telescope.
2. The fields may differ: `fields'` is compared with `fields` by
   `conv_ctx_inst` along the LEFT telescope, under the LEFT parameters
   (the first `ind_npars` entries of that premise compare `pars` with
   itself). This is the premise of `conv_Construct` restricted to the
   fields. The parameters `pars` and `pars'` are still not compared.
3. The conclusion is at a type `T` of both nodes, not at the computed type
   of the right node.

Typed instance (unchanged):
`cons@{0} nat x l =s cons@{1} (tUp 0 1 nat) x l : list@{1} (tUp 0 1 nat)`,
with `T := list@{1} (tUp 0 1 nat)`, the left node typed at `T` by
`type_Raise` then `type_Conv` along `conv_up_Ind`, and the last premise by
reflexivity.

### 132.2 Why the restatement

The first text could not be used where the rule is needed second: the
soundness of equal normal forms (`Conversion/PCUICNormalSound.v`). That
file sits before `PCUICChainCollapse.v` and `PCUICFieldRetyping.v` and must
not use `DeepTypeCtorInjStatement` or `DeepNormalizationIn` (its theorems
are the ones the injectivity statement is later read through). Given two
constructors `c@{u} pars fields` and `c@{u'} pars' fields'` of a cumulative
block with equal forms, soundness has: the two typings, a `Chain` between
the two node types (from the equal forms of the types), and the fields
pairwise convertible. The old premise asks for the walk of
`pars' ++ fields` along the telescope at `u'`: the left fields typed under
the right parameters. That is field retyping, which needs one chain per
parameter, hence injectivity of the type former, which is not available
there. With the new text soundness needs only what it has: the right node
retyped at the left node's type along the chain, and the comparison of the
fields under the left parameters.

The old rule also forced a second step in every use (the rule, then
`conv_Construct` at `(u', pars')` to change the fields); the new rule does
both at once, and the old rule is the instance `fields' := fields` with
`T` the computed type of the right node.

### 132.3 Why the conclusion at an arbitrary common type is right

The conclusion is at a type `T` typing both nodes, the form every rule of
`convSpec0` whose two sides have no syntactically common type takes
(guidance of the task: "both nodes typed in the premises, conclusion at a
type typing both sides, never a type read off one side"). I checked
whether `T` should be tightened to a node of the block and decided
against it:

- Model: `ctor_sem mdecl idecl k u v args = ctor_val idecl k (skipn mdecl.(ind_npars) args)`
  reads neither the instance nor the parameters. The two sides denote the
  same set as soon as the fields are pointwise equal, which the last
  premise gives; `T` plays no part. So the rule is valid for every `T`.
  (The set model case is written for the OLD text and is not compiled
  yet; it will be redone on this argument and this note amended if the
  case needs more.)
- The premise is not vacuous for unrelated parameters only in appearance:
  by unicity of typing up to `Chain`, `T` is chain related to
  `I@{u} pars idx` and to `I@{u'} pars' idx'`, so the two nodes are chain
  related. `nil@{0} nat` and `nil@{0} bool` have no common type and the
  rule does not relate them. The rule relates exactly two constructors
  whose node types are the same type up to lifts.
- Restricting `T` to `cstr_node_type i mdecl cdecl u' (pars' ++ fields')`
  would lose the closure of the conclusion under `type_Conv` on the type,
  which the boundary lemma of every other rule has, and would make the
  left premise a type read off the right side (the reason rulings 49, 50
  and 53 removed the implicit variance comparison).

The rule still cannot fire on a block with `ind_variance = None`. It does
not ask for `ind_movable`: for a block that is cumulative and not movable
`conv_up_Ind` does not fire, so (under the injectivity assumption, whose
case for such a block is the invariant one) the two typing premises force
`u` and `u'` to agree up to `eq_universe` and the parameters to convert;
the rule then relates nothing `conv_Construct` does not. This is reasoned,
not proved as a lemma. If you prefer the premise `ind_movable i mdecl idecl = true`
for uniformity with `conv_up_Ind`, it costs one line in each rule case.

### 132.4 The normal form of a constructor of a cumulative block

Old `dn_normal_construct` (`Conversion/PCUICDeepNormal.v`, twin in
`PCUICNormalCertificate.v`): as below without the premise
`ind_var i mdecl idecl = None`.

New:

```
| dn_normal_construct Γ i k u args mdecl idecl cdecl v params
    nI s nargs nT sT :
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    eta_record idecl = false ->
    ind_var i mdecl idecl = None ->
    normal_derivation (nj_type_whnf Γ (tInd i v params) nI s) ->
    normal_derivation (nj_args Γ args
      (List.rev (cstr_telescope i mdecl cdecl u)) nargs) ->
    normal_derivation (nj_type Γ (cstr_node_type i mdecl cdecl u args) nT sT) ->
    normal_form_eqb Σ nI nT = true ->
    normal_sort_eqb Σ s sT = true ->
    normal_derivation (nj_normal_whnf Γ (tConstruct i k u args)
      (nfConstruct i k (normal_instance u) nargs) (tInd i v params) nI s)
| dn_normal_constructV Γ i k u args mdecl idecl cdecl vr v params
    nI s nargs nT sT :
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    eta_record idecl = false ->
    ind_var i mdecl idecl = Some vr ->
    normal_derivation (nj_type_whnf Γ (tInd i v params) nI s) ->
    normal_derivation (nj_args Γ args
      (List.rev (cstr_telescope i mdecl cdecl u)) nargs) ->
    normal_derivation (nj_type Γ (cstr_node_type i mdecl cdecl u args) nT sT) ->
    normal_type_el_eqb Σ s nI sT nT = true ->
    normal_derivation (nj_normal_whnf Γ (tConstruct i k u args)
      (nfConstruct i k (ctor_mask vr u)
        (nfCons (nfEl sT nT) (nf_skipn mdecl.(ind_npars) nargs))) (tInd i v params) nI s)
```

with (`Conversion/PCUICNormalForms.v`)

```
Definition ctor_mask (v : list Variance.t) (u : Instance.t) : normal_form :=
  nfCons nfNil (masked_instance v u).
Fixpoint nf_skipn (k : nat) (n : normal_form) : normal_form :=
  match k, n with
  | S k, nfCons _ n => nf_skipn k n
  | _, _ => n
  end.
```

`ind_var i mdecl idecl` is `mdecl.(ind_variance)` when
`ind_movable i mdecl idecl` holds and `None` otherwise (note 130), so blocks with no variance, and cumulative blocks that
are not movable, keep the old rule and the old form. In the new form:

- the instance is masked at the irrelevant positions (the rule does not
  compare them);
- the parameters are replaced by ONE component, the form `nfEl sT nT` of
  the computed node type up to lifts, followed by the forms of the fields;
- the stored type and the computed type are compared up to lifts
  (`normal_type_el_eqb`), where the old rule compares them strictly.

The tag `ctor_mask` wraps the masked instance because `masked_instance v u`
is `normal_instance u` when `v` has no irrelevant position, and the shape
lemmas of `PCUICNormalSound.v`, stated on `nfConstruct i k (normal_instance u) nargs`,
must be able to tell the two rules apart from the form alone
(`normal_instance_not_ctor_mask`).

Soundness of the form (`deep_normal_constructV_context_comparison`,
`PCUICNormalSound.v`, compiled): equal masks give the variance comparison,
equal `nfEl` components give a `Chain` between the two node types, the
right constructor is retyped at the left node type, the fields are
pairwise convertible, and `conv_Construct_irr` concludes.

Rejected forms:

- Masked instance and fields only, parameters dropped (129.5): UNSOUND as
  a form. Soundness compares forms of terms at unrelated types, and
  `nil@{0} nat` and `nil@{0} bool` would receive one form while no rule
  converts them at any type.
- `el_args u (List.rev mdecl.(ind_params)) nargs` (each sort parameter
  under `nfEl`, the fields as they are; first implementation, commit
  `f13458bcd`): sound, but its soundness needs one chain per parameter
  from equal forms, which is again injectivity inside `PCUICNormalSound.v`.
  The node type as a whole gives one chain between the node types, which
  is all the restated rule asks.
- A new constructor of `normal_form` for the cumulative constructor:
  every function and every induction on forms gains a case; the tag does
  the same work with two lemmas.

### 132.5 The side condition of `dn_iota`

Note 129.3 planned to relax the instance premise of `dn_iota` and
`dn_proj` to the masked comparison for a block with `ind_var = Some v`.
State today: `iota_step_comparison_injective` no longer needs the instance
hypothesis (132.6), but the declarative premise of `dn_iota`
(`PCUICDeepNormal.v`, about line 129) is still the unmasked comparison
`normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true`.
With that premise a match whose scrutinee was built at the lower instance
has no normal derivation, so the relaxation is still to be done; old and
new text will be added here when it is.

### 132.6 Statements changed after notes 128, 130 and 131

Old text at `af037a9b2` (the last gated commit) unless said otherwise,
new text at `90a1d5f1e`. Context arguments (`cf`, `gc`, `gcc`, `Σ`, `wfΣ`,
`hNorm`, `hInj`) are unchanged in every statement and are elided where
they are long.

**`iota_step_comparison_injective`** (`Conversion/PCUICComputationalNormalSound.v`)
loses the hypothesis
`normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true`:
the instances are now read off the typing of the redex (unicity of typing,
`chain_ind_agree`), and in the cumulative branch the redex is aligned with
`conv_Construct_irr`. This is a strengthening.

Old:

```
Theorem iota_step_comparison_injective {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ ci k u args p brs br mdecl idecl T} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  convSpec0 typing Σ Γ  (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T.
```

New:

```
Theorem iota_step_comparison_injective {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ ci k u args p brs br mdecl idecl T} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  convSpec0 typing Σ Γ  (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T.
```

**`typed_constructor_inductive_instances`** (`Conversion/PCUICNormalValueInjectivity.v`)
is DELETED: it is false with `conv_up_Ind` (`nil@{0} nat : list@{1} (tUp 0 1 nat)`
by `type_Raise` and `type_Conv`). Its users go through `chain_ind_agree`.
Old text:

```
Lemma typed_constructor_inductive_instances {Γ i k u args v params} :
  typing Σ Γ (tConstruct i k u args) (tInd i v params) ->
  cmp_universe_instance (eq_universe Σ ) u v.
```

**`typing_ind_types_comparison`** (`Conversion/PCUICComputationalNormalSound.v`)
is REPLACED by `chain_ind_agree`: two node types of one term do not
convert at one sort in a cumulative block (128.3), they agree in one of
the two ways of note 128.

Old:

```
Lemma typing_ind_types_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ t i u l i' u' l' s} :
  typing Σ Γ t (tInd i u l) -> typing Σ Γ t (tInd i' u' l') ->
  typing Σ Γ (tInd i u l) (tSort s) ->
  convSpec0 typing Σ Γ  (tInd i u l) (tInd i' u' l') (tSort s).
```

New:

```
(deleted)
```

```
Lemma chain_ind_agree {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ i u u' l l' s s'} :
  typing Σ Γ (tInd i u l) (tSort s) -> typing Σ Γ (tInd i u' l') (tSort s') ->
  Chain Σ Γ (tInd i u l) (tInd i u' l') ->
  ind_injective_eq (Σ := Σ) Γ i u u' l l' + ind_injective_irr (Σ := Σ) Γ i u u' l l'.
```

**`converted_constructor_results`, `converted_constructor_instances`**
(`Conversion/PCUICNormalValueInjectivity.v`): the old conclusions are false
for the two sides of `conv_Construct_irr`; the conclusion is a sum whose
right summand is the cumulative case.

Old:

```
Theorem converted_constructor_results {Γ i i' k k' u u' args args' T} :
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  ∑ md id cd cd',
    (i = i') ×
    declared_constructor Σ (i, k) md id cd ×
    declared_constructor Σ (i', k') md id cd' ×
    cmp_universe_instance (eq_universe Σ ) u u' ×
    conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
      Γ (constructor_result_arguments i md cd u args)
      (constructor_result_arguments i' md cd' u' args')
      (List.rev (ind_telescope md id u)).
```

New:

```
Theorem converted_constructor_results {Γ i i' k k' u u' args args' T} :
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  ∑ md id cd cd',
    (i = i') ×
    declared_constructor Σ (i, k) md id cd ×
    declared_constructor Σ (i', k') md id cd' ×
    ((cmp_universe_instance (eq_universe Σ ) u u' ×
      conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
        Γ (constructor_result_arguments i md cd u args)
        (constructor_result_arguments i' md cd' u' args')
        (List.rev (ind_telescope md id u))) +
     (∑ v, (ind_var i md id = Some v) ×
        cmp_universe_instance_variance (eq_universe Σ) v u u' ×
        ind_args_chain Σ Γ md id u u'
          (constructor_result_arguments i md cd u args)
          (constructor_result_arguments i' md cd' u' args'))).
```

Old:

```
Corollary converted_constructor_instances {Γ i i' k k' u u' args args' T} :
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  cmp_universe_instance (eq_universe Σ ) u u'.
```

New:

```
Corollary converted_constructor_instances {Γ i i' k k' u u' args args' T} :
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  cmp_universe_instance (eq_universe Σ ) u u' +
  (∑ md id v, declared_inductive Σ i md id × (ind_var i md id = Some v) ×
     cmp_universe_instance_variance (eq_universe Σ) v u u').
```

**`constructor_parameters_convert`, `constructor_parameter_only_arguments_convert`**
(`Conversion/PCUICConstructorObserver.v`): the parameters of two converted
constructors of a cumulative block are not convertible (`nat` and
`tUp 0 1 nat`); the conclusion is a sum.

Old:

```
Theorem constructor_parameters_convert (injective : DeepTypeCtorInjStatement Σ) (hNorm : DeepNormalizationIn Σ)
    {Γ ind ctor ctor' md id cd cd' u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  declared_constructor Σ (ind, ctor') md id cd' ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor' u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (firstn md.(ind_npars) args) (firstn md.(ind_npars) args').
```

New:

```
Theorem constructor_parameters_convert (injective : DeepTypeCtorInjStatement Σ) (hNorm : DeepNormalizationIn Σ)
    {Γ ind ctor ctor' md id cd cd' u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  declared_constructor Σ (ind, ctor') md id cd' ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor' u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
    (firstn md.(ind_npars) args) (firstn md.(ind_npars) args') +
  (∑ v, ind_var ind md id = Some v).
```

Old:

```
Theorem constructor_parameter_only_arguments_convert (injective : DeepTypeCtorInjStatement Σ) (hNorm : DeepNormalizationIn Σ)
    {Γ ind ctor ctor' md id cd cd' u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> cd.(cstr_args) = [] ->
  declared_constructor Σ (ind, ctor') md id cd' -> cd'.(cstr_args) = [] ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor' u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```

New:

```
Theorem constructor_parameter_only_arguments_convert (injective : DeepTypeCtorInjStatement Σ) (hNorm : DeepNormalizationIn Σ)
    {Γ ind ctor ctor' md id cd cd' u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> cd.(cstr_args) = [] ->
  declared_constructor Σ (ind, ctor') md id cd' -> cd'.(cstr_args) = [] ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor' u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args' +
  (∑ v, ind_var ind md id = Some v).
```

**`type_whnf_up_inv`, `normal_whnf_up_inv`, `normal_whnf_at_up_inv`**
(`Conversion/PCUICDeepNormalDeterminism.v`, duplicates in
`PCUICNormalComplete.v`): the form is `nf_up s s' nA'` where it was
`nfUp s s' nA'`, with (`Conversion/PCUICNormalForms.v`; this is the form
change of the lift rules announced in 128.3: a lift over a node of a
movable block is that node's form at the target sort, not an `nfUp`)

```
Definition nf_up (s s' : sort) (n : normal_form) : normal_form :=
  match n with
  | nfIndV i _ m a => nfIndV i s' m a
  | n => nfUp s s' n
  end.
```

Old:

```
Lemma type_whnf_up_inv {Γ s s' A m S} :
  deep_type_whnf Σ Γ (tUp s s' A) m S ->
  {nA' & ((m = nfUp s s' nA') × (normal_sort_eqb Σ S s' = true))
    × deep_type_whnf Σ Γ A nA' s}.
```

New:

```
Lemma type_whnf_up_inv {Γ s s' A m S} :
  deep_type_whnf Σ Γ (tUp s s' A) m S ->
  {nA' & ((m = nf_up s s' nA') × (normal_sort_eqb Σ S s' = true))
    × deep_type_whnf Σ Γ A nA' s}.
```

Old:

```
Lemma normal_whnf_up_inv {Γ s s' A m S mA U} :
  deep_normal_whnf Σ Γ (tUp s s' A) m (tSort S) mA U ->
  {nA' & ((m = nfUp s s' nA') × (mA = nfSort S))
    × (deep_type_whnf Σ Γ (tSort S) (nfSort S) U × deep_type_whnf Σ Γ A nA' s)}.
```

New:

```
Lemma normal_whnf_up_inv {Γ s s' A m S mA U} :
  deep_normal_whnf Σ Γ (tUp s s' A) m (tSort S) mA U ->
  {nA' & ((m = nf_up s s' nA') × (mA = nfSort S))
    × (deep_type_whnf Σ Γ (tSort S) (nfSort S) U × deep_type_whnf Σ Γ A nA' s)}.
```

Old:

```
Lemma normal_whnf_at_up_inv {Γ t n s s' A mA S} :
  deep_normal_whnf Σ Γ t n (tUp s s' A) mA S ->
  {nA' & ((mA = nfUp s s' nA') × (normal_sort_eqb Σ S s' = true))
    × deep_normal_whnf Σ Γ t n A nA' s}.
```

New:

```
Lemma normal_whnf_at_up_inv {Γ t n s s' A mA S} :
  deep_normal_whnf Σ Γ t n (tUp s s' A) mA S ->
  {nA' & ((mA = nf_up s s' nA') × (normal_sort_eqb Σ S s' = true))
    × deep_normal_whnf Σ Γ t n A nA' s}.
```

**`deep_type_whnf_not_up`, `deep_type_whnf_lift_core`, `chain_core_right`**
(`Conversion/PCUICNormalStructuralComplete.v`): a form that is not an
`nfUp` may now be the form of a lifted node of a movable block, so the
first gains the hypothesis `nf_is_indV n = false` and the two others
conclude a sum whose right summand is the cumulative node.

Old:

```
Lemma deep_type_whnf_not_up {Γ A n S} :
  (forall s0 s1 n', n <> nfUp s0 s1 n') -> deep_type_whnf Σ Γ A n S ->
  lift_core A = A.
```

New:

```
Lemma deep_type_whnf_not_up {Γ A n S} :
  (forall s0 s1 n', n <> nfUp s0 s1 n') -> nf_is_indV n = false ->
  deep_type_whnf Σ Γ A n S ->
  lift_core A = A.
```

Old:

```
Lemma deep_type_whnf_lift_core {Γ B m S} :
  whnf Σ Γ B -> deep_type_whnf Σ Γ B m S ->
  whnf Σ Γ (lift_core B) ×
  deep_type_whnf Σ Γ (lift_core B) (nf_strip_up m) (nf_core_sort S m).
```

New:

```
Lemma deep_type_whnf_lift_core {Γ B m S} :
  whnf Σ Γ B -> deep_type_whnf Σ Γ B m S ->
  (whnf Σ Γ (lift_core B) ×
   deep_type_whnf Σ Γ (lift_core B) (nf_strip_up m) (nf_core_sort S m)) +
  var_node (lift_core B).
```

Old:

```
Lemma chain_core_right {Δ X T S S'} :
  typing Σ Δ X (tSort S) -> whnf Σ Δ X -> is_prod X = false -> lift_core X = X ->
  typing Σ Δ T (tSort S') -> whnf Σ Δ T -> Chain Σ Δ X T ->
  ∑ r R, typing Σ Δ (lift_core T) (tSort R) × whnf Σ Δ (lift_core T) ×
    convSpec0 typing Σ Δ  X (lift_core T) (tSort r).
```

New:

```
Lemma chain_core_right {Δ X T S S'} :
  typing Σ Δ X (tSort S) -> whnf Σ Δ X -> is_prod X = false -> lift_core X = X ->
  typing Σ Δ T (tSort S') -> whnf Σ Δ T -> Chain Σ Δ X T ->
  (∑ r R, typing Σ Δ (lift_core T) (tSort R) × whnf Σ Δ (lift_core T) ×
    convSpec0 typing Σ Δ  X (lift_core T) (tSort r)) +
  var_nodes (Σ := Σ) Δ X (lift_core T).
```

**`chain_el_comparison_complete_in`** (same file) gains the oracle `varP`
for the form `nfIndV`: the structural induction cannot compare the
arguments of two nodes of a movable block by itself (it needs the
injectivity case `dtca_Ind_irr`), so the caller provides the comparison,
with the induction hypothesis at smaller forms in hand. The oracle is a
parameter of an internal theorem, not a hypothesis of a root; the real
oracle is to be supplied at `PCUICNormalComparisonInduction.v` (not done:
that file does not compile yet).

Old:

```
Theorem chain_el_comparison_complete_in (P : normal_form -> Type)
  (P_up : forall s s' n, P (nfUp s s' n) -> P n)
  (P_prod : forall r sa sb nA nB, P (nfProd r sa sb nA nB) -> P nA × P nB)
  (whnfP : forall Γ Δ A n s, P n -> nf_el_core n = true ->
    normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
    deep_type_whnf Σ Γ A n s -> whnf Σ Δ A)
  (compP : forall Γ Δ A B n m s s' R, P n -> nf_el_core n = true ->
    normal_ctx_bridge Σ Γ Δ -> deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    convSpec0 typing Σ Γ  A B (tSort R) -> normal_form_eqb Σ n m = true) :
  forall n, P n -> forall Γ Δ A B m s s',
    normal_ctx_bridge Σ Γ Δ -> deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    Chain Σ Γ A B -> normal_type_el_eqb Σ s n s' m = true.
```

New:

```
Theorem chain_el_comparison_complete_in (P : normal_form -> Type)
  (P_up : forall s s' n, P (nfUp s s' n) -> P n)
  (P_prod : forall r sa sb nA nB, P (nfProd r sa sb nA nB) -> P nA × P nB)
  (whnfP : forall Γ Δ A n s, P n -> nf_el_core n = true ->
    normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
    deep_type_whnf Σ Γ A n s -> whnf Σ Δ A)
  (compP : forall Γ Δ A B n m s s' R, P n -> nf_el_core n = true ->
    normal_ctx_bridge Σ Γ Δ -> deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    convSpec0 typing Σ Γ  A B (tSort R) -> normal_form_eqb Σ n m = true)
  (* A node of a movable cumulative block: the oracle compares its
     arguments, with the comparison at the smaller forms in hand. *)
  (varP : forall i s0 mi ma, P (nfIndV i s0 mi ma) ->
    (forall n', nf_size n' < nf_size (nfIndV i s0 mi ma) -> P n' ->
      forall Γ Δ A B m s s',
      normal_ctx_bridge Σ Γ Δ -> deep_type Σ Γ A n' s -> deep_type Σ Δ B m s' ->
      Chain Σ Γ A B -> normal_type_el_eqb Σ s n' s' m = true) ->
    forall Γ Δ A B m s s',
      normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ -> whnf Σ Γ A -> whnf Σ Δ B ->
      deep_type_whnf Σ Γ A (nfIndV i s0 mi ma) s -> deep_type_whnf Σ Δ B m s' ->
      Chain Σ Γ A B ->
      normal_type_el_eqb Σ s (nfIndV i s0 mi ma) s' m = true) :
  forall n, P n -> forall Γ Δ A B m s s',
    normal_ctx_bridge Σ Γ Δ -> deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    Chain Σ Γ A B -> normal_type_el_eqb Σ s n s' m = true.
```

**`completes_inductive_variance`** (`Typing/PCUICCompletion.v`) is new: an
inductive with a variance is declared in the completed environment with
the same declaration.

```
Lemma completes_inductive_variance Σ Σ' ind md id v : completes Σ Σ' ->
  declared_inductive Σ ind md id -> md.(ind_variance) = Some v ->
  declared_inductive Σ' ind md id.
```

### 132.7 What is not verified

- The set model case of the restated rule, and the renaming case of
  `setmodel/theories/NestedInductiveRenamingTyping.v`: the committed text
  (`c5e623490`) is for the old rule and was never compiled.
- pcuic past `Conversion/PCUICNormalSound.v`; the safechecker.
- 132.5.

## 133. Completeness for cumulative blocks: plain constructor hypotheses and the chain comparison at a node (decided, to review, 2026-11-12)

Scope: `pcuic/theories/Conversion/PCUICNormalComparisonSteps.v` only. No rule,
no root theorem and no assumption changes. Verified by compiling that file.
The wiring into `PCUICNormalComparisonInduction.v` is not done at the time of
writing and will be recorded in a later note.

### 133.1 Five internal argument theorems gain `ind_var ind md id = None`

`constructor_parameters_convert` and `converted_constructor_instances`
conclude sums since note 132.6: for a block compared up to its variance the
parameters of two convertible constructors need not be convertible. The five
theorems below conclude `All2` conversions of ALL arguments, which is false
for such a block (`@nil@{u} A` and `@nil@{u'} A'` at a common lifted type).
Each gains the hypothesis `ind_var ind md id = None`, placed after
`eta_record id = false`. Every caller holds a certificate with a plain
constructor form `nfConstruct i k (normal_instance u) nargs`, and the new
lemmas `deep_normal_whnf_construct_plain_no_variance` and
`deep_normal_construct_plain_no_variance` read `ind_var i md id = None` off
that form, since the masked form belongs to the other rule (note 132.4). No
caller loses generality: the masked form is compared by its own step.

Rejected alternative: let the five theorems conclude sums like their two
sources. Their callers go on to compare all the argument forms pairwise, and a
right summand would have to be refuted at each of them by the same reading of
the form; a hypothesis states it once.

Old and new text (the only difference is the added hypothesis):
`parameterized_constructor_arguments_convert_with_lets`, old:

```coq
Theorem parameterized_constructor_arguments_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```

new:

```coq
Theorem parameterized_constructor_arguments_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  ind_var ind md id = None ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```
`parameterized_constructor_arguments_convert`, old:

```coq
Theorem parameterized_constructor_arguments_convert
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```

new:

```coq
Theorem parameterized_constructor_arguments_convert
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  ind_var ind md id = None ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```
`parameterized_constructor_arguments_convert_at_prop_variable_with_lets`, old:

```coq
Theorem parameterized_constructor_arguments_convert_at_prop_variable_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U proposition fallback} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  option_map decl_body (nth_error Γ proposition) = Some None ->
  typing Σ Γ (tRel proposition) (tSort sProp) ->
  typing Σ Γ fallback (tRel proposition) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```

new:

```coq
Theorem parameterized_constructor_arguments_convert_at_prop_variable_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U proposition fallback} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  ind_var ind md id = None ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  option_map decl_body (nth_error Γ proposition) = Some None ->
  typing Σ Γ (tRel proposition) (tSort sProp) ->
  typing Σ Γ fallback (tRel proposition) ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```
`parameterized_constructor_arguments_convert_prop_with_lets`, old:

```coq
Theorem parameterized_constructor_arguments_convert_prop_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U P p} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  typing Σ Γ P (tSort sProp) -> typing Σ Γ p P ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```

new:

```coq
Theorem parameterized_constructor_arguments_convert_prop_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U P p} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  ind_var ind md id = None ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  typing Σ Γ P (tSort sProp) -> typing Σ Γ p P ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```
`prop_constructor_arguments_convert_with_lets`, old:

```coq
Theorem prop_constructor_arguments_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  id.(ind_sort) = sProp ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```

new:

```coq
Theorem prop_constructor_arguments_convert_with_lets
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ) (headInjective : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  id.(ind_sort) = sProp ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  ind_var ind md id = None ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args'.
```
### 133.2 New statements

The chain comparison at a node of a movable cumulative block,
`indV_el_comparison_step`, is the content of the `varP` oracle of
`chain_el_comparison_complete_in` (note 132.6), with the term comparison below
the size of the form as an extra oracle. Its proof: `certified_indV_inv` reads
the left node and a chain from it to the left type; `ind_chain_core_right`
(from `chain_core_right`, the injectivity statement, `deep_ind_agreement_left`
and `ind_chain_of_ctx_inst`) reads on the right a node of the same block with
an instance related by the variance and arguments related by
`ind_args_chain`; the masks are equal by `masked_instance_cmp_eqb`, the
converse of `masked_instance_eqb_cmp`; the argument forms are equal by
`indV_args_comparison`.

`indV_args_comparison` walks the declared telescope. A sort entry is compared
by the chain oracle, an entry that is neither a sort nor an arity by the term
oracle at the conversion the entry chain gives. For an arity entry the form
is the body of the eta expansion under a fresh variable, while the arity
clause of `entry_chain` only speaks of arguments typed in the ambient
context. The lemma therefore also takes the family of entry chains in every
one variable extension of the context, on the lifted arguments, and uses it
at `tRel 0`. `indV_el_comparison_step` produces that family by weakening the
chain between the two core nodes and applying `ind_chain_core_right` again in
the extended context, where a node is still a weak head normal form.

Rejected alternative: change the arity clause of `entry_chain` to quantify
over context extensions. That changes the content of `ind_injective_irr`, hence
of `dtca_Ind_irr` in `DeepTypeCtorInjStatement`, beyond what the hard rules
allow, and it is not needed.
```coq
Lemma masked_instance_cmp_eqb v u u' :
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  normal_form_eqb Σ (masked_instance v u) (masked_instance v u') = true.
```
```coq
Lemma chain_bridge {Γ Δ X Z} :
  normal_ctx_bridge Σ Γ Δ -> Chain Σ Δ X Z -> Chain Σ Γ X Z.
```
```coq
Lemma args_chain_bridge {Γ Δ u u' s s' tel args args'} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  args_chain Σ Δ u u' s s' tel args args' ->
  args_chain Σ Γ u u' s s' tel args args'.
```
```coq
Lemma app_head_chain {Γ na sA sB A l f g y} :
  convSpec0 typing Σ Γ f g (tProd na sA sB A (tSort l)) ->
  typing Σ Γ y A ->
  Chain Σ Γ (tApp na sA sB A (tSort l) f y) (tApp na sA sB A (tSort l) g y).
```
```coq
Lemma indV_args_comparison {k} u u' (tel : context) :
  el_comparison_below Σ k -> term_comparison_below Σ k ->
  forall pre s s' Γ Δ args args' n m,
    normal_ctx_bridge Σ Γ Δ ->
    movable_tel pre tel = true ->
    (forall j l, nth_error pre j = Some (tSort l) ->
       ∑ x x', (nth_error s j = Some x) × (nth_error s' j = Some x') ×
         Chain Σ Γ x x') ->
    args_chain Σ Γ u u' s s' tel args args' ->
    (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
       args_chain Σ (Γ ,, vass na so X) u u' (map (lift0 1) s) (map (lift0 1) s') tel
         (map (lift0 1) args) (map (lift0 1) args')) ->
    deep_args Σ Γ args (subst_telescope s 0 (subst_instance u tel)) n ->
    deep_args Σ Δ args' (subst_telescope s' 0 (subst_instance u' tel)) m ->
    nf_size (el_args u tel n) < k ->
    normal_form_eqb Σ (el_args u tel n) (el_args u' tel m) = true.
```
```coq
Lemma ind_chain_core_right (normalizes : DeepNormalizationIn Σ)
    (injective : DeepTypeCtorInjStatement Σ) {Δ i u args md id v T S S'} :
  typing Σ Δ (tInd i u args) (tSort S) ->
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  typing Σ Δ T (tSort S') -> whnf Σ Δ T -> Chain Σ Δ (tInd i u args) T ->
  ∑ u' args', (lift_core T = tInd i u' args') ×
    cmp_universe_instance_variance (eq_universe Σ) v u u' ×
    ind_args_chain Σ Δ md id u u' args args'.
```
```coq
Lemma deep_type_whnf_indV_parts {Γ i u args m S} md id v :
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  deep_type_whnf Σ Γ (tInd i u args) m S ->
  ∑ nargs sx,
    (m = nfIndV i sx (masked_instance v u)
       (el_args u (ind_declared_telescope md id) nargs)) ×
    deep_args Σ Γ args (List.rev (ind_telescope md id u)) nargs.
```
```coq
Lemma deep_type_whnf_core_indV {Γ B m S i u args} md id v :
  lift_core B = tInd i u args ->
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  deep_type_whnf Σ Γ B m S ->
  ∑ nargs sx,
    (nf_strip_up m = nfIndV i sx (masked_instance v u)
       (el_args u (ind_declared_telescope md id) nargs)) ×
    deep_args Σ Γ args (List.rev (ind_telescope md id u)) nargs.
```
```coq
Theorem indV_el_comparison_step (normalizes : DeepNormalizationIn Σ)
    (injective : DeepTypeCtorInjStatement Σ) {i s0 mi ma} :
  el_comparison_below Σ (nf_size (nfIndV i s0 mi ma)) ->
  term_comparison_below Σ (nf_size (nfIndV i s0 mi ma)) ->
  forall Γ Δ A B m s s',
    normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ -> whnf Σ Δ B ->
    deep_type_whnf Σ Γ A (nfIndV i s0 mi ma) s -> deep_type_whnf Σ Δ B m s' ->
    Chain Σ Γ A B ->
    normal_type_el_eqb Σ s (nfIndV i s0 mi ma) s' m = true.
```
```coq
Lemma deep_normal_whnf_construct_plain_no_variance Γ t A nA s i k u nargs md id cd :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal_whnf Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ind_var i md id = None.
```
```coq
Lemma deep_normal_construct_plain_no_variance {Γ t A nA s i k u nargs md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ind_var i md id = None.
```
```coq
Lemma plain_constructor_instances
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {Γ i k k' u u' args args' md id cd T} :
  declared_constructor Σ (i, k) md id cd -> ind_var i md id = None ->
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i k' u' args') T ->
  cmp_universe_instance (eq_universe Σ) u u'.
```
### 133.3 Proofs adjusted with no statement change

`normal_whnf_record_form`, `nonrecord_ind_type_positive`,
`relevant_ind_type_sort`, `el_gen_sorts_eqb_steps`,
`inductive_typed_term_canonical_type_no_confusion`, the tactic
`whnf_inductive_type_of_head`, `cofix_whnf_positive_type`,
`proof_form_type_irrelevant` and the primitive inversion gain the cases of the
masked forms (`dn_type_indV`, `dn_normal_constructV`, the `nf_up` form of a
lifted type); `construct_nonrecord_field_comparison_step` and the five
constructor comparison steps use `plain_constructor_instances`.

### 133.4 What is not verified

The comparison induction (`PCUICNormalComparisonInduction.v`) does not yet
use `indV_el_comparison_step`; the type comparison step for the masked
inductive form and the completeness of the masked constructor form are not
written.

## 134. Coinductive blocks are not movable; completeness wiring for the masked forms (decided, to review, 2026-11-12)

### 134.1 Counterexample: the constructor rule against `CoinductiveConstructorInjectivity`

Found while porting the constructor dispatch of
`PCUICNormalComparisonInduction.v`. The open assumption
`CoinductiveConstructorInjectivity` (a field of
`DeclarativeComparisonInjectivity`, hypothesis of the completeness roots)
states, text unchanged:

```coq
coinductive_constructor_arguments :
  forall Γ i k k' u u' args args' md id cd T,
    declared_constructor Σ (i, k) md id cd ->
    isCoFinite md.(ind_finite) = true -> eta_record id = false ->
    is_relevant typing Σ Γ T ->
    convSpec0 typing Σ Γ (tConstruct i k u args) (tConstruct i k' u' args') T ->
    (k = k') × All2 (fun a b => ∑ A, convSpec0 typing Σ Γ a b A) args args';
```

It concludes the conversion of ALL arguments, parameters included. With the
definition of `ind_movable` up to commit `a4cea7229`, a coinductive block
could be movable, and the assumption was then false in such an environment:

```coq
CoInductive T@{u} (A : Type@{u}) : Type@{max(u,1)} := c : T A.   (* u irrelevant *)
```

At `u := 0`, `u' := 1` both nodes `T@{0} A` and `T@{1} (tUp 0 1 A)` live in
`Type@{1}`; `conv_up_Ind` gives
`tUp 1 1 (T@{0} A) =s T@{1} (tUp 0 1 A)`, and the identity lift rule gives
`tUp 1 1 (T@{0} A) =s T@{0} A`. So `c@{1} (tUp 0 1 A)` is typed at
`T@{0} A` by `type_Conv`, and `conv_Construct_irr` (no field, empty walk)
gives `c@{0} A =s c@{1} (tUp 0 1 A) : T@{0} A`. The assumption would then
give a type at which `A` and `tUp 0 1 A` are convertible, hence both typed;
but `A : Type@{0}` and `tUp 0 1 A : Type@{1}`, and typing is unique up to
`Chain`. The proved finite analogue already reflects this:
`constructor_parameters_convert` concludes a sum (note 132.6).

This is a STOP condition of the task (an open assumption contradicted by a
rule). It is resolved here without touching the assumption text and without
a new hypothesis, by narrowing movability.

### 134.2 Decision: `ind_movable` is false on a coinductive block

OLD (`PCUICCumulativitySpec.v`):

```coq
Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  if eta_record idecl then false else
  match idecl.(ind_projs) with
  | [] => movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
    && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
    && forallb (ctor_movable (match idecl.(ind_indices) with [] => true | _ => false end)
         i mdecl) idecl.(ind_ctors)
  | _ :: _ => false
  end.
```

NEW: one more test after the eta test, the rest unchanged:

```coq
  if eta_record idecl then false else
  if isCoFinite mdecl.(ind_finite) then false else
  match idecl.(ind_projs) with ...
```

New lemma `ind_movable_finite : ind_movable i mdecl idecl = true ->
isCoFinite mdecl.(ind_finite) = false`.

Consequences: a coinductive block with a variance has `ind_var = None`, so
it behaves exactly as a block with no variance (no `conv_up_Ind`, no
`conv_Construct_irr`, plain normal forms). Lean has no coinductive type, so
nothing of the target is lost. This narrows notes 126, 130 and 131; it does
not widen anything.

Rejected alternatives:
- Changing the text of `coinductive_constructor_arguments` to conclude a
  sum, or only the fields: forbidden, the text of the open assumptions stays.
- Keeping coinductive blocks movable and adding a hypothesis to the
  completeness roots excluding them: a root would gain a hypothesis.
- Restricting only `conv_Construct_irr` to finite blocks and keeping
  `conv_up_Ind` for coinductive ones: sound as far as I can see, but it would
  need a second movability predicate and the masked constructor form would
  have to be dropped for these blocks only; not needed by the target.

### 134.3 Statements changed for the masked inductive form in the completeness induction

`PCUICNormalComparisonSteps.v`:
- `canonical_type_head` gains the constructor
  `cth_inductiveV i s m a : canonical_type_head (nfIndV i s m a)`.
- New `type_indV_declarative_comparison_step`:

```coq
Theorem type_indV_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ)
    {k Γ Δ A B i s0 mi ma m s s' R} :
  el_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfIndV i s0 mi ma) s -> deep_type Σ Δ B m s' ->
  convSpec0 typing Σ Γ A B (tSort R) ->
  nf_size (nfIndV i s0 mi ma) <= k ->
  normal_form_eqb Σ (nfIndV i s0 mi ma) m = true.
```

`PCUICNormalComparisonInduction.v`:
- `el_comparison_below_of_type`. OLD:
  `forall bound, type_comparison_below Σ bound -> el_comparison_below Σ bound`.
  NEW: `forall bound, type_comparison_below Σ bound ->
  term_comparison_below Σ bound -> el_comparison_below Σ bound`. The node
  oracle `varP` of `chain_el_comparison_complete_in` is now the real
  `indV_el_comparison_step` (note 133.2), which compares the non type
  arguments of a node with the term oracle. Every caller had the term oracle
  at the same bound in scope.
- `lifted_type_comparison_step` gains the same hypothesis
  `term_comparison_below Σ bound` after the type oracle.
- `comparison_term_shape`, `certified_type_shape`: the masked inductive
  form is a canonical type head; a lift over it is the masked form again
  (`nf_up`).

Rejected alternative: proving the node comparison with the type oracle
only. The arguments of a node that are not types (indices, parameters of a
closed type) are terms, and their forms can only be compared by the term
oracle.

### 134.4 Not verified at the time of writing

The constructor dispatch (`certified_comparison_constructor_shape`,
`term_comparison_below_successor`) for the masked constructor form, and the
rest of pcuic after the change of `ind_movable`, are not yet compiled.

### 134.5 The constructor rule on a block with a variance that is not movable (added 2026-11-12)

`conv_Construct_irr` is guarded by `mdecl.(ind_variance) = Some v`, not by
`ind_var`. Question: on a block with a variance that is NOT movable (a
coinductive block after 134.2, a record, a telescope with a let, ...), can
the rule relate two constructors whose parameters are not convertible, and
so contradict `coinductive_constructor_arguments` again?

Answer: no, under the injectivity and normalization assumptions that the
roots using `coinductive_constructor_arguments` already have. The argument
is a theorem of the tree, compiled with pcuic
(`Conversion/PCUICConstructorObserver.v`):

```coq
Theorem constructor_parameters_convert (injective : DeepTypeCtorInjStatement Σ) (hNorm : DeepNormalizationIn Σ)
    {Γ ind ctor ctor' md id cd cd' u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  declared_constructor Σ (ind, ctor') md id cd' ->
  convSpec0 typing Σ Γ (tConstruct ind ctor u args) (tConstruct ind ctor' u' args') U ->
  All2 (fun a b => ∑ T, convSpec0 typing Σ Γ a b T)
    (firstn md.(ind_npars) args) (firstn md.(ind_npars) args') +
  (∑ v, ind_var ind md id = Some v).
```

Reading: the two constructors are typed at `U` (premises of the rule, or
`conv_typing`), each has its principal type `tInd ind u (pars ++ idx)`,
`tInd ind u' (pars' ++ idx')`, and typing is unique up to `Chain`, so the two
nodes are related by a chain. `DeepTypeCtorInjStatement` then gives one of
two agreements: `dtca_Ind` (instances equal for `eq_universe`, arguments
convertible, hence the parameters), or `dtca_Ind_irr`, whose premise is
`ind_var i mdecl idecl = Some v`. On a block that is not movable `ind_var`
is `None`, the second summand is empty, and the parameters are convertible.
On such a block the rule therefore only relates constructors that
`conv_Construct` relates up to the irrelevant levels of the instance, and
whose parameters are convertible; the conclusion of
`coinductive_constructor_arguments` (all arguments convertible) is not
contradicted: the fields are convertible by the last premise of the rule.

What this is NOT: a proof without assumptions. Without
`DeepTypeCtorInjStatement` nothing in the tree excludes a chain between two
nodes of a non movable block at different instances; that is the content of
the assumption, as for every other type former. So the consistency of
`coinductive_constructor_arguments` with the rule rests on the injectivity
assumption, next to which it is used (I did not check every
user of `DeclarativeComparisonInjectivity` for a `DeepTypeCtorInjStatement`
hypothesis in scope; the argument above is by reading
`constructor_parameters_convert`, which is compiled, not by a new proof).

Decision: the premise `ind_movable i mdecl idecl = true` is NOT added to
`conv_Construct_irr`. Reasons: it is not needed for the point above; the
rule takes no `ind_movable` test today, and its users (the pcuic metatheory
files, `Conversion/PCUICFieldRetyping.v`, the set model case of
`ModelSound.v`, the renaming case of `NestedInductiveRenamingTyping.v`) build
or consume it at `ind_variance = Some v`.
If the reviewer prefers the rule to be visibly dead on non movable blocks,
the premise can be added at the cost of threading `ind_var` through those
users; with it the rule would still have typed instances (any movable
block).

## 135. Completeness of the masked constructor form: field theorems, form generalization, dispatch (decided, to review, 2026-11-12)

Amends note 133.1 and completes note 134.4. Files:
`pcuic/theories/Conversion/PCUICNormalComparisonSteps.v`,
`PCUICNormalComparisonInduction.v`, `PCUICErasureNormalDeterminism.v`.
No root statement changes and no assumption text changes.

### 135.1 Field theorems (amends 133.1)

Note 133.1 gave five internal argument theorems the hypothesis
`ind_var ind md id = None`. The masked constructor comparison needs the
conversion of the FIELDS of a cumulative block, which those theorems proved
on the way without using that hypothesis. They are now split.

New, with no variance hypothesis, all concluding

```coq
All2 (fun a b => ∑ T, convSpec0 typing Σ Γ a b T)
  (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args')
```

- `parameterized_constructor_fields_convert_with_lets`
- `parameterized_constructor_fields_convert_at_prop_variable_with_lets`
- `parameterized_constructor_fields_convert_prop_with_lets`
- `prop_constructor_fields_convert_with_lets`

Their other hypotheses are those of the argument theorems they come from
(declared constructor, relevance, finiteness, no eta, allowed elimination,
the conversion of the two constructor nodes at the same tag).

Kept with the statement of note 133.1 (hypothesis `ind_var ind md id = None`,
conclusion on all of `args`), now derived from the field theorem,
`constructor_parameters_convert` and `All2_app`:
`parameterized_constructor_arguments_convert_with_lets`,
`parameterized_constructor_arguments_convert`,
`prop_constructor_arguments_convert_with_lets`.

Deleted (their content is the field theorems of the same name):
`parameterized_constructor_arguments_convert_at_prop_variable_with_lets`,
`parameterized_constructor_arguments_convert_prop_with_lets`.

Rejected: keeping only the argument theorems and concluding a sum. The
masked case needs the fields and has no use for the parameters, which do
not convert in a cumulative block (note 129).

### 135.2 Statements generalized from the plain form to any instance form

Old: stated on `nfConstruct i k (normal_instance u) args`. New: stated on
`nfConstruct i k X args` for an arbitrary form `X` (the binder `u` is
renamed `X`, nothing else changes). Their proofs only need a reduction to a
typed constructor node, given for both forms by the new

```coq
Lemma deep_normal_construct_form_cases {Γ t A nA s i k X Y} :
  deep_normal Σ Γ t (nfConstruct i k X Y) A nA s ->
  (∑ u, X = normal_instance u) + (∑ X', X = nfCons nfNil X').

Lemma deep_normal_construct_head_certificate {Γ t A nA s i k X Y md id cd} :
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k X Y) A nA s ->
  ∑ u args md' id' cd' T,
    deep_red_term Σ Γ t (tConstruct i k u args) T s ×
    declared_constructor Σ (i, k) md' id' cd' ×
    typing Σ Γ (tConstruct i k u args) T.
```

Generalized in `PCUICNormalComparisonSteps.v`:
`parameterized_constructor_neutral_normal_forms_no_confusion`,
`indexed_constructor_neutral_normal_forms_no_confusion`,
`finite_constructor_cofix_normal_forms_no_confusion`.

Generalized in `PCUICNormalComparisonInduction.v`:
`nonrecord_constructor_whnf_positive_type_core`,
`nonrecord_constructor_whnf_positive_type`,
`nonrecord_constructor_positive_reduct`,
`nonrecord_constructor_proof_normal_forms_no_confusion`,
`nonrecord_constructor_lambda_normal_forms_no_confusion`,
`nonrecord_constructor_record_normal_forms_no_confusion` (the constructor
side only; the record side keeps `normal_instance u`),
`coinductive_constructor_neutral_bridge_no_confusion`,
`neutral_coinductive_constructor_bridge_no_confusion`,
`coinductive_constructor_cofix_bridge_no_confusion`,
`cofix_coinductive_constructor_bridge_no_confusion`,
`observable_constructor_neutral_bridge_no_confusion`,
`neutral_observable_constructor_bridge_no_confusion`,
`cofix_finite_constructor_bridge_no_confusion`,
`constructor_whnf_relevance_core`, `constructor_whnf_relevance`,
`constructor_normal_relevance`,
`prim_nonrecord_constructor_normal_forms_no_confusion`,
`nonrecord_constructor_prim_normal_forms_no_confusion`.

Also: the shape constructor

```coq
(* old *) ccs_nonrecord i k u args md id cd : .. ->
  comparison_constructor_shape (nfConstruct i k (normal_instance u) args)
(* new *) ccs_nonrecord i k X args md id cd : .. ->
  comparison_constructor_shape (nfConstruct i k X args)
```

and `unobserved_constructor_normal_head n`, old
`exists i k u args md id cd, n = nfConstruct i k (normal_instance u) args /\ ..`,
new `exists i k X args md id cd, n = nfConstruct i k X args /\ ..`. This
predicate is internal and still proved empty
(`unobserved_constructor_normal_head_impossible`).

Rejected: a second family of lemmas for the masked form. The proofs are
identical once the head certificate is shared.

### 135.3 New statements of the dispatch

```coq
Theorem plain_masked_constructor_forms_no_confusion
Theorem masked_plain_constructor_forms_no_confusion
```

A plain form against a masked form of two converted terms is absurd: the
conversion gives the same inductive (`converted_constructor_inductives`),
the plain form gives `ind_var = None`
(`deep_normal_construct_plain_no_variance`), the masked form `Some`.

```coq
Theorem masked_constructor_normal_forms_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t w i j k l X Y X' Y' md id cd A B nA mA s s' T} :
  el_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (nfCons nfNil X) Y) A nA s ->
  deep_normal Σ Δ w (nfConstruct j l (nfCons nfNil X') Y') B mA s' ->
  convSpec0 typing Σ Γ t w T ->
  nf_size (nfConstruct i k (nfCons nfNil X) Y) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (nfCons nfNil X) Y)
    (nfConstruct j l (nfCons nfNil X') Y') = true.
```

Proof outline: both sides reduce to typed constructor nodes of the same
block; the block is movable, hence finite (note 134) and relevant, hence
covered by the observers, which give equal tags and converted FIELDS
(135.1); the masks agree because the conversion gives either equal
instances or instances related along the variance
(`converted_constructor_instances`); the node types are related by a
`Chain` (unicity of typing on both nodes and the common type of the
conversion) and are compared by the el oracle; the fields by the term
oracle. This is where the form chosen in note 132.4 (mask, node type under
`nfEl`, fields only) is used: parameters are never compared.

`term_comparison_below_successor` splits the constructor against
constructor leaf on `deep_normal_construct_form_cases` of both sides: plain
and plain as before, the two mixed cases absurd, masked and masked by the
theorem above. The coinductive leaf and the prop and parameterized leaves
obtain their instance equality from `plain_constructor_instances`.

### 135.4 Record sites of `PCUICErasureNormalDeterminism.v`

The two uses of `type_ctor_inj_ind_injective` after `chain_ind_collapse`
became `chain_ind_agree` (note 132.6), a sum; the variance summand is
refuted because the block is an eta record or has projections, and such a
block is not movable (`ind_movable_no_eta`, `ind_movable_no_projs`). The
call of `el_comparison_below_of_type` passes the term oracle (note 134.3).

### 135.5 Verified and not verified

Verified by compiling: `PCUICNormalComparisonSteps.v` and
`PCUICNormalComparisonInduction.v`. Not verified when this note was
written: `PCUICErasureNormalDeterminism.v` and the files after it,
safechecker, setmodel.

### 136. Erasure determinism for the masked forms (decided, to review, 2026-11-12)

File `pcuic/theories/Conversion/PCUICErasureNormalDeterminism.v`. No root statement
changes; every statement below is internal to the file.

**136.1 Statements changed.**

- `type_whnf_peel_base`, `type_whnf_peel`, last component.
  Old: `forall eqf phi sx x, el_gen eqf phi sx x s' m = el_gen eqf phi sx x s0 m0`.
  New: `forall phi sx x, normal_type_el_eqb phi sx x s' m = normal_type_el_eqb phi sx x s0 m0`.
  Reason: the lifted type rule yields `nf_up`, and `el_gen_nf_up_r` is stated for
  `normal_type_el_eqb` only.
- `type_ind_erasure`, `normal_ind_erasure` gain the premise `ind_var i md id = None`
  (the premise of `dn_type_ind` and `dn_normal_ind` since note 127).
- `normal_construct_erasure` gains the premise `ind_var i md id = None`
  (the premise of `dn_normal_construct`, note 132.4).
- `type_whnf_core_form` (concluded `nf_el_core n = true`) is replaced by
  `type_whnf_form_cases`, concluding
  `(nf_el_core n = true) + (∑ i s0 m a, n = nfIndV i s0 m a)`; the old conclusion is
  false at a node of a cumulative block.
- `type_up_erasure`, `normal_up_erasure`, `normal_at_up_erasure`: the form
  `nfUp s s' nA` becomes `nf_up s s' nA`, as in the rules.

**136.2 New statements.** `nf_up_core s s' n : nf_el_core n = true -> nf_up s s' n = nfUp s s' n`;
`type_indV_erasure`, `normal_indV_erasure` (premise `ind_var i md id = Some v`, forms
`nfIndV i id.(ind_sort)@[u] (masked_instance v u) (el_args u (ind_declared_telescope md id) nargs)`);
`normal_constructV_erasure` (premises of `dn_normal_constructV`; the node type forms are
compared by `chain_computational_type_el` on the chain given by unicity of typing, the
mask by reflexivity since erasure keeps instances, the fields by `nf_skipn_eqb`).
All three are added to the dispatch of `erasure_normal_determinism`.

**136.3 Proofs adjusted, no statement change.** `chain_type_class` and `dtca_class`
(third `lagree` case, `lift_pair` case); `sort_chain_sort`; `neutral_code_sort`; the
record eta lemma and the projection lemma use `chain_ind_agree` and refute the
variance summand by `ind_movable_no_eta`, `ind_movable_no_projs`;
`neutral_case_irrel_erasure` and `neutral_case_empty_erasure` build the certificate of
the scrutinee type by `dn_type_indV` when the block has a variance;
`chain_computational_type_el` passes the term oracle (note 134.3).

**136.4 Rejected.** Keeping `type_whnf_core_form` with a hypothesis `ind_var = None`:
its users have no declaration in scope.

**136.5 Verified by compiling:** the file. Not verified at the time of writing:
safechecker, setmodel.

### 137. Movability extended to arity fields: amends note 130 (decided, to review, 2026-11-12)

Implements the ruling "126 should be extended to arity": a constructor field whose type
is an arity parameter applied to a term built from earlier fields, as the second field
`P x` of `sigT`, `ex`, `sig`.

**137.1 Old text** (`pcuic/theories/PCUICCumulativitySpec.v`, `field_ok`):

```
Definition field_ok own i mdecl k ty : bool :=
  (closedn k ty && closedu 0 ty)
  || match ty with
     | tRel j => Nat.leb k j && (parameter j - k is declared at a sort)
     | _ => own && own_occurrence i mdecl k ty
     end.
```

**New text.** A new disjunct `arity_field_ok mdecl k ty` between the first and the match:

```
Definition arity_field_ok mdecl k ty : bool :=
  match ty with
  | tApp na sA sB (tRel jA) (tSort l) (tRel jP) x =>
    closedn k x && closedu 0 x && Nat.leb k jP &&
    match nth_error mdecl.(ind_params) (jP - k) with
    | Some d =>
      match d.(decl_type) with
      | tProd na' sA' sB' (tRel j) (tSort l') =>
        eqb na na' && eqb sA sA' && eqb sB sB' && eqb l l'
        && Nat.eqb jA (k + ((jP - k) + 1 + j))
        && Nat.ltb ((jP - k) + 1 + j) #|mdecl.(ind_params)|
      | _ => false
      end
    | None => false
    end
  | _ => false
  end.
```

Reading: under `k` fields the head `tRel jP` is a parameter declared at
`tProd na sA sB (tRel j) (tSort l)` (an arity over an earlier parameter, the shape
`entry_movable` already admits for parameters, note 126), the annotations of the
application are literally those of that declared type, the domain annotation `tRel jA`
is that earlier parameter seen from the field, and the argument `x` mentions only
earlier fields and no universe of the block.

**137.2 Why it is sound for the constructor walk.** The agreement of two nodes
(`entry_chain`, note 128) already gives, at an arity parameter, a chain between the two
applications at EVERY argument typed in the domain. The argument `x`, after substitution,
is the same term on both sides (it mentions fields only, and the walk keeps the fields),
and it is typed at the domain by inversion of the field's own type. So the field is
retyped by `chain_retype` along that chain. No list of earlier field types is needed
(this simplifies the design sketched before).

**137.3 Statements.** New, in `Conversion/PCUICFieldRetyping.v`: `args_chain_arity_nth`
(the chain of an arity entry at position `m`, at the substitution
`List.rev (firstn m args) ++ s`), `rev_firstn_nth`, `node_arity_chain`.
Changed: `fields_retype` and `ctor_walk_retype` gain, after the hypothesis on sort
parameters, the hypothesis

```
forall m d na sA sB j l, nth_error mdecl.(ind_params) m = Some d ->
  d.(decl_type) = tProd na sA sB (tRel j) (tSort l) -> m + 1 + j < #|mdecl.(ind_params)| ->
  forall x, typing Σ Γ x (nth (m + 1 + j) ps (tRel 0)) ->
  Chain Σ Γ (tApp na sA@[u] sB@[u] (nth (m + 1 + j) ps (tRel 0)) (tSort l@[u]) (nth m ps (tRel 0)) x)
            (tApp na sA@[u'] sB@[u'] (nth (m + 1 + j) ps' (tRel 0)) (tSort l@[u']) (nth m ps' (tRel 0)) x)
```

discharged in `ctor_align_parts` by `node_arity_chain`. `ctor_align_parts` keeps its
statement. No rule of `convSpec0` changes text; `conv_up_Ind` and the constructor rule
apply to more blocks through `ind_movable`.

**137.4 Rejected.** (a) An argument `x` mentioning parameters: the two sides would then
differ and a further chain on `x` would be needed, with no measured need. (b) Comparing
the annotations up to conversion instead of literally: needs a conversion step inside
the chain for no known example. (c) A general application spine `P x y`: `entry_movable`
only admits arities of one argument (note 126).

**137.5 Not movable still:** fields that are applications of a parameter to a parameter,
iterated arities, and everything listed in notes 130 and 131 (primitive and eta records)
and 134 (coinductive blocks).

### 138. First safechecker and set model ports for the cumulative rules (decided, to review, 2026-11-12)

Status: partial. The safechecker does NOT build as a whole yet (see 138.4).

**138.1 Set model, `conv_Construct_irr` (restated rule of note 132).** The case of
`model_sound` (`setmodel/theories/ModelSound.v`) is rewritten for the restated rule. The
interpretation of a constructor reads only the arguments after the parameters
(`ctor_sem mdecl idecl k u v args := ctor_val idecl k (skipn mdecl.(ind_npars) args)`), so the
case takes the semantic equality of `pars ++ fields` and `pars ++ fields'` given by
`conv_ctx_inst_sem`, applies `skipn mdecl.(ind_npars)` to both sides, and concludes by
congruence. No model hypothesis is added; the statement of `model_sound` is unchanged.
Verified: `ModelSound.vo` compiles.

**138.2 Statements changed in `safechecker/theories/pcuic-typechecker/PCUICSafeConversionElChains.v`.**
Two chain related weak head normal types need no longer have convertible cores: the cores
may be two nodes of a movable block (`lagree_var`, note 128).

- `chain_cores`. Old conclusion:
  `normal_sort_eqb Σ c c' = true × conv Γ (lift_core W) (lift_core Z) (tSort c)`.
  New conclusion:
  `(normal_sort_eqb Σ c c' = true × conv Γ (lift_core W) (lift_core Z) (tSort c)) + var_nodes Γ (lift_core W) (lift_core Z)`.
- `stuck_lifts_conversion`. Old conclusion:
  `(normal_sort_eqb Σ s t = true × normal_sort_eqb Σ s' t' = true) × conv Γ X Y (tSort s)`.
  New conclusion: the same, `+ var_nodes Γ X Y`.
- `chain_prod_core_absurd`: statement unchanged, proof covers the new case.

Counterexample to the old texts: `T@{u} (A : Type@{u}) : Type@{u}` movable with `u`
irrelevant; `tUp 0 2 (T@{0} A)` and `tUp 1 2 (T@{1} (tUp 0 1 A))` are stuck lifts convertible
at `Type@{2}` (`conv_up_Ind` twice), with different inner sorts and bodies that live at
different sorts.

Rejected: keeping the old conclusions under a hypothesis `ind_var = None` on the cores;
the callers do not know the head of the core before the case analysis, a sum reads better.

**138.3 Smaller ports (statements unchanged).** `PCUICRecursiveEtaOrder.v`
(`certified_type_eta_accessible`, one more bullet), `PCUICCertifiedComparisonOrder.v`
(`deep_type_whnf_reindex_sort`, bullet for `dn_type_indV`), `PCUICNormalCoreSize.v`
(`el_gen_core`), and the four users of `el_comparison_below_of_type`, which now pass the term
oracle of `joint_comparison_induction` (note 134.3): `UntypedFixCompleteness.v`,
`PCUICNormalCoreSize.v`, `PCUICNormalizationCompleteness.v`, `PCUICSafeConversionElChains.v`.

**138.4 Not done, not verified.** Everything in the safechecker from
`PCUICConversionCongruence.v` on. The node walk lemmas `ind_node_conv_walk_at`,
`ind_node_arguments_moved`, `ind_node_conv_walk` conclude that the arguments of two
convertible nodes convert pairwise; that is false for a movable block when the instances
differ on an irrelevant level (`T@{0} A` and `T@{1} (tUp 0 1 A)` at a common sort). The
checkers compare two nodes by instance equality and a pairwise walk, and two stuck lifts by
their sorts and bodies; both are incomplete for movable blocks, so the ALGORITHMS of the three
checkers must change at such nodes (compare by variance, then walk the declared telescope
comparing sort entries through their lifts to a common sort) before the completeness roots
can be re proved. `ComputationalSoundness.typing_ind_types_comparison` (deleted, note 132.6)
still has five users. The set model renaming files
(`NestedInductiveRenaming.v`, `NestedInductiveRenamingTyping.v`) import safechecker files that
sit behind `PCUICConversionCongruence.v`; `rename_ind_movable` is rewritten as an implication
with the inductive name but is NOT compiled and NOT committed.

## 139. Node arguments at equal instances in the checker lemmas (decided, to review, 2026-11-12)

Status: partial. The files named below compile; the safechecker as a whole
does not yet (first failure `pcuic-typechecker/PCUICSafeConversionView.v`,
line 919).

### 139.1 What changed and why

With `conv_up_Ind` two nodes of a movable block can convert at one sort with
arguments that do not convert (note 138.2). The checker lemmas that read a
conversion of two nodes back into a conversion of their arguments are
therefore false as they stood. The view only reaches its node and
constructor cases after it has decided that the two instances are equal
(otherwise it returns `ViewDeep`), and at equal instances the statements
hold again, for every block. They are restated with that hypothesis.

`safechecker/theories/pcuic-typechecker/PCUICConversionCongruence.v`:

- the section gains the context variable
  `hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥`. Every root of the
  safechecker already carries this assumption, so no root gains a
  hypothesis (to be confirmed by the Print Assumptions gate).
- `ind_node_conv_walk_at`. OLD (at `90a1d5f1e`):
  `(w : wf Σ) (hd : declared_inductive Σ ind md id)
   (hL : typing Σ Γ (tInd ind u args) (tSort s))
   (hR : typing Σ Γ (tInd ind u' args') (tSort s'))
   (hconv : convSpec0 typing Σ Γ (tInd ind u args) (tInd ind u' args') (tSort s)) :
   ∥ conv_ctx_inst .. Γ args args' (List.rev (ind_telescope md id u)) ∥`.
  NEW: the same with one more hypothesis after `hd`,
  `(einst : PCUICEquality.cmp_universe_instance (eq_universe Σ) u u')`.
- `ind_node_arguments_moved`: same extra hypothesis `einst` after `hd`.
- `ind_node_conv_walk` (one instance on both sides): statement unchanged.
- the two uses of the deleted `typing_ind_types_comparison` (note 132.6)
  are replaced by `ind_types_conv` below.

`safechecker/theories/pcuic-typechecker/PCUICConstructorComparison.v`:

- `construct_arguments_conversion_inverse` gains, after `nonproof`,
  `(instances : PCUICEquality.cmp_universe_instance (eq_universe Σ) inst inst')`.
  The fields come from the observers as before; the parameters now come
  from the two declared conclusions, which are chain related through the
  common type and convert at equal instances.

### 139.2 New statements (`PCUICSafeConversionElChains.v`, section with the comparison assumption)

- `app_annot_conv`: one `conv_App` step changing the annotations of an
  application of an arity.
- `args_chain_eq_conv u u' tel`: from `forall l, eq_sort Σ l@[u] l@[u']`, a
  movable telescope, an `args_chain` in `Γ` and in every one variable
  extension of `Γ`, and the two `ctx_inst` typings, concludes
  `conv_ctx_inst` of the two argument lists. Sort entries collapse by
  `chain_conversion_at_sort`; an arity entry is compared by `conv_η_fun`,
  using the chain of the extended context at the fresh variable.
- `ind_nodes_args_chain`: two convertible nodes of a block with a variance
  have chain related arguments, whichever constructor of the agreement
  the injectivity assumption returns.
- `ind_nodes_eq_walk`: two convertible nodes at equal instances have
  `conv_ctx_inst` arguments (every block).
- `typing_types_conv_at_sort`: two types of one term whose sorts agree
  convert (unicity up to a chain, collapsed).
- `ind_types_conv`: two node types of one term at equal instances convert.
  This is what replaces `typing_ind_types_comparison`, whose old statement
  (no hypothesis on the instances) is false now.

### 139.3 Rejected

- A hypothesis `ind_var ind md id = None` on the walk lemmas (tried first):
  the callers cannot discharge it for a movable block at equal instances,
  which is the common case (`list nat` against `list nat`).
- Keeping `PCUICConversionCongruence.v` free of the comparison assumption:
  a chain between two types of one sort is a conversion only through
  completeness of the normal form comparison.

### 139.4 Not done

The comparison of two nodes of a movable block at instances that differ
on an irrelevant level is not implemented in any checker: the view falls
to `ViewDeep` there, and whether its completeness proofs survive is not
known yet. The callers in `PCUICSafeConversionView.v`,
`TemplateConversionSplitTypes.v`, `TemplateConversionSimulations.v` are not
ported.

## 140. The checkers must compare nodes of movable blocks up to irrelevant levels: finding and design (decided, to review, 2026-11-12)

Status: finding and design only. Nothing of this note is implemented. The
safechecker does not compile past
`pcuic-typechecker/PCUICSafeConversionView.v` line 919.

### 140.1 Finding

The executable conversion (`PCUICSafeConversionView.v`, and its twins in
the template and untyped checkers) decides two nodes `tInd i u args`,
`tInd i u' args'`, and two constructors, only at equal instances:

- `type_formers_disagree` (View, about line 4681) REJECTS two nodes whose
  instances differ: `negb (eqb i j && normal_form_eqb Σ (normal_instance
  inst) (normal_instance inst'))`, with the refutation
  `disagreeing_type_formers_refuted`.
- `congruence_ind` and `congruence_construct` (View, about lines 587 and
  600) return `ViewDeep` when `instance_agree` fails.
- `constructor_instance_at_family` (View, about line 2385) states that a
  constructor typed at `tInd ind inst' indices` has its own instance equal
  to `inst'`; used in `PCUICSafeConversionHeadComparison.v` 986,
  `PCUICSafeConversionHeadProgress.v` 590,
  `TemplateConversionSplitTypes.v` 1305.

All three are wrong for a movable block once `conv_up_Ind` is a rule.
Counterexample (reasoned, not run): `T@{u} (A : Type@{u}) : Type@{max(u,5)}`
with `u` irrelevant. `T@{0} A` and `T@{1} (tUp 0 1 A)` both live in
`Type@{5}` and convert there (`conv_up_Ind`, then `conv_up_refl` since the
two sorts of the lift agree). The first function rejects the pair, the
second gives up, and `c@{0} A` is typed at `T@{1} (tUp 0 1 A)` by
`type_Conv`, which refutes the third statement. So the completeness roots
of the checkers (`isconv_term_iff`, `isconv_template_iff`,
`isconv_template_split_total`) cannot be re-proved without changing the
ALGORITHM. No root is weakened by this note; the roots are simply not
re-established yet.

### 140.2 Design (to implement)

1. `type_formers_disagree` on two nodes of one block: look the block up;
   with `ind_var i md id = Some v` compare `masked_instance v inst` and
   `masked_instance v inst'` instead of the full instances. Refutation:
   the injectivity assumption gives equal instances or
   `cmp_universe_instance_variance`, and both give equal masks
   (`masked_instance_cmp_eqb`, note 133).
2. The chain comparison `el_cores` (View, about line 14700) is the place
   where two cores are compared up to lifts. New branch when both cores
   are nodes of one block with `ind_var = Some v`: decide the masks, then
   walk the declared telescope `List.rev (ind_params ,,, ind_indices)`:
   a sort entry recurses in the chain comparison (`el_compare`) on the two
   arguments; an arity entry recurses under one binder on the two
   applications to the fresh variable; any other entry is an ordinary
   conversion request at the left type, the right argument retyped by
   `chain_retype`. Success builds `ind_args_chain` and then the chain by
   `conv_up_Ind` through the join instance (`indV_upper`, note 127).
   Refutation: `chain_cores` now returns `var_nodes` (note 138.2), whose
   `ind_args_chain` gives each entry back. Termination: the certificates
   of the arguments are below the certificate of the node, because the
   masked form `nfIndV i s m (el_args u tel nargs)` contains the argument
   forms (`indV_args_comparison` of note 133 walks exactly this).
3. A comparison of two nodes AT ONE SORT whose masks agree but whose
   instances differ (`congruence_ind` falling to `ViewDeep`): route it to
   the chain comparison of 2 and close by `chain_conversion_at_sort`.
4. Two constructors of a movable block with equal masks: compare the
   FIELDS only (`skipn ind_npars`), conclude by `conv_Construct_irr`
   (both sides are typed at the common type the request carries).
   Refutation by the field theorems of note 135.1.
5. `constructor_instance_at_family`: restate with the mask for a block
   with a variance, and adapt its three users.
6. Certificates built inside checker proofs with `dn_type_ind`,
   `dn_normal_ind`, `dn_normal_construct` need the split on `ind_var`
   (`PCUICCertifiedNormalComputation.v` 236, 253, 256;
   `PCUICNormalization.v` 243, 319, 336;
   `PCUICNormalizationCompleteness.v` 313;
   `UntypedGlobalCompleteness.v` 516).

### 140.3 Rejected

- Leaving the checker incomplete on movable blocks: the completeness
  roots would need a hypothesis "no block has a variance", which weakens
  them.
- Making the view compare the arguments of two nodes at one sort directly
  by conversion: false, as the counterexample shows.

## 141. The instance premise of `dn_iota` is masked on a movable block (decided, to review, 2026-11-12)

This is the relaxation announced in notes 129.3 and 132.5. It changes one
premise of one declarative rule; no root statement and no open assumption
changes.

### 141.1 What changed and why

A match whose scrutinee is a constructor built at a lower instance of a
movable block (`ind_var = Some v`) is well typed: the scrutinee
`tConstruct i k u args` stands at `tInd i p.(puinst) ..` by
`conv_up_Ind`, where `u` and `p.(puinst)` differ at irrelevant levels
only. The old premise demanded equal instances, so such a match had no
normal derivation, and the normalization assumption would have been
false on it.

Old premise of `dn_iota` (`pcuic/theories/Conversion/PCUICDeepNormal.v`):

    normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true

New premise:

    iota_instance_eqb Σ ci.(ci_ind) mdecl idecl u p.(puinst) = true

with the new definition, in the same file:

    Definition iota_instance_eqb {cf} (Σ : global_env_ext) (i : inductive)
        mdecl idecl (u u' : Instance.t) : bool :=
      match ind_var i mdecl idecl with
      | Some v => normal_form_eqb Σ (masked_instance v u) (masked_instance v u')
      | None => normal_form_eqb Σ (normal_instance u) (normal_instance u')
      end.

For a block with `ind_variance = None` (all Lean blocks), and for any
block that is not movable, `ind_var` is `None` and the premise is the old
one, unchanged. The old premise implies the new one
(`iota_instance_eqb_of_normal`), so every derivation built before is
still built.

Soundness of the certified rule does not use this premise: `C.dn_iota`
carries the typing of the scrutinee and of the match, and
`iota_step_comparison_injective` reads the instances off the typing
(note 132.6).

### 141.2 Not changed

`dn_proj` keeps the unmasked comparison. A block with primitive
projections is never movable (note 131), so the two comparisons coincide
on it and no relaxation is needed.

### 141.3 Rejected

- Dropping the premise: it would change the rule on a block with no
  variance, and such blocks must behave exactly as before.
- Masking by `ind_variance` in place of `ind_var`: this would relax the
  rule on coinductive blocks and records, which note 134 keeps rigid.

## 142. The instance tests of the conversion view are masked on a movable block (decided, to review, 2026-11-12)

This note implements items 1 and 5 of note 140.2 and the executable side
of note 141. Nothing changes for a block with `ind_var = None`.

### 142.1 The test

New definition in `PCUICSafeConversionView.v`:

```coq
Definition node_instance_eqb (i : inductive) (inst inst' : Instance.t) : bool :=
  match lookup_inductive Σ i with
  | Some (md, id) => iota_instance_eqb Σ i md id inst inst'
  | None => normal_form_eqb Σ (normal_instance inst) (normal_instance inst')
  end.
```

with `node_instance_eqb_of_normal` (the full test implies it) and
`node_instance_eqb_declared` (on a declared block it is
`iota_instance_eqb`, note 141).

### 142.2 Statements changed

`constructor_instance_at_family`, conclusion. Old (false on a movable
block, note 140.1):

```coq
normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true
```

New:

```coq
node_instance_eqb ind inst inst' = true
```

The proof goes through `EC.chain_cores`: its conversion summand gives the
agreement of the type formers (equal instances, or equal masks), its
`var_nodes` summand gives equal masks.

`type_formers_disagree`, case of two nodes. Old:

```coq
negb (eqb i j && normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
```

New:

```coq
negb (eqb i j && node_instance_eqb i inst inst')
```

`disagreeing_type_formers_refuted` keeps its statement and gains the case
`dtca_Ind_irr`, closed by `masked_instance_cmp_eqb`.

`direct_iota_progress` (`PCUICSafeConversionHeadProgress.v`) and
`iota_keeps` (`PCUICErasureNormalDeterminism.v`), hypothesis on the
instances. Old:

```coq
normal_form_eqb Σ (normal_instance inst) (normal_instance p.(puinst)) = true
```

New:

```coq
iota_instance_eqb Σ ci.(ci_ind) md id inst p.(puinst) = true
```

`direct_eliminator_step` tests the same boolean before it fires iota.
The projection step is unchanged (note 141.2).

### 142.3 The chain comparison represents a side by either kind of certificate

`el_represents` asked for a `C.deep_type` certificate of each side. An
argument of a node of a movable block that sits at a sort entry is
certified as a term at a sort (`nj_args`), so the walk of note 140.2
item 2 needs the other kind. Old:

```coq
Definition el_represents (st : el_state) certs : Prop :=
  exists nl nr (l : C.deep_type Σ st.(el_context) st.(el_left) nl st.(el_left_sort))
    (r : C.deep_type Σ st.(el_own) st.(el_right) nr st.(el_right_sort)),
    certs = [pack_comparison_certificate l; pack_comparison_certificate r].
```

New:

```coq
Definition el_side_represents Γ t s (cert : comparison_certificate) : Prop :=
  (exists n (d : C.deep_type Σ Γ t n s), cert = pack_comparison_certificate d) \/
  (exists n nA U (d : C.deep_normal Σ Γ t n (tSort s) nA U),
     Sort.is_sprop U = false /\ cert = pack_comparison_certificate d).

Definition el_represents (st : el_state) certs : Prop :=
  exists l r, certs = [l; r] /\
    el_side_represents st.(el_context) st.(el_left) st.(el_left_sort) l /\
    el_side_represents st.(el_own) st.(el_right) st.(el_right_sort) r.
```

This is internal to the termination measure; no root mentions it.

### 142.4 Rejected

- Keeping the full test in `type_formers_disagree`: it refutes the pair
  of note 140.1, which converts.
- Converting a term certificate at a sort into a type certificate of no
  larger size: fails at a neutral, whose head certificate would be
  counted twice.

## 143. Two nodes of a movable block are compared by a walk of their arguments (decided, to review, 2026-11-12)

This note records the lemmas that carry item 2 of note 140.2 and the shape of the walk
of the conversion view. The lemmas are proved (`PCUICSafeConversionElChains.v`); the walk
of the view is not written yet.

### 143.1 Finding: the argument chain of note 127 does not give back the chain of the nodes

`ind_args_chain Σ Γ md id u u' args args'` states an arity entry at every argument `x`
typed in `Γ`. That clause is not stable under a binder, and the comparison of the forms
(`indV_args_comparison`) needs the argument chain in `Γ` and in every one binder
extension of `Γ`. So the walk decides the pair, for each entry:

```coq
Definition entry_goal Γ u u' s s' ty a a' : Type :=
  entry_chain Σ Γ u u' s s' ty a a' ×
  (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
     entry_chain Σ (Γ ,, vass na so X) u u' (map (lift0 1) s) (map (lift0 1) s') ty
       (lift0 1 a) (lift0 1 a')).
```

and `args_goal` is the same pair for `args_chain`. No statement of pcuic changes.

### 143.2 New lemmas (all new, no statement replaced)

- `ind_nodes_chain`: declared block, `ind_var = Some v`, both nodes sorted, the variance
  comparison of the instances, `ind_args_chain` in `Γ` and under every one binder
  extension, give `Chain Σ Γ (tInd i u args) (tInd i u' args')`. Proof: normalize both
  argument lists, `indV_args_comparison` at the bound of `joint_comparison_induction`,
  `indV_upper` at the sup of the two declared sorts, then the chain through the two lifts.
- `ind_nodes_goal` (a chain of two nodes gives the variance comparison and the
  `args_goal`; the weakened half by weakening the chain and inverting it again with
  `ind_chain_core_right`) and `ind_nodes_goal_chain` (the converse, by `ind_nodes_chain`).
- `args_goal_nil`, `args_goal_cons`, `args_goal_cons_inv`, `args_goal_lengths`.
- Entries: `entry_goal_sort` (from `Chain Σ Γ a a'`), `entry_goal_other` and
  `entry_goal_other_inv` (an entry that is neither a sort nor an arity is a conversion
  at any type of the left argument), `entry_goal_arity` and `entry_goal_arity_inv`:
  an arity entry `tProd na sA sB (tRel j) (tSort l)` is equivalent to

```coq
Definition arity_body Γ u u' s s' na sA sB j l a a' : Type :=
  Chain Σ (Γ ,, vass na sA@[u] (nth j s (tRel 0)))
    (tApp na sA@[u] sB@[u] (lift0 1 (nth j s (tRel 0))) (tSort l@[u]) (lift0 1 a) (tRel 0))
    (tApp na sA@[u'] sB@[u'] (lift0 1 (nth j s' (tRel 0))) (tSort l@[u']) (lift0 1 a') (tRel 0)).
```

  that is, the chain of the two functions applied to the variable, under the binder of
  the left domain (with `j < #|s|`, `j < #|s'|` and the extended context well formed).
- `chain_of_cores`: a chain of two sorted types gives the chain of their cores.

### 143.3 The walk of the view (superseded by note 145.1, which is implemented)

**Superseded 2026-11-12.** The walk is implemented and compiled in the
`pcuic-typechecker` group as described in note 145.1; where the text below
differs from 145.1, 145.1 is what the tree does. The text is kept as the
design it started from.

In `el_cores`, before the test of the core sorts: when both cores are nodes of the same
block with `ind_var = Some v`, test `masked_instance v`, then walk
`ind_declared_telescope md id` with the certificates of the arguments (below the node
certificate, `retained_type_ind_args`): a sort entry recurses in the chain comparison
(the side is represented by its term certificate at the sort, note 142.3); an entry
that is neither a sort nor an arity is an ordinary request at the left type; an arity
entry weak head normalizes both functions (a new loop on the certificate, by
`retained_term_residual`), takes the body certificates of `retained_function_body`
under the binder and recurses in the chain comparison on `arity_body`. Success is
`ind_nodes_goal_chain`, a refutation is `ind_nodes_goal` then the inverse lemma of the
entry. The same walk decides two nodes compared at a sort (item 3).

### 143.4 Rejected alternatives

- A second inductive for a strong argument chain in pcuic: the pair of 143.1 states the
  same thing with the existing `args_chain` and changes no pcuic file.
- Deciding the arity entry at the two functions without the binder (ordinary conversion
  at the left product type): false in general, the two functions have product types at
  different levels and are related only through a chain of their bodies.
- Wrapping the two nodes in lifts to the sup sort and sending an ordinary request: there
  is no certificate for the lifted terms below the certificate of the request.

## 144. The head tags of the conversion view do not separate a lifted node of a movable block from a plain one (decided, to review, 2026-11-12)

Status: finding, and the repair planned for the head rejection stage of
`PCUICSafeConversionView.v`. No root statement and no open assumption
changes. Nothing changes for a block with `ind_var = None`.

### 144.1 Finding

The view rejects two weak head normal values whose heads have different
shapes (`try_origin_head_rejection`). The test compares
`source_head_tag` of the two sides, and its soundness rests on

```coq
Lemma positive_normal_head_tag Γ t n A nA s
  (normal : TypingCertificates.deep_normal_whnf Σ Γ t n A nA s)
  (positive : ∥ declarative_positive_type Σ Γ A ∥) :
  source_head_tag t = form_head_tag n.

Lemma positive_head_tags_agree Γ t u A s ... 
  (head : ∥ whnf Σ Γ t ∥) (head' : ∥ whnf Σ Γ u ∥)
  (converted : ∥ convSpec0 typing Σ Γ t u A ∥) :
  source_head_tag t = source_head_tag u.
```

Both statements are false once `conv_up_Ind` is a rule.

Counterexample (reasoned, not run). Take a movable block
`T@{u} (A : Type@{u}) : Type@{max(u,5)}` with `u` irrelevant, and
`A : Type@{0}`. Let `s` be the sort of `T@{0} A` and `s'` a strictly
higher sort, the sort of `T@{7} (tUp 0 7 A)`. Then

- `t := tUp s s' (tInd T [0] [A])` is weak head normal: the lift over a
  node of a variance block is stuck (note 118). Its source tag is 8
  (`tUp`), and its normal form is `nfIndV T s' m a` (`nf_up` rewrites the
  recorded sort of a masked node and adds no lift, note 127), whose form
  tag is 3. So `source_head_tag t <> form_head_tag n`, at the type
  `tSort s'`, which is positive (`dpt_sort`).
- `u := tInd T [7] [tUp 0 7 A]` is weak head normal with source tag 3, and
  `t` converts with `u` at `tSort s'` by `conv_up_Ind`. So the second
  statement fails as well: tags 8 and 3 on a convertible pair.

Consequence: the head rejection stage would answer `ConvError` on the
convertible pair `(t, u)`, which is unsound for the refutation it
carries. The stage is therefore not kept as it is.

Users of `positive_head_tags_agree`: the head rejection stage of the
view, and `TemplateConversionSplitValues.v` at two sites where one side
is a constructor (tag 4).

### 144.2 Repair (decided)

1. The tag lemma is weakened to what holds. Old conclusion:

   ```coq
   source_head_tag t = form_head_tag n
   ```

   New conclusion:

   ```coq
   source_head_tag t = form_head_tag n \/
   (source_head_tag t = 8 /\ form_head_tag n = 3 /\
    exists i u args md id v, lift_core t = tInd i u args /\
      declared_inductive Σ i md id /\ ind_var i md id = Some v)
   ```

2. `positive_head_tags_agree` gains the hypothesis that the cores of the
   two sides are not two nodes of one movable block,
   `var_pair (lift_core t) (lift_core u) -> False`. With it the proof
   goes: if one side is in the second disjunct, the two forms are equal,
   so the other side has form tag 3 as well, hence is a node or a lifted
   node, of the same block by the comparison of the forms, and the pair
   of cores is a `var_pair`. The two users where one side is a
   constructor discharge the hypothesis by `lift_core (tConstruct ..) =
   tConstruct ..`.
3. A new stage `try_origin_var_cores` runs before the neutral rejection
   and the head rejection. It fires when the request and its origin are
   at sorts, both sides are weak head normal, and the cores of the two
   sides are a `var_pair`. It tests the masks of the two instances, then
   walks the arguments (`PCUICSafeConversionNodeWalk.walk`, note 143) and
   concludes by `ind_nodes_goal_chain`, `chain_core_left`,
   `chain_core_right` and `chain_conversion_at_sort`; a refutation goes
   through `chain_of_cores` and `ind_nodes_goal`. This is item 3 of note
   140.2, and it subsumes the case of two lifted nodes in
   `try_origin_lifts_optional`.
4. The head rejection stage keeps its tag test, and runs only when the
   cores are not a `var_pair` (decided by `var_pair_test`, whose right
   summand becomes `var_pair X Y -> False`).

For a block with no variance `var_pair` never holds, the new stage never
fires, and the head rejection rejects exactly the pairs it rejected
before.

### 144.3 Rejected

- Giving a lifted node of a movable block the source tag 3: the tag is
  read off the head constructor of the term, and a lift over any other
  stuck type must keep tag 8 to be told apart from a node. The tag would
  need the environment and the weak head status of the core.
- Dropping the head rejection: the completeness proof of the view uses
  it to close the pairs of different shapes.

## 145. The view walks the declared telescope of a cumulative block, and compares two of its constructors by their fields (decided, to review, 2026-11-12)

Implements note 143.3 (the walk of the view, until now "designed, not
implemented"), the repair of note 144, and item 4 of note 140.2. No rule of
`cumulSpec0`, no rule of `normal_derivation`, no root statement and no open
assumption text changes in this note. Everything below is in the safechecker,
group `pcuic-typechecker`.

### 145.1 The walk of the view

`PCUICSafeConversionNodeWalk.v`:

- `other_decider` gained one hypothesis. Old text:
  `forall T T' U U' a a', entry_cover a a' T T' U U' -> ∥typing Σ Γ a' T∥ -> option (conversion_result (∥convSpec0 typing Σ Γ a a' T∥))`.
  New text: the same with `relevance_of_sort U = relevance_of_sort U' ->`
  inserted before the result. The walk discharges it by the new lemma
  `instance_sort_relevance v v' l : relevance_of_sort (subst_instance_sort v l) = relevance_of_sort (subst_instance_sort v' l)`.
  Reason: the view compares an ordinary entry through an origin request, and
  an origin stores exactly this equation (`origin_sorts`).
- The section variable `w : wf Σ` became `sw : ∥ wf Σ ∥` (the walk is a
  computation of the view, which only holds the squashed proof).

`PCUICSafeConversionView.v`, Section `ElCompare`:

- `hn_normalize` returns one more component. Old result type:
  `option ({ f : term & (∥C.whred Σ ctx term f∥) * (∥C.whnf Σ ctx f∥) })`.
  New: `option ({ f : term & ((∥C.whred Σ ctx term f∥) * (∥C.whnf Σ ctx f∥)) * (∥convSpec0 typing Σ ctx term f type∥) })`.
  The conversion is composed from the conversions of the head steps; there is
  no general lemma from `C.whred` to a conversion.
- New Section `VarWalk` (parameters `Γ Δ u u' moves B bound small rec cover_small`):
  the three deciders `vw_sort` (a sort entry: the chain comparison `rec` on
  the two arguments), `vw_other` (an ordinary entry: an origin request to
  `later`), `vw_arity` (a product entry: both functions are head normalized by
  `hn_normalize`, then the chain comparison runs under the binder on the eta
  bodies), and `vw_nodes`, which tests the masks
  `normal_form_eqb Σ (masked_instance v u) (masked_instance v u')` and then
  runs `NW.walk` over `ind_declared_telescope md id`. Success is
  `EC.ind_nodes_goal_chain`, refutation is `EC.ind_nodes_goal`.
- `el_cores` gained a last argument
  `recurse : forall st', el_lt st' st -> option (el_result st')`, and its
  branch on a pair of nodes of one movable block (a stub returning `None` in
  the handoff commit) now calls `vw_nodes`.
- New helper lemmas `sort_sorted_nonproof`, `hn_well_founded`,
  `el_side_node_walk`, `value_side_represents`.

### 145.2 The head rejection (repair of note 144)

- `var_pair_test`. Old: `var_pair X Y + (forall Γ, var_nodes Γ X Y -> False)`.
  New: `var_pair X Y + (var_pair X Y -> False)`; new lemma
  `var_nodes_pair : var_nodes Γ X Y -> var_pair X Y`.
- `positive_normal_head_tag`. Old conclusion: `source_head_tag t = form_head_tag n`
  (false, note 144). New conclusion:
  `source_head_tag t = form_head_tag n \/ (source_head_tag t = 8 /\ exists i sx m a, n = nfIndV i sx m a)`.
- `positive_head_tags_agree` gained the hypothesis
  `distinct : var_pair (lift_core t) (lift_core u) -> False`; conclusion
  unchanged.
- New: `strip_lifts`, `whnf_strip_lifts` (a weak head normal lift has no
  nested lift, so `strip_lifts t = lift_core t`), `var_core`,
  `var_core_of_form` (a certificate whose form is `nfIndV i ..` has a node of
  a movable block `i` under its lifts).
- `try_origin_head_rejection` returns `None` when the two lift cores are a
  `var_pair` (it rejected them in the handoff commit whenever one side was
  lifted). Blocks with `ind_variance = None` never form a `var_pair`, so the
  stage is unchanged on them.
- New stage `try_origin_var_cores`, placed in `try_origin_value_heads` after
  `try_head_shapes` and before `try_origin_neutral_rejection`: when the
  problem type and the own type are sorts, both sides are weak head normal
  and the lift cores are a `var_pair`, it runs `vw_nodes` on the cores and
  concludes by `EC.chain_core_left`, `EC.chain_core_right` and
  `chain_conversion_at_sort` (success) or `EC.chain_of_cores` (refutation).
  The branch of `try_origin_lifts_optional` on two lifted nodes of a movable
  block (the second stub) calls it.
- Totality statements that gained the same hypothesis `distinct`
  (`PCUICSafeConversionHeadComparison.v`): `try_origin_head_rejection_total`,
  `failed_head_tags_agree`, `try_origin_lifts_optional_total`. New totality
  lemmas: `hn_normalize_total`, `vw_sort_total`, `vw_other_total`,
  `vw_arity_total`, `vw_nodes_total`, `try_origin_var_cores_total`.
- `origin_positive_own` gained the hypothesis
  `ownCore : lift_core origin_type = origin_type`. It is needed: with
  `dtca_Ind_irr` a positive type `tInd i u args` agrees with
  `tUp s s' (tInd i u' args')`, which is not positive. Both callers hold the
  hypothesis already (the stage that peels a lift from the own type has
  stopped).

### 145.3 Two constructors of a cumulative block (item 4 of note 140.2)

Finding. Before this note the view returned `None` (no answer) on
`tConstruct i k u args` against `tConstruct i k u' args'` when `u` and `u'`
agree only up to the mask: `try_origin_constructor_optional` requires
`instance_agree u u'`. With `constructor_instance_at_family` restated up to
the mask (note 142) the totality lemma `constructor_pair_not_stopped` could
not be proved.

Decision. Not the direct use of `conv_Construct_irr` planned in 140.2, but an
alignment, which needs no new comparison of parameters:

1. New lemma `construct_field_alignment` (`PCUICConstructorComparison.v`),
   from `ctor_node_align` (note 129) and unicity of typing: if
   `tConstruct i k u args : A` and `tConstruct i k u' args' : A` then
   `tConstruct i k u' args'` converts at `A` with
   `tConstruct i k u (firstn npars args ++ skipn npars args')`, and the latter
   has type `A`. The statement has no variance hypothesis.
2. New `try_compare_origin_constructor_var`: it compares
   `tConstruct i k u args` with the aligned right constructor by the ordinary
   walk of the telescope at the ONE instance `u`
   (`try_supported_telescope_result`, `construct_conversion`,
   `construct_arguments_conversion_inverse`, all with the reflexive instance
   comparison), and transports the answer along the alignment
   (`construct_alignment_forward`, `construct_alignment_backward`).
3. The comparator of that walk is new, `try_origin_field_comparator`. It
   differs from `try_origin_prefix_comparator` in two points. An argument
   equal on both sides (`eqb a a'`, which is every parameter after the
   alignment) succeeds by `conv_Refl`. The own certificate of a right field is
   looked up in the right telescope at `u'` by
   `find_retained_field` whose test is
   `eqb a target && eqb (relevance_of_sort wanted) (relevance_of_sort sd)`
   where the old lookup tested `normal_sort_eqb Σ wanted sd`: the stored sort
   of a field depends on the instance, and an origin needs the relevance only.
4. `try_origin_constructor_optional`: when `instance_agree inst inst'`
   succeeds the old route runs, unchanged. When it fails and
   `ind_var ind md id = Some v` the new route runs. Otherwise `None`, as
   before. So a block with `ind_variance = None`, and a variance block that is
   not movable, behave exactly as before.

Statements changed for totality:

- `try_origin_constructor_optional_total`: the hypothesis
  `instances : cmp_universe_instance (compare_universe Σ Conv) inst inst'`
  became
  `instances : cmp_universe_instance (compare_universe Σ Conv) inst inst' \/ exists v, ind_var ind md id = Some v`.
- New: `telescope_arg_pairs`, `telescope_relevance_related`,
  `telescope_field_pairs`, `telescope_relevance_instances`, `mixed_arguments`,
  `find_retained_field_prefix_total`, `find_retained_field_total`,
  `try_supported_prefix_result_total_paired`,
  `try_supported_telescope_result_total_paired`,
  `try_origin_field_comparator_total`, `try_origin_field_telescope_total`,
  `try_compare_origin_constructor_var_total`.

To review. (a) The alignment route is sound on every block, and would also
answer on a block without variance whose two instances differ; it is
restricted to `ind_var = Some v` only to keep the old behaviour elsewhere
(there the instances are equal anyway when both constructors have one type,
by the unmasked `constructor_instance_at_family`). (b) The rule
`conv_Construct_irr` is not used by the view; it stays in the specification
and is used by the normalizer side (`deep_normal_constructV_context_comparison`).

## 146. The template and untyped checkers cannot recompute movability from the erased declaration (decided, to review, 2026-11-12)

### 146.1 What was done

Certificates built in checker proofs now split on `ind_var` (item 6 of note
140.2), in `safechecker/theories/template-cumulativity-checker`:

- `PCUICNormalization.v`: `normalize_term_sort` (node read as a term of a
  sort) builds `dn_normal_indV` when `ind_var ind md id = Some v` and
  `dn_normal_ind` otherwise; `normalize_term_ind` builds
  `dn_normal_constructV` on a movable block (the node type is normalized at
  its own sort `ind_sort@[v]`, test `normal_type_el_eqb`) and
  `dn_normal_construct` otherwise; `normalize_term_head_certificate` has a
  case for `dn_type_indV`.
- `PCUICNormalizationCompleteness.v`: the cases for the var node are added;
  `computational_lift_ind_type` returns the form `nf_up s s' nI` (it was
  `nfUp s s' nI`, which is not the form of a lifted var node).
- `PCUICCertifiedHeadComputation.v`. Old statement, FALSE on a movable block
  (a constructor at instance `u` is typed at the node at `v` as soon as the
  masks agree):

      Lemma certified_constructor_instance Γ ind k u args v indices :
        typing Σ Γ (tConstruct ind k u args) (tInd ind v indices) ->
        normal_form_eqb Σ (normal_instance u) (normal_instance v) = true.

  New statement, with a new lemma `chain_nodes_iota_instance` (two nodes of
  one block related by a chain pass the test of `dn_iota`):

      Lemma certified_constructor_instance Γ ind k u args v indices md id :
        declared_inductive Σ ind md id ->
        typing Σ Γ (tConstruct ind k u args) (tInd ind v indices) ->
        PCUICDeepNormal.iota_instance_eqb Σ ind md id u v = true.

- `TemplateCheckCompleteness.v`: `reconstructed_inductive_conversion` now
  concludes `{s & convSpec0 .. (tInd i u l) (tInd i' u' l') (tSort s)} +
  var_nodes Γ (tInd i u l) (tInd i' u' l')` (it was the first summand alone);
  its only user, the projection case of `TemplateConversionSimulations.v`,
  refutes the second summand with `var_nodes_projection_absurd` (a block with
  projections is never movable).
- `TemplateConversionFoundations.v`: `template_projection_instance_agreement`
  keeps its statement (same refutation).

### 146.2 Finding: where the safechecker stops

`template_iota_instance_agreement` (`TemplateConversionFoundations.v`) is
FALSE with cumulative inductives:

    (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T) :
    (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true

Counterexample: `T@{u} (A : Type@{u}) : Type@{max(u,5)} := c`, variance
`[Irrelevant]`, movable. `match c@{0} A return P with ..` whose predicate is
at instance `[1]` (parameters `tUp 0 1 A`) is well typed, since the scrutinee
`c@{0} A` is typed at `T@{1} (tUp 0 1 A)` by `conv_up_Ind`; the template test
compares `[0]` with `[1]` unmasked and answers `Some false`. The iota step of
the template reducer (`TemplateConversionPartial.v`, the `Relevant` branch)
then refuses to reduce, so the template checker is INCOMPLETE on such a
match, and likewise `neutral_step` (`TemplateConversionTwoContexts.v`) and
the untyped checker (`UntypedConversion.v`) answer `Some false` on two nodes
or two constructors of a movable block with different irrelevant levels.
The roots `isconv_template_split_total`, `isconv_template_iff` and the
untyped roots are therefore not provable until the algorithms compare
MASKED instances. No root was weakened: the files from
`TemplateConversionFoundations.v` on do not compile at this commit.

The masked comparison needs `ind_var` at each such comparison, and
`ind_var` CANNOT be recomputed from the erased Template declaration:

- `ind_movable` reads annotations that the erasure `PCUICToTemplate.trans`
  drops. `entry_movable` accepts a closed entry by `closedn 0 ty && closedu 0
  ty`, and `closedu k (tUp s s' A) = closedu_sort k s && closedu_sort k s' &&
  closedu k A`, while `trans (tUp _ _ A) = trans A`.
- Counterexample: the two blocks `T1@{u} (A : Type@{u}) (x : tUp Set
  Type@{0} nat)` and `T2@{u} (A : Type@{u}) (x : tUp Set Type@{u} nat)`,
  both with variance `[Irrelevant]`. Their erasures are equal up to the
  name. The telescope of `T1` is movable; the entry of `x` in `T2` has a
  universe variable, so `T2` is not movable, `ind_var` is `None`, and no rule
  relates `T2@{0} A x` and `T2@{1} A' x'`. A checker reading only the erased
  declaration answers the same on both, so it is unsound on `T2` or
  incomplete on `T1`.

The same holds for the product annotations `sA sB` compared by
`entry_movable` and `arity_field_ok`, and for `entry_sort_ok` (which could be
read from the binder relevance, but the two others cannot).

### 146.3 Decision (to review), not implemented

The mask is DATA handed to the algorithms, as the universe comparison
already is (parameters, not recomputation):

1. `template_universe_comparison` gains a field
   `template_instance_mask : inductive -> option (list Variance.t)`;
   `neutral_step` (heads `tInd` and `tConstruct`), the iota test of
   `TemplateConversionPartial.v` and their untyped copies compare
   `masked` instances when the field answers `Some v`, and the whole
   instances otherwise. Constant heads (`tConst`) stay unmasked.
2. `template_universes Σ` (the instance the PCUIC facing roots use) sets it
   to `fun i => match lookup_inductive Σ i with Some (md, id) => ind_var i md
   id | None => None end`; `template_exact_universes` sets it to `fun _ =>
   None`.
3. The arguments of two nodes of a movable block erase to terms that the
   existing argument walk already compares with their own inferred types
   on each side (`arguments Γ Δ A B xs ys`), and lifts are erased, so no
   walk of the declared telescope is expected on the Template side. This is
   REASONED, not checked by a proof.
4. Open point for the reviewer: the environment checker
   (`check_template_kernel_environment_*`) starts from a Template
   environment (`template_environment_universes constraints retro quots`)
   and has no PCUIC declaration to read `ind_var` from. Either the mask of
   each block is computed where the block is annotated and checked (the
   annotation search produces the PCUIC declaration, on which `ind_movable`
   is a boolean), and stored next to the constraints, or the erased
   declaration keeps `ind_variance` only when the block is movable. The
   second changes `PCUICToTemplate` and the roundtrip roots, so the first is
   preferred. Nothing of items 1 to 4 is implemented.

Rejected: a Template side copy of `ind_movable` (146.2 shows that it cannot
agree with the PCUIC test); restricting the rule `conv_up_Ind` to blocks
whose erasure determines movability (it would change the specification for
the sake of one checker).

### 146.4 Decision (coordinator, 2026-11-12)

Not a user ruling; the note stays "decided, to review".

- 146.3 is taken as written: the mask is DATA given to the algorithms through
  a new field `template_instance_mask : inductive -> option (list Variance.t)`
  of `template_universe_comparison`. Explicit argument passing only.
- For item 4 (environment checker): the mask of each block is to be computed
  where the block is elaborated and checked, from `ind_var` of the annotated
  PCUIC declaration the checker produces for that block, and carried in the
  checked environment state. It must not be an input trusted from the user
  and must not be recomputed from the erased declaration. The roots
  `check_template_kernel_environment_sound/complete` keep their statements.
  If that is impossible without changing a root statement: stop with a note.

The second point could NOT be carried out: see note 147. Nothing of 146.3 is
implemented at this commit.

Decision (coordinator, 2026-11-12): route B of note 147. The coordinator lifted the clause "must not be recomputed from the erased declaration" of this section; it was the coordinator's own clause, not a user ruling, and note 147 shows it rested on a wrong picture of the environment checker. What stays: the mask is never a trusted input, and no root statement changes. This note stays "decided, to review".


## 147. The environment checker never computes an annotated declaration, so it has no `ind_var` to read; work stopped (decided, to review, 2026-11-12)

Status: STOP note. No code. The safechecker is in the state of the handoff
commit `4badf45e0` (only the `pcuic-typechecker` group compiles).

### 147.1 Finding (read in the code)

The decision 146.4 assumes that the environment checker produces an
annotated PCUIC declaration for each block. It does not.

- The inductive worker has the type
  `direct_inductive_worker := Ast.Env.global_env_ext -> kername ->
  Ast.Env.mutual_inductive_body -> partial (option Ast.Env.mutual_inductive_body)`
  (`template-typechecker/TemplateDirectEnvCheck.v`, line 82).
  `direct_inductive` (`TemplateDirectInductive.v`, line 1083) runs the arity
  stage, the bodies stage and `template_variance_okb`, all on Template
  syntax, and returns the Template block `direct_finished_block signature
  bodies`. `direct_global_declaration` (`TemplateDirectEnvCheck.v`, line 230)
  stores that Template block in the checked prefix and nothing else.
- The PCUIC declaration exists only in the correctness statement, squashed
  and existentially quantified (`direct_inductive_correct`, same file, line
  296):

      | Some checked => ∥ ∑ m,
          on_inductive (lift_typing typing) Σ kn m *
          (trans_minductive_body kn m = Some checked) * (m.(ind_universes) = Σ.2) *
          mutual_inductive_adaptation template_adaptation raw checked * inductive_surface m ∥

  A boolean of the checker cannot be read out of a squashed witness, and the
  state of the checker (`Ast.Env.global_declarations`) has no place for it.
- Every later check runs the conversion at
  `template_prepared_universes prepared retro (template_quot_names_of decls)`
  (line 246 of the same file, and the other callers of `template_prepared_universes` and `template_environment_universes`), a value built from the
  constraints, the retroknowledge and the Template declarations only.

So the mask of 146.3 has exactly three possible sources in the environment
checker: an input, a recomputation from the Template block, or nothing. The
decision 146.4 forbids the first two.

### 147.2 Why this cannot be repaired inside the proofs

With the field `template_instance_mask`, the lemmas of the conversion layer
are stated at `template_universes Σ`, whose mask is `ind_var` read in the
PCUIC environment `Σ`. The environment checker meets them in two ways:

- soundness: the checker runs with some mask `M`, a function of the
  Template prefix; the proof CHOOSES the witness `Σ`; it needs
  `M i = Some v -> ind_var i md id = Some v` in the witness, or the masked
  comparison accepts two nodes that no rule relates;
- completeness: `Σ` is GIVEN, with `trans_global_env Σ = Some raw`; the
  proof needs `ind_var i md id = Some v -> M i = Some v`, or the checker
  rejects a use of `conv_up_Ind`.

The two blocks of note 146.2, `T1@{u} (A : Type@{u}) (x : tUp Set Type@{0}
nat)` and `T2@{u} (A : Type@{u}) (x : tUp Set Type@{u} nat)`, variance
`[Irrelevant]`, have the same erasure up to the name. Both pass
`on_inductive` (reasoned, not run: `type_Up` asks `leq_sort Set Type@{u}`,
true at every `u`; `irr_free` does not read the two sorts of a `tUp`, read in
`PCUICAst.v` line 938). `ind_var` is `Some [Irrelevant]` on `T1` and `None`
on `T2` (`entry_movable` falls to `closedn 0 ty && closedu 0 ty`, and
`closedu` reads the sorts of the lift, `PCUICAst.v` line 691). Hence:

- NO function `M` of the Template prefix is equal to `ind_var` in every well
  formed `Σ` that erases to that prefix. A proof of completeness that uses
  the equality `M = ind_var` is impossible, whatever computes `M`.
- The roots themselves are not contradictory. The environment `T1; c` where
  `c` uses `conv_up_Ind` on `T1` forces the checker to mask on the erased
  block (completeness at `Σ1`), and soundness is then met by the witness
  `Σ1`. What the roots force is a checker that masks a block as soon as SOME
  annotation of it is movable, and a soundness proof whose witness carries a
  movable annotation of that block.

### 147.3 What would have to change (exact statements)

Route A, the decision 146.4 taken literally (mask read from a PCUIC
declaration). The checker has none, so the mask becomes an argument, and
both roots change. Current statements
(`environment-checker/TemplateDirectKernelEnvironment.v` 288,
`TemplateDirectKernelCompleteness.v` 386):

    Theorem check_template_kernel_environment_sound {gc} {tgc} sprop raw certificate checked :
      check_template_kernel_environment sprop raw certificate = Some checked ->
      ∥ ∑ (cf : checker_flags) Σ,
        @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ *
        (trans_global_env Σ = Some checked) ∥.

    Theorem check_template_kernel_environment_complete ... Σ raw (valid : wf Σ) ...
        (erased : trans_global_env Σ = Some raw) ... :
      check_template_kernel_environment use_sprop raw certificate = Some raw.

They would become (with `masks : inductive -> option (list Variance.t)` a new
argument of `check_template_kernel_environment`, and `masks_of Σ i` the
value `ind_var i md id` of the block looked up in `Σ`):

      check_template_kernel_environment sprop masks raw certificate = Some checked ->
      ∥ ∑ cf Σ, wf Σ * (trans_global_env Σ = Some checked)
                * (forall i v, masks i = Some v -> masks_of Σ i = Some v) ∥

      check_template_kernel_environment use_sprop (masks_of Σ) raw certificate = Some raw

The first has a new conclusion, the second a new argument, and `masks` is an
input that the checker must still CHECK to prove the first: this is route B
again. Route A is therefore rejected here; it is listed because the decision
asks for the statement that would change.

Route B, no root changes, against the letter of 146.4: a boolean
`template_movableb` on the checked Template block (the Template reading of
`ind_movable`: no let entry, entry types that are a sort, a variable bound to
a sort entry, an arity over such a variable, or a closed type without
universe variables; the constructor tests of note 130; not a record, not
coinductive), stored with the block or recomputed by lookup, and two new
internal theorems:

- (B1, easy direction) `trans_minductive_body kn m = Some checked ->
  ind_movable i m id = true -> template_movableb checked k = true`: the
  erasure of a term closed for universes is closed for universes, and the
  shapes are kept.
- (B2, hard direction) `direct_inductive_correct` strengthened: when
  `template_movableb checked k = true`, the witness `m` has `ind_movable i m
  id = true`. This asks that the annotation built by the correctness proof
  of the arity stage and of the bodies stage is the canonical one (`x : nat`
  annotated without a lift, an arity entry stored at exactly `sA = lA`, `sB =
  super l`, a declared sort that is not `SProp`). NOT examined; it may fail
  for the annotation the present proofs build, and then the witness has to
  be changed.
- Completeness at a `Σ` whose block is annotated like `T2` (not movable,
  erasure movable) no longer follows from an equality of masks. It needs the
  conversion completeness lemmas restated with a mask that is only ABOVE
  `ind_var`: `ind_var i md id = Some v -> M i = Some v`. This is enough for
  them (two nodes related at `ind_var = None` have equal instances, and
  equal instances have equal masks under any `v`), but every completeness
  lemma of the template and untyped layers that mentions `template_universes
  Σ` would be restated over a pair `(universes, above)`. Old and new text of
  those lemmas would go in a later note.

Route C, change the specification so that `ind_var` is a function of the
erasure: `entry_movable` and `arity_field_ok` would read no stored
annotation and no sort of a lift. Rejected in note 146 for changing the
rule for the sake of a checker; it also touches notes 126, 127, 130 and 137
and the proofs `PCUICIndMovable.movable_ctx_inst` and field retyping, where
`closedu 0 ty` is what makes an entry invariant under the instance.

Route D, the erased declaration keeps `ind_variance` only when the block is
movable (146.3 item 4, second alternative): changes `trans_minductive_body`
and the roundtrip roots, and the checker must still decide (B2) to accept a
block declared with a variance. No gain over route B.

### 147.4 Recommendation

Route B, if the reviewer lifts the clause "must not be recomputed from the
erased declaration" of 146.4. What that clause protects against (a
Template test that disagrees with `ind_var`, note 146.2) is handled by B2
on the soundness side and by the "above" form on the completeness side, not
by an equality. B2 must be examined before any code is written: if the
canonical annotation of a universe closed entry is not universe closed, the
route fails and only A or C remain.

Not started because of this stop: all of task 1 (the field, the masked
tests, the restated lemmas, the untyped checker), and what depends on a
green safechecker (tests, the `typing` target, the gate).

### 147.5 Decision (coordinator, 2026-11-12): route B

Route B is taken, with the order: examine B2 first, before any checker code; if the present witness is not canonical, change the witness and not the specification; if B2 cannot hold even with a changed witness, stop with the exact entry shape that fails, without falling to route A, C or D. This note stays "decided, to review". The examination of B2 is note 149.

## 148. Phase 2 design (note 117, option B): strict covariance by an explicit coercion node `tUpI`, in the manner of `tUpA` (decided, to review, 2026-11-12)

Ruling carried out (user, 2026-11-11, section 1.0): "For 117, you need to do
similar to the tUpA work". This note is the design asked for before any
phase 2 code. NOTHING below is implemented, and nothing below is verified by
a proof or a compile: every claim is by reasoning on the rules as they are
in the tree, and the points I could not settle by reading are listed in
148.9. Phase 2 code must not start before note 147 is resolved (148.8).

### 148.1 The problem, restated on the tree

    Inductive Box@{u} : Type@{u+1} := box (A : Type@{u}).     (* u Covariant *)

`Box@{0}` and `Box@{1}` have different elements; in phase 1 the position is
compared by `eq_universe` and `b : Box@{0}` is rejected where `Box@{1}` is
expected. No equation between the two types, lifted or not, holds in the set
model (`tUp 1 2 Box@{0}` is still the smaller set), so `conv_up_Ind` cannot
be widened to `Covariant` positions. What holds is an inclusion, and by the
ruling an inclusion is carried by a term former, as the inclusion of an
arity into a raised arity is carried by `tUpA`.

### 148.2 The node

    tUpI (i : inductive) (u u' : Instance.t) (args : list term) (t : term)

The node carries what its typing rule speaks about and nothing it can
compute: the block, the source instance, the target instance, the arguments
of the SOURCE node, the coerced term. The arguments of the target node are
computed, as `arity_up T s'` is computed for `tUpA T s' f`:

    ind_up_args mdecl idecl u u' args : list term

walks `List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))` and raises
each argument by its entry: at a sort entry `tSort l`, the argument `a`
becomes `tUp l@[u] l@[u'] a` when the two sorts differ and stays `a`
otherwise; at an arity entry it becomes `tUpA T@[u] s' a` likewise; at any
other entry it is unchanged. This is the function behind the relation
`All2 up_shape` of `conv_up_Ind`, and it is defined exactly on the
telescopes phase 1 calls movable.

Why the source arguments are stored and the target ones computed, and not
the reverse: the typing rule has the premise `t : tInd i u args`, and the
conclusion type must be a function of the node (unicity of typing). The
stored `args` are COMPARED with the arguments of the type of `t` by the
congruence rule, never forced equal by a side condition, as the stored arity
of `tUpA` is.

### 148.3 Which blocks: `ind_cov`

A new boolean, next to `ind_movable`, and a new reading of the variance:

    ind_cov i mdecl idecl : option (list Variance.t)

`Some v` when the block has `ind_variance = Some v`, is movable in the sense
of phase 1 for its parameters and indices (so that `ind_up_args` is
defined), is finite, has no primitive projection and is not an eta record
(the exclusions of notes 131 and 134, for the same reasons), and every
constructor field type, read along the constructor telescope, is in the
grammar below. First series, deliberately small:

1. a type in which no `Covariant` level occurs: the field is unchanged;
2. `tSort l`: the field `A` becomes `tUp l@[u] l@[u'] A` (this is the `Box`
   case; a sort expression is monotone in every level, so
   `leq_sort l@[u] l@[u']` follows from the instance comparison);
3. a node of the block itself at the block's own levels,
   `tInd i' [levels] args0` with `i'` in the mutual block: the field `x`
   becomes `tUpI i' u u' args0@[u] x`.

Left out of the first series and recorded as known incompleteness until an
example asks for them ("only if needed for now"): a field that is a function
into one of the three shapes (its coercion is an eta expansion
`fun x => coerce (f x)`, which needs the codomain rule first); a field that
is a node of ANOTHER covariant block at an instance reading the covariant
levels (`Box2@{u} := box2 (b : Box@{u})`); a field whose type mentions a
covariant level under a lift.

A level occurring in the domain of a function field (contravariantly) is in
none of the shapes, so the block has `ind_cov = None` and is compared as in
phase 1. Whether the existing declaration check of the variance already
rejects a declaration claiming `Covariant` for such a level was not checked
for this note; `ind_cov` does not rely on it.

### 148.4 The typing rule

    | type_UpI : forall Σ Γ i u u' args t mdecl idecl v s,
        declared_inductive Σ i mdecl idecl ->
        ind_cov i mdecl idecl = Some v ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' ->
        cmp_universe_instance_variance_le Σ v u u' ->
        Σ ;;; Γ |- t : tInd i u args ->
        Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' args) : tSort s ->
        Σ ;;; Γ |- tUpI i u u' args t : tInd i u' (ind_up_args mdecl idecl u u' args)

`cmp_universe_instance_variance_le` is the directed comparison: any two
levels at an `Irrelevant` position, `eq_universe` at an `Invariant` one,
`leq_universe` (left below right) at a `Covariant` one. The last premise
plays the part of the premise `arity_up T s' : tSort sU` of `type_UpA`: the
target type is typed in the rule, not derived from a lemma.

Typed instance: `i = Box`, `u = [0]`, `u' = [1]`, `args = []`,
`t = box@{0} nat` : `tUpI Box [0] [1] [] (box@{0} nat) : Box@{1}`.

Unicity of typing up to `Chain` is kept as stated: the term changes when
the type does, and the type of the node is a function of the node and of
the declaration. `Chain`, `chain_sym`, `type_Raise` and `type_Lower` are not
touched. `type_Lower` does not cross the node: there is no rule taking
`tUpI .. t` back to `Box@{0}`.

### 148.5 The conversion rules

In the family of `conv_UpA` and `conv_upA_beta`. Each mirrors the typing
rule on both sides.

1. Congruence, at the left node's type:

       | conv_UpI : forall i u u' v v' args args' t t' T,
           typing Σ Γ (tUpI i u u' args t) T ->
           typing Σ Γ (tUpI i v v' args' t') T ->
           (instances compared pairwise by eq_universe) ->
           conv_ctx_inst (...) Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
           Σ ;;; Γ ⊢ t =s t' : tInd i u args ->
           Σ ;;; Γ ⊢ tUpI i u u' args t =s tUpI i v v' args' t' : T

2. Computation on a constructor. This is the rule that makes Rocq's
   `box@{0} A` and `box@{1} A` convertible after elaboration:

       | conv_upI_construct : forall i k u u' args pars fields mdecl idecl cdecl,
           (premises of type_UpI at t := tConstruct i k u (pars ++ fields)) ->
           typing Σ Γ (tConstruct i k u' (ind_up_pars .. pars ++ ctor_up_fields .. fields))
             (tInd i u' (ind_up_args mdecl idecl u u' args)) ->
           Σ ;;; Γ ⊢ tUpI i u u' args (tConstruct i k u (pars ++ fields))
               =s tConstruct i k u' (ind_up_pars .. pars ++ ctor_up_fields .. fields)
               : tInd i u' (ind_up_args mdecl idecl u u' args)

   `ctor_up_fields` is the function of 148.3 (unchanged, `tUp`, or `tUpI`
   on a recursive field). The reduct is typed by a premise, as in
   `conv_beta` and `conv_upA_beta`. Typed instance:
   `tUpI Box [0] [1] [] (box@{0} nat) =s box@{1} (tUp 0 1 nat) : Box@{1}`.

   Unlike `conv_up_Ind`, this rule CAN be a reduction step and I propose it
   is one: the reduct is a function of the redex (the target instance is
   stored in the node), so the reason of note 118.3 does not apply. Then a
   weak head normal form of a type `tInd i u' ..` is a constructor at `u'`
   or a neutral, and the canonical forms lemma for constructors keeps its
   shape.

3. Computation at a match, the analogue of `conv_upA_beta` (an applied
   arity lift is pushed into the application; a matched coercion is pushed
   into the match). For `tUpA` the tree has no neutral case: I checked that
   `declarative_neutral_agree` has the cases `dna_rel`, `dna_const`,
   `dna_app`, `dna_case`, `dna_proj`, `dna_fix`, `dna_cofix`, `dna_prim`
   and none for an arity lift, and that the normal form judgment has
   `nj_whnf Γ (tUpA T s' f)`: an arity lift is a weak head normal VALUE of
   its product type, and it computes when it is applied. The same choice
   here: `tUpI i u u' args n` over a neutral `n` is a weak head normal
   value of the node type, and

       | conv_upI_case : forall ci p c brs p0 brs0 ...,
           typing Σ Γ (tCase ci p (tUpI ci u u' args c) brs) T ->
           typing Σ Γ (tCase ci p0 c brs0) T ->
           p0 = case_down_predicate mdecl idecl u u' args p ->
           brs0 = case_down_branches mdecl idecl u u' brs ->
           Σ ;;; Γ ⊢ tCase ci p (tUpI ci u u' args c) brs =s tCase ci p0 c brs0 : T

   where `case_down_predicate` is the predicate at instance `u` and at the
   source parameters, its return type being that of `p` with the scrutinee
   variable replaced by its coercion, and `case_down_branches` substitutes,
   in each branch body, each field variable by its coercion
   (`ctor_up_fields` on variables). Both sides are typed by premises. The
   exact form of the two functions is the main work of series T1 and is NOT
   written out here; it is where this design can fail (148.9 (2)).
   A step, like `conv_upA_beta`.

4. Agreement with phase 1 and composition, NOT in the first series ("only
   if needed for now"). When `u` and `u'` differ at irrelevant positions
   only, `t` already inhabits the target node by `conv_up_Ind` and
   `type_Conv`, and `tUpI i u u' args t =s t` would be the natural equation
   (with `u = u'`, the analogue of `conv_up_refl`); likewise
   `tUpI i u' u'' args' (tUpI i u u' args t) =s tUpI i u u'' args t` (the
   analogue of `conv_up_up`). On constructors both follow from rule 2. On
   neutrals they are not derivable; they are left out until a test shows
   that elaboration produces both sides for one Rocq term. Elaboration is to
   insert the node only where the phase 1 route fails, and one node per
   move, so that it does not produce them.

### 148.6 What changes in the assumptions and the normal forms

- `DeepTypeCtorInjStatement`: text and CONTENT unchanged. No new equation
  between types is added; `Box@{0}` and `Box@{1}` stay distinct types.
- `DeclarativeNeutralInjectivity`: text and content unchanged, PROVIDED
  rule 3 is taken: a match on a coerced neutral is not a neutral, it steps
  to a match on the neutral itself, and a coercion that is not matched is a
  value. Without rule 3 the relation would need a new case (a match whose
  scrutinee is a coercion), which is a change of the content of an open
  assumption; that is the reason for rule 3.
- Canonical forms: a closed weak head normal term of a node type is a
  constructor (rule 2 leaves no coercion over a constructor). An open one is
  a constructor, a neutral, or a coercion over a neutral. The lemmas that
  invert a weak head normal term of an inductive type gain that third case,
  as those for a product type have the arity lift next to the lambda.
- `DeclarativeComparisonInjectivity`: text unchanged. Coinductive blocks are
  excluded from `ind_cov` so that `coinductive_constructor_arguments` is not
  contradicted by rule 2 (the argument of note 134.1 applies verbatim with
  `tUpI` in place of the conversion).
- `DeepNormalizationIn`: text unchanged; the normal form judgment gains the
  steps of rules 2 and 3, the congruence step under the node, and the value
  form. Step determinism (note 95): rule 2 fires at a node over a
  constructor, the congruence step when the body is not weak head normal,
  rule 3 at a match over a node whose body is weak head normal and not a
  constructor; when the body is a constructor the match first sees rule 2
  under the scrutinee. The cases are disjoint as far as I can see. Reasoned,
  not checked. Normalization with the new steps is covered by the
  assumption as before, whose text does not change but whose content
  (the step relation it speaks about) grows, as it did for `tUpA`.
- A block with `ind_cov = None`, in particular every block with
  `ind_variance = None`, has no typed `tUpI` node: nothing changes for it.

### 148.7 The set model

The node is read as its body, as `tUp` and `tUpA` are:
`interp g v γ (tUpI i u u' args t) = interp g v γ t`. The case of
`type_UpI` in `model_sound` is then the inclusion

    interp (tInd i u args) ⊆ interp (tInd i u' (ind_up_args .. args))

Note 118.6 says the lemma behind `bo_var` (`fib_lfp_irr`) is stated for any
transitive relation on valuations, so that a directed relation gives the
inclusion instead of the equality. I have NOT re-read that lemma for this
note. Two things the proof needs and that can fail, in the manner of
note 112:

1. the fibre operator must be MONOTONE in the valuation for the fields of
   the grammar of 148.3: shape 1 is constant, shape 2 is a universe set and
   is monotone in the level, shape 3 is the recursive occurrence. This is
   where the grammar comes from, and why function fields are left out of the
   first series (monotone in the codomain only).
2. the reading of the block's sort must not change kind between `u` and
   `u'`: a block is read as a proposition or as a set by
   `Sort.is_propositional` of its sort, and an instance substitutes levels
   into a sort without changing its family, so the two readings agree.
   Reasoned from the definition of `subst_instance_sort`; not proved.

Rule 2 is then the identity in the model provided the constructor encoding
does not record the instance; if the encoding of a constructor records its
parameters, rule 2 needs the parameters to be read equally, which holds
because a lift is read as its body. Rule 3 is the identity provided a match
is read through the encoding of the scrutinee only, and the coerced fields
are read as the fields. Neither was checked against `ModelSound.v`.

No new hypothesis on the set model is expected. If item 1 or 2 fails, STOP
with a note, as for note 112.

### 148.8 Template side, checkers, elaboration

- Erasure: `tUpI i u u' args t` erases to the erasure of `t`, as the two
  lifts do. The Template term then has type `Box@{0}` where `Box@{1}` is
  expected, so the Template comparison in `Cumul` mode must accept two heads
  of a covariant block with `leq` at `Covariant` positions, and two
  constructors likewise in both modes (Rocq's behaviour for a fully applied
  constructor of a cumulative block). Elaboration (`raise_lift`, `up_at`,
  the inference followed by the Cumul comparison of note 105) inserts the
  node at the one place where "raise then commute" fails today.
- This is the SAME obstruction as notes 146 and 147, one level up: the
  Template checker must know `ind_cov` of the annotated block, and `ind_cov`
  reads the annotated field types. Phase 2 therefore DEPENDS on the
  resolution of note 147; whatever route is taken there (147.3) must carry a
  second mask, or one mask with three values per position. No phase 2 code
  before that.
- Readers that read through lifts (positivity, nested positivity, guard,
  uniform parameters, annotation skeleton, the nested rank) read through the
  node. The guard must see `tUpI .. x` as a subterm of whatever `x` is a
  subterm of; rule 2 keeps the recursive fields under a `tUpI`, so the
  structural order on a coerced constructor's fields needs this reading.
- PCUIC conversion view: a new head tag for the value form, and the steps
  of rules 2 and 3.

### 148.9 Open points for the reviewer

1. The node shape of 148.2 (source arguments stored, target computed). The
   alternative is to store the target arguments too and compare them in the
   typing rule; rejected here because it duplicates data that the telescope
   determines, which the spine convention of this project avoids.
2. Rule 3 (the match pushed through the node). It is what keeps the content
   of `DeclarativeNeutralInjectivity` unchanged and what mirrors
   `conv_upA_beta`, but its two functions are not written out, and the
   return type of the pushed predicate must be typed at the lower instance.
   If they cannot be defined so that both sides are typed, the fallback is
   a stuck match over a coercion with a new case in the neutral relation,
   which changes the content of an open assumption and must come back to
   you first. Projections need no rule: a body with primitive projections
   has `ind_cov = None`.
3. The first series' grammar (148.3) and what it leaves out.
4. Whether the acceptance target needs phase 2 at all: note 119 found no
   `Covariant` position in the closure of `typing` as far as the probes
   went; that classification was to be redone by task 5 and was NOT redone
   (note 147).

### 148.10 Series and cost

`tUpA` is mentioned in 211 `.v` files of pcuic, safechecker, setmodel,
template and common; a new term former touches the same places. Proposed
order, each series green on its own package before the next:

- T1 (pcuic): the node, `ind_up_args`, `ctor_up_fields`, `ind_cov`,
  `type_UpI`, the rules of 148.5 (1, 2, 3), the generic metatheory
  (renaming, substitution, instances, weakening, closedness, sizes), unicity
  of typing, the normal forms and their soundness and completeness cases.
- T2 (setmodel): the monotonicity lemma and the three cases of
  `model_sound`. This is the semantic check of T1 and should be done before
  the checkers, as the port of the set model was for `tUpA` (note 112).
- T3 (safechecker): view, Template erasure and elaboration, masks (after
  note 147), the readers of 148.8, the roots.
- T4: tests. Accepted: `b : Box@{0}` at `Box@{1}`; `box@{0} A` against
  `box@{1} A`; a match at `Box@{1}` on a coerced constructor; a recursive
  covariant block. Rejected: the reverse direction; a contravariant
  occurrence declared covariant; a coercion at an `Invariant` position.
  The phase 1 test "covariant `Box` rejected" changes sides in this series
  and must be moved, with a note.

### 148.11 Rejected alternatives

- Option A of section 1.0 (a silent one way raise): unicity up to `Chain`
  fails as stated.
- A directed `Chain`: every use of `chain_sym` in the unicity proof and in
  the checker's comparison would be revisited; the ruling chose the node.
- A type equation `tUp s s' (I@{u} args) =s I@{u'} args'` at covariant
  positions: false in the set model (148.1).
- Computing at the eliminator only (rule 3 and no rule on constructors):
  `tUpI .. (box@{0} A)` and `box@{1} (tUp 0 1 A)` would be distinct closed
  normal forms of one type, and Rocq identifies them. The rule on
  constructors is the one that mirrors Rocq.
- Computing on constructors only (rule 2 and no rule at a match): a match
  on a coerced neutral is then a new neutral, and the content of
  `DeclarativeNeutralInjectivity` changes (148.6).

## 149. Route B, point B2: the witness of the declaration checker is not canonical, and one clause of `ind_movable` cannot be reached by a local change of witness; work stopped before any checker code (decided, to review, 2026-11-12)

Status: examination by reading the code, nothing compiled, no `.v` file changed. Every claim below is reasoned from the texts cited, not machine checked.

### 149.1 The question

B2 of note 147.3: when the Template test `template_movableb` accepts the erased block, the soundness root must exhibit a well formed annotated environment whose block has `ind_movable = true`, because the checker then masks instances and a masked comparison is a conversion only on a movable block (`conv_up_Ind`). The "above" form of completeness forces the other inclusion: for EVERY well formed annotated block, `ind_movable = true` must imply that the test accepts its erasure. So the test must accept the erasure of every clause of `ind_movable`, and B2 must then hold for every clause.

### 149.2 The present witness is not canonical

The witness is existential at every level and nothing in its construction controls annotations:

1. `direct_inference_spec` (TemplateDirectCheck.v:399) is `∥ ∑ t T, typing Σ Γ t T * (trans t = raw) * (trans T = A) ∥`. Only the erasure of `t` is known.
2. In `direct_apply_correct` (TemplateDirectCheck.v:734) the witness is `tApp na sa sb A B f a` where `tProd na sa sb A B` is the surface core of a head `H` given by `direct_product_view_total`, which only states `typing Σ Γ H (tSort s)`, a conversion from the inferred type, and the erasure of `H`. `H` comes from the conversion model contract, which rests on `DeepNormalizationIn` (PCUICNormalCertificate.v:1108), an assumption that returns some normal form certificate. The annotations `sa sb A B` of the application are therefore fixed only up to conversion, and its sorts only up to `eq_sort Σ`.
3. In `direct_check_correct` (TemplateDirectCheck.v:462) the witness is the output of `PCUICRaiseLift.raise_lift`, a term or a lift of it, whose stored sorts come from `annotated_typing_boundary` (an existential sort).
4. Telescopes go through `direct_surface_context_correct` (TemplateDirectDeclarationCheck.v:356), which strips the outer lift of each entry type (`source_surface_core`) and stores an existential `decl_sort`. This gives `not_up` on parameter and index types (`inductive_surface`), and nothing below the head.

A sort fixed only up to `eq_sort Σ` matters as soon as the block's constraints equate a universe variable with a closed universe (for example a constraint `u <= Set`): a witness may then store `Type@{u}` where the canonical annotation stores `Set`, and `closedu 0` or a syntactic `eqb` of sorts fails on it.

### 149.3 Clause by clause

For each clause of `ind_movable` (PCUICCumulativitySpec.v:1044), whether the erasure forces the annotated shape (so that ANY witness has it), or whether a changed witness can be obtained by replacing one type by a convertible one and transporting the rest of the declaration by context conversion.

| Clause | Erased shape | Forced by the erasure | Local change of witness |
|---|---|---|---|
| `entry_movable`, sort entry | `tSort s` | yes, by `trans_sort_inv` and `not_up` | not needed |
| `entry_movable`, variable entry | `tRel j` | yes, by `trans_rel_inv` and `not_up` | not needed |
| `entry_movable`, arity entry `tProd _ sA sB (tRel j) (tSort l)` with `sA` the sort of entry `j` and `sB = Sort.super l`, syntactically | `tProd na (tRel j) (tSort l)` | no: the domain may be `tUp lA s' (tRel j)`, the codomain a lift of `tSort l`, and `sA`, `sB` are fixed up to `eq_sort Σ` only | not by a conversion: `forall _ : tUp lA s' X, Type l` and `forall _ : X, Type l` are not convertible (the variable `P` they declare has two different domains), so the later entries and the fields `P x` must be elaborated again |
| `entry_sort_ok` | product entry | yes: a product whose codomain is a sort is typed at a sort that is not `SProp` (reasoned, lemma not written) | not needed |
| `entry_movable`, last clause `closedn 0 ty && closedu 0 ty` | closed term without universe variable | only for `tInd j []` without argument; no for any type with an application, a lift, a binder or an argument, by 149.2 | needs statement S of 149.4 |
| `field_ok`, variable field | `tRel j` | yes if `not_up` is established for field types (today `inductive_surface` gives it for parameters and indices only) | easy |
| `field_ok`, own occurrence, arguments syntactically `tRel` | `mkApps (tInd i u) rels` | no: an argument may be `tUp s s' (tRel j)` with `eq_sort Σ s s'` | yes: `conv_up_refl` gives a conversion to the unlifted argument at the same sort, then congruence of `tInd` and context conversion for the later fields |
| `arity_field_ok`, `tApp na sA sB (tRel jA) (tSort l) (tRel jP) x` with the four annotations equal to those of the declared entry, `x` closed without universe variable | `mkApps (tRel jP) [x]` | no (149.2 item 2), and `x` falls under the generic clause | annotations: yes, by conversion once the arity entry is canonical; `x`: needs S |
| `field_ok`, first clause `closedn k ty && closedu 0 ty` | term over the earlier fields without universe variable | no | needs S |
| `index_ok`, first clause | same | no | needs S |
| `index_ok`, parameter | `tRel j` | yes given `not_up` on the index | easy |
| `eta_record`, `isCoFinite`, `ind_projs = []`, `other_entry`, no let entry | read from data the erasure keeps | yes | not needed |

The variance condition of `on_inductive` is not an obstacle to a change of witness: `pcuic_inductive_variance_ok` (PCUICAst.v:1014) goes through `irr_free`, which reads no annotation of `tUp`, `tUpA`, `tApp`, `tProd` or `tLambda` and no `decl_sort`, so it has the same value on two annotated declarations with the same erasure (reasoned from the text of `irr_free`, PCUICAst.v about line 925).

### 149.4 The statement that B2 needs

Three clauses (closed entry, closed field, closed index) and the argument of an arity field accept ARBITRARY terms. For them B2 is exactly:

S. If `Σ ;;; Γ |- t : T`, the erasure `trans t` has no universe variable, and the variables free in `t` have types without universe variable, then there is `t'` with `closedu 0 t' = true`, `trans t' = trans t` and `Σ ;;; Γ |- t =s t' : T`.

and, for the arity entry, a second elaboration of everything that mentions the entry.

I could not derive S from what the tree proves, and I do not claim it false. What I found:

1. S is not a property of the present witness (149.2), and it is not a consequence of statements about erasure alone: with a block constraint that equates `u` and `Set`, `tUp Set Type@{u} nat` and `tUp Set Set nat` have the same erasure, the same type up to conversion, and only one is `closedu`.
2. A proof of S by induction on the typing of `t` is an elaboration: at `tUp s s' A` the target `s'` is not visible in the erasure of the node, it is fixed by the place where the node stands, so the induction needs a checking mode and an inference mode; at an application it needs a product head of a `closedu` type that is itself `closedu`, that is, a head obtained by a reduction that preserves `closedu`. The tree's source of heads is `DeepNormalizationIn`, whose text gives a normal form certificate and a conversion, with no control of the sorts stored in the normal form. The text of an open assumption may not change (hard rule), so S would have to be proved without it, by a canonical elaboration with its own argument of termination, or the correctness of the whole term checker (TemplateDirectCheck.v, TemplateDirectCheckEliminations.v, TemplateDirectCheckApplication.v, TemplateDirectConstructorCheck.v, the conversion model contract of TemplateDirectConversionModel.v, about 6000 lines) would have to be restated with an invariant "the witness of a term without universe variable is `closedu`", which meets the same normalization step in `direct_product_view_total`.
3. A substitution of the universe variables by closed universes proves S when the block's constraints have a closed solution over the global levels, and such a solution need not exist: with global levels `g1 < g2` and block constraints `g1 < u < g2` no closed universe expression is provably strictly between `g1` and `g2`.

So the exact shapes at which B2 stops are:

- a parameter or index entry `x : ty`, a field `x : ty` and a constructor index `t` accepted by the clause `closedn _ _ && closedu 0 _` whenever the term has at least one hidden annotation (any application, lift, product or abstraction, any inductive with an argument): smallest instance, the entry `x : list@{Set} nat`, whose witness argument is a lift of `nat` whose stored sorts are known up to `eq_sort Σ` only;
- the arity entry `P : forall _ : X, Type l`, whose witness domain may be a lift and whose replacement is not a conversion.

The first is not shown impossible; it is shown to need S, which is a theorem of the size of a second correctness proof of the elaborator and whose provability from the assumptions as stated is in doubt at the normalization step. Under the coordinator's instruction ("if B2 cannot hold even with a changed witness, stop with the exact entry shape") I stop here rather than start that development unannounced, and I do not fall to another route.

### 149.5 The remark on `conv_up_up` (not implemented, possible later extension)

Checked on the rule texts only. The entry `x : tUp Set Type@{u} nat` of block T2 (note 146.2) is excluded by `closedu 0`. It does look raisable: by `conv_up_up` (PCUICCumulativitySpec.v:1705), `tUp Type@{u} Type@{u'} (tUp Set Type@{u} nat)` is convertible to `tUp Set Type@{u'} nat` at `tSort Type@{u'}`, which is the entry of T2 at `u'`. So an argument `a` of the entry at `u` would be related to an argument at `u'` through a lift of its TYPE, which is the situation of a sort entry one level down: the argument walks need a third relation "the same term up to a lift of its type" next to "equal" and "lifted", and `up_shape` has no such case for a term that is not a type. So the exclusion is a limit of the grammar and not an obstruction of principle, as the coordinator supposed, but lifting it is a change of `entry_chain`, `up_shape` and `movable_ctx_inst`, not of `entry_movable` alone.

### 149.6 What this suggests (for the coordinator, nothing taken)

The clauses that block B2 are exactly those where `ind_movable` reads a hidden annotation: `closedu 0` on an arbitrary term, and the syntactic `eqb` of stored sorts in the arity entry and the arity field. Two ways out exist and neither is mine to take:

- E (specification, a narrowing of route C of note 147): make these clauses read the erasure only, that is, replace `closedu 0 ty` by "no universe variable in the instances and sorts that the erasure keeps" and compare the stored sorts of the arity entry by `eq_sort Σ` or not at all. Then `ind_var` is a function of the erasure, B1 and B2 are both immediate, and the cost moves to pcuic: `PCUICIndMovable.movable_ctx_inst` and the walks use `closedu 0 ty` to get `ty@[u] = ty` syntactically, and would have to work with `ty@[u]` convertible to `ty@[u']` up to lifts, which is the extension of 149.5 applied to every closed entry. This changes notes 126, 127, 130 and 137 and the rule guard of `conv_up_Ind`.
- F (proof): prove S. Before any estimate, the first thing to settle is whether a `closedu` product head can be obtained without `DeepNormalizationIn`.

A narrower Template test alone is not a way out: by 149.1 the "above" form of completeness needs the test to accept the erasure of every movable block, so the test cannot drop a clause that `ind_movable` keeps.

### 149.7 Consequences

Nothing of task 1 is implemented: no field `template_instance_mask`, no masked test, no restated lemma. The safechecker is as at the handoff commit `4badf45e0`: only the group `pcuic-typechecker` compiles, `TemplateConversionFoundations.v` stops at `template_iota_instance_agreement`. The two set model renaming files, `UntypedFixCompleteness.v`, the tests, the `typing` target and the gate depend on a green safechecker and are not started.

### 149.8 Decision (coordinator, 2026-11-12): option E

Decision (coordinator, 2026-11-12): option E. `ind_movable` reads the
erasure only: it is a function of `trans` of the declaration (no stored sort
of a lift, no stored binder sort, no `closedu` on a hidden annotation), so
`ind_var` agrees on any two well formed annotations of one Template block and
the Template test is the same function. This is not a user ruling. The user's
rulings stay as they are (commutation as a conversion rule; arity entries and
arity fields movable). This note stays "decided, to review". The design is
note 150; nothing of it is implemented.

## 150. Movability read on the erasure: design, obligations, search for a counterexample (decided, to review, 2026-11-12)

Status: DESIGN ONLY. No `.v` file was changed for this note and nothing in it
was compiled. Each claim below is marked "read" (read in the code) or
"reasoned" (argued here, not proved).

### 150.1 Where the test is stated

`erase_annotations` (abbreviation `ea`,
`pcuic/theories/Conversion/PCUICErasureSimulation.v:38`, read) is a function
on syntax alone: it removes `tUp _ _ A` and `tUpA _ _ f`, and replaces by
fixed placeholders the binder sorts of `tProd`, `tLambda`, `tLetIn`, the five
annotations of `tApp`, `psort`, the context sorts of a match, and the
annotations of `tProj`. It keeps `tSort s`, and the instances of `tConst`,
`tInd`, `tConstruct` and `puinst`. The new test is the old one applied to
`ea` of each declared type, with every comparison of a stored sort removed.
`erase_annotations` and its context form move to a file that
`PCUICCumulativitySpec.v` can import (it needs `PCUICAst` only).

Invariance lemma, to prove first (structural, no typing):

```coq
Lemma ind_movable_ea i mdecl mdecl' idecl idecl' :
  ea_mutual_inductive_body mdecl = ea_mutual_inductive_body mdecl' ->
  ea_one_inductive_body idecl = ea_one_inductive_body idecl' ->
  ind_movable i mdecl idecl = ind_movable i mdecl' idecl'.
```

and on the Template side, by induction on the annotated syntax:

```coq
Lemma template_movableb_trans i mdecl idecl :
  template_movableb i (trans_minductive_body mdecl) (trans_one_ind_body idecl)
  = ind_movable i mdecl idecl.
```

With the second lemma B1 and B2 of note 147 are both the equality
`template_instance_mask = ind_var`, so the completeness lemmas can be stated
with EQUALITY of masks and the "above" form of note 147 is not needed.
Risks, not checked: `eta_record`, `ind_finite` and `ind_projs`, which
`ind_movable` reads first, must be preserved by `trans_one_ind_body` (`eta_record`,
read at `PCUICCumulativitySpec.v:670`, counts `ind_projs` against the
assumptions of the single constructor, both kept by the erasure; the
translation of bodies itself was not read); a Template application
is n-ary and `trans` flattens nested `tApp` and the arguments of `tInd` and
`tConstruct` into one spine, so `template_movableb` has to view spines.

### 150.2 Old and new text

Old text: `pcuic/theories/PCUICCumulativitySpec.v` lines 899 to 1050 at
`c7cbdf127` (the clauses are listed in note 149.3). New text:

```coq
(* [pre] lists the ERASED declared types of the entries already walked. *)
Definition entry_movable (pre : list term) (ty : term) : bool :=
  match ea ty with
  | tSort _ => true
  | tRel j =>
    match nth_error pre j with Some (tSort _) => true | _ => false end
  | tProd _ _ _ (tRel j) (tSort _) =>
    match nth_error pre j with Some (tSort _) => true | _ => false end
  | e => first_order 0 e
  end.

Fixpoint movable_tel (pre : list term) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => entry_movable pre d.(decl_type)
    | Some _ => false
    end && movable_tel (ea d.(decl_type) :: pre) tel
  end.
```

`entry_sort_ok` is REMOVED from the test (it read `decl_sort`). Its content
becomes a lemma from typing: an entry whose erasure is
`tProd _ _ _ (tRel j) (tSort l)` has a sort that is not `SProp`, because the
sort of the product is `sort_of_product sA sB` with `sB` equal by `eq_sort`
to `Sort.super l`, a `Type`, and a lift only goes up from there (reasoned).
For a product entry of the old closed clause the same fact has no proof from
typing (`forall x : nat, sUnit` lives in `SProp`); such entries leave the
test with the restriction below.

```coq
(* The closed clause, restricted: inductive types and constructors at
   universe closed instances, applied to such terms, and variables below [k].
   No product, abstraction, application, let, match, projection, fixpoint,
   constant or primitive. *)
Fixpoint first_order (k : nat) (e : term) : bool :=
  match e with
  | tRel j => Nat.ltb j k
  | tInd _ uj args | tConstruct _ _ uj args =>
    closedu_instance 0 uj && forallb (first_order k) args
  | _ => false
  end.

Definition arity_field_ok (mdecl : mutual_inductive_body) (k : nat) (ty : term) : bool :=
  match ea ty with
  | tApp _ _ _ _ _ (tRel jP) x =>
    first_order k x && Nat.leb k jP &&
    match option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) (jP - k)) with
    | Some (tProd _ _ _ (tRel j) (tSort _)) =>
      Nat.ltb ((jP - k) + 1 + j) #|mdecl.(ind_params)|
    | _ => false
    end
  | _ => false
  end.

Definition field_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (ty : term) : bool :=
  first_order k (ea ty)
  || arity_field_ok mdecl k ty
  || match ea ty with
     | tRel j =>
       Nat.leb k j &&
       match option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) (j - k)) with
       | Some (tSort _) => true
       | _ => false
       end
     | e => own && own_occurrence i mdecl k e
     end.

Definition other_entry (ty : term) : bool :=
  match ea ty with
  | tSort _ => false
  | tProd _ _ _ (tRel _) (tSort _) => false
  | _ => true
  end.

Definition index_ok (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  first_order k (ea t)
  || match ea t with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => other_entry d.(decl_type)
       | None => false
       end
     | _ => false
     end.
```

`own_occurrence`, `is_rels`, `fields_ok`, `ctor_movable` keep their text and
are applied to erased types. `ind_movable` keeps its text (three early
exits, then `movable_tel [] (List.rev (ind_params ,,, ind_indices))`,
`forallb other_entry` on the indices, `forallb ctor_movable` on the
constructors) over the new functions. `ind_var` keeps its text.

What the new test no longer compares (each was a comparison of a hidden
annotation): `eqb sA lA && eqb sB (Sort.super l)` in the arity entry;
`eqb na na' && eqb sA sA' && eqb sB sB' && eqb l l'` and
`Nat.eqb jA (k + ((jP - k) + 1 + j))` in the arity field (the annotations
`sA sB A B` of the application); `closedu 0` on annotated terms.

What the new test EXCLUDES that the old one accepted, and why: every closed
entry, closed field, closed constructor index and arity field argument whose
erasure is not `first_order`. The old clause `closedn _ t && closedu 0 t`
was sound because the term did not change under the instance. Read on the
erasure, the term does change in its hidden annotations, and what replaces
syntactic invariance is a coherence statement (150.4, obligation R). In
full generality R is the coherence theorem of the calculus, which the tree
has only as `erasure_coherence`
(`safechecker/.../PCUICCertifiedNormalComputation.v`), under the four
assumptions and DOWNSTREAM of the pcuic walks that would need it. For
`first_order` erasures R has a direct proof plan. Wider classes can be
added later, each with its own proof of R.

What the new test accepts that the old one rejected: every annotation of an
accepted erasure, among them block T2 of note 146.2 (`x : tUp Set Type@{u}
nat`) and any entry or field under a tower of lifts. The grammar limit of
note 149.5 goes away.

Effect on the blocks of the `typing` target that have a variance (note 119),
reasoned from their declarations, not run: `list`, `option`, `prod`, `sigT`,
`ex`, `sig`, `eq`, `sigma` use variable, own, arity entries and arity fields
with a variable argument only. `PExpr`, `Pol`, `VarMap.t` have closed
fields of type `positive` or `N`, which are `first_order`. A field whose
type is a CONSTANT (an alias of an inductive type) is excluded by the
restriction; whether one occurs in the 14 blocks was not checked.

### 150.3 The annotated shapes behind one erasure

For a well typed entry `ty` (reasoned from `type_Up`, which only asks
`leq_sort s s'`, and from `tSort l : tSort (Sort.super l)`):

| `ea ty`                               | annotated `ty`                                                        |
|---------------------------------------|-----------------------------------------------------------------------|
| `tSort l`                             | a tower of `tUp` over `tSort l`                                       |
| `tRel j`                              | a tower of `tUp` over `tRel j`                                        |
| `tProd _ _ _ (tRel j) (tSort l)`      | a tower over `tProd na sA sB D C`, `D` a tower over `tRel j`, `C` a tower over `tSort l`, `sA` and `sB` only equal by `eq_sort` to the sorts of `D` and `C` |
| `first_order`                         | at each type node a tower over `tInd j uj args`; a term node is `tConstruct` or a variable with no hidden annotation |

So under E an argument of a sort entry need not be a type syntactically
(`A : tUp (super l) s' (tSort l)` makes `A` a term that `type_Lower` turns
into a type), and the function at an arity entry may have a lifted domain or
a lifted codomain. Every walk written by matching the annotated shape
(`entry_chain`, `raise_arg`, the walk of the view, `entry_movable_inv`) no
longer applies as written.

### 150.4 What the pcuic walks need: one canonicalization lemma, no new shape relation

Proposal: keep `up_shape` and `conv_up_Ind` as they are and bring every
entry to its canonical shape by CONVERSION, once.

Lemma K (to prove; uses `conv_up_up`, `conv_up_refl`, `conv_up_Prod`,
`conv_up_dom`, `conv_Prod` whose binder sorts are compared by `eq_sort`,
and inversion of the typing of a tower):

```coq
(* [canon pre e]: the annotated type the old test accepted for the erasure
   [e], rebuilt from the erased types [pre] of the earlier entries. *)
Lemma entry_canonical Γ pre ty s :
  entry_movable pre ty = true -> Σ ;;; Γ |- ty : tSort s ->
  ∑ s0, (Σ ;;; Γ |- canon pre (ea ty) : tSort s0) ×
        leq_sort Σ s0 s ×
        (Σ ;;; Γ ⊢ ty =s tUp s0 s (canon pre (ea ty)) : tSort s).
```

With K, an argument `a : ty` is an argument at the canonical type
(`type_Conv` then `type_Lower`) and back (`type_Raise` then `type_Conv`),
with the SAME term. Consequences, per proof that used `closedu 0 ty` or a
syntactic shape:

- `movable_ctx_inst`, `raise_args_ind`, `raise_args_ind_to`
  (`PCUICIndMovable.v`): `raise_arg` dispatches on `ea ty`; sort, variable
  and arity entries go through K to the present proof; a `first_order`
  entry uses R below in place of
  `closedu_subst_instance u ty` (lines 282 and 291).
- `entry_chain` (`PCUICNormalInjectivity.v:45`): dispatch on `ea ty`. The
  arity case mentions `sA sB l` of the declared type in the annotations of
  the application; under E these are the stored annotations of the core of
  the tower, read through a function `arity_core ty` (strip the towers), and
  the applications are typed through K. The third relation asked for in
  note 149.5 ("a term whose type is lifted") is not needed, because
  `type_Raise` and `type_Lower` move the same term (reasoned).
- `fields_retype`, `indices_agree` (`PCUICFieldRetyping.v`, 15 uses of the
  old tests): closed fields use R; the arity field case loses the syntactic
  equalities `sA = sA'`, `sB = sB'`, `l = l'`, `jA = ...` and must recover
  them up to conversion from the typing of the application against the
  declared type of the parameter (inversion of `type_App`, then
  `conv_Prod` inversion, which is where injectivity of products enters;
  whether that file has product injectivity in scope without the
  assumptions was NOT checked, and this is the main open risk of 150.4).
- `ind_nodes_chain`, `var_nodes` (`PCUICChainCollapse.v`, under
  `DeepNormalizationIn` and `DeepTypeCtorInjStatement` already): as
  `entry_chain`.
- the walk of the view and its three deciders
  (`PCUICSafeConversionNodeWalk.v` lines 189 and 191): the decider reads
  `ea ty`; the two rewrites by `closedu_subst_instance` become R.
- `up_shape`, `conv_up_Ind`, `conv_Construct_irr`: unchanged. Both rules
  already carry the typing of both sides as premises.

Obligation R (to prove, by mutual induction on `first_order` erasures; not
proved):

```coq
Lemma first_order_instance Γ ty u u' s s' :
  first_order 0 (ea ty) = true ->
  Σ ;;; Γ |- ty@[u] : tSort s -> Σ ;;; Γ |- ty@[u'] : tSort s' ->
  Chain Σ Γ ty@[u] ty@[u'].
```

Plan: a type node is a tower over `tInd j uj args` with `uj` universe
closed, so both sides walk the SAME telescope of `j`; an argument that is a
type has on both sides a sort equal by `eq_sort` to the entry's, and two
towers over convertible cores between the same end sorts are convertible by
`conv_up_up` and `conv_up_refl`; an argument that is a term is a
constructor node, by `conv_Construct` and induction. The lemma is stated
for a general `k` with a substitution of the earlier fields.

### 150.5 The set model

Read: `interp` (`setmodel/theories/ModelInterp.v:111`) ignores `tUp` and
`tUpA`; it reads stored sorts in two ways only: the CLASS
`Sort.is_propositional` (of `s2` in `tProd` and `tLambda`, `sB` in `tApp`,
`psort`, the sort of `tProj`), and the LEVEL `lvl v (sort_of_product s1 s2)`
in a non propositional `tProd`, where
`setPi n A B := { f ϵ A ⇒ 𝕍 n ∣ ∀ a ∈ A, f a ∈ B a }`
(`ZFLibrary.v:766`).

- `up_ind_sem`, `irr_parametric` used `interp_closedu_instance` (equal
  valuations on a `closedu` term). Replacement for a `first_order` entry: a
  syntactic lemma, since no `tProd` occurs in it and `interp` of
  `tInd j uj args` reads `uj`, which is closed:
  `first_order k (ea t) -> interp g v γ t@[u] = interp g v γ t@[u']`.
  For this to be an equality `interp` must not read a hidden annotation of a
  `first_order` term: it reads none in `tInd`, `tConstruct`, `tRel`, `tUp`
  (read). No hypothesis is added to the model.
- Arity entry: the stored `sA sB` are no longer syntactically the canonical
  sorts. The class of `sB` is that of `Sort.super l` because `eq_sort`
  preserves the class (reasoned), and `lvl v` agrees on sorts equal by
  `eq_sort` for a valuation that satisfies the constraints; whether every
  valuation in scope of `up_ind_sem` satisfies them was NOT checked. If it
  does not, the model lemma needs `setPi n A B ≡ setPi m A B` when every
  `B a` is included in both `𝕍 n` and `𝕍 m`, which is true in ZF but is
  then a semantic fact to prove from the typing of the codomain.
- The class of a stored sort does not change under an instance:
  `subst_instance_sort` keeps the constructor of `Sort.t`, a universe
  variable is never instantiated by `Prop` or `SProp` (reasoned).

### 150.6 Search for a counterexample

Looked for an erasure accepted by the new test with one annotation that is
not raisable or not valid in the model. None found. Cases examined, all
reasoned:

1. Hidden sort at an IRRELEVANT variable, `x : tUp Set Type@{u} nat`
   (block T2). The two instances give two types of the same term by
   `type_Lower` then `type_Raise`; in the model both are `interp nat`.
2. Hidden sort at a variable that is NOT irrelevant, block `T@{u w}` with
   variance `[Irrelevant; Invariant]` and `x : tUp Set Type@{w} nat`. The
   masked comparison still compares `w`, so the two instances agree on it;
   and were they to differ the term would still move by `type_Lower` and
   `type_Raise`. No constraint on hidden variables is needed for soundness.
3. `irr_free` does not look under the sorts of `tUp` (note 149), so a
   variable declared irrelevant may occur hidden. Harmless for the same
   reason as 1.
4. Stored `Prop` or `SProp` (note 112). `x : tUp Prop Type@{u} True` and
   `x : True` have the same erasure and different `decl_sort`; each is sound
   alone and the mask does not depend on the class. An arity entry cannot
   be stored at `SProp` (150.2). A closed entry of product type could
   (`forall x : nat, sUnit`), and is excluded by `first_order`.
5. Sort entry under a lift, `A : tUp Type@{u+1} s' (tSort Type@{u})`. The
   argument is raised by `type_Lower`, `tUp`, `type_Raise`; the last step
   needs `u'+1 <= s'[u']`, given by the typing of the telescope at the
   target instance, a premise of `conv_up_Ind`.
6. Hidden tower through a variable with an upper bound, constraint
   `u <= k`, argument `tUp Type@{u} Type@{k} (tUp Set Type@{u} nat)` of a
   closed inductive type. The two instances are convertible by `conv_up_up`
   to `tUp Set Type@{k} nat`. This is the case that makes R a conversion
   and not a syntactic equality.
7. Lifted domain or codomain of an arity entry (150.3): brought to the
   canonical arity by `conv_up_dom` and `conv_up_Prod`.

Not examined: blocks with several bodies; let entries are rejected as
before; the interaction of the new arity field clause with a parameter
function wrapped in `tUpA` at its use.

### 150.7 Order of implementation and size

1. Move `erase_annotations`; new definitions; `ind_movable_ea`. pcuic then
   breaks in `PCUICIndMovable.v`, `PCUICFieldRetyping.v`,
   `PCUICChainCollapse.v`, `PCUICNormalInjectivity.v`,
   `PCUICNormalSound.v`, `PCUICNormalComparisonSteps.v`,
   `PCUICComputationalNormalComparison.v`.
2. Tower lemmas and K; R.
3. The seven files above; then the pcuic-typechecker group
   (`PCUICSafeConversionNodeWalk.v`, `PCUICSafeConversionElChains.v`).
4. Set model lemmas of 150.5.
5. Template side: `template_movableb`, `template_movableb_trans`, the
   field `template_instance_mask`, the masked tests, completeness with
   equality of masks.

Steps 1 to 4 change no rule and no root statement. They restate internal
lemmas (`entry_movable_inv`, `entry_chain`, the hypotheses of the walks),
whose old and new texts go in a note with the commit that changes them.
The size is that of notes 126 to 145 again for the entry and field clauses:
the work of several sessions. Nothing of it is started.

### 150.8 If R or K fails

If K fails for the arity entry (for example no inversion of a product
conversion is available without the assumptions in `PCUICFieldRetyping.v`),
the alternative inside option E is to drop the arity clauses from the
erasure test, which contradicts the user's ruling "126 should be extended to
arity"; in that case the work stops with a note and that question goes to
the user. If R fails for `first_order`, closed entries leave the test
entirely and `PExpr`, `Pol`, `VarMap.t` stop being movable.

### 150.9 The main open risk of 150.4, looked at after the note (read, 2026-11-12)

Read: `fields_retype`, `ctor_walk_retype`, `indices_agree`, `ctor_align_parts`
(`pcuic/theories/Conversion/PCUICFieldRetyping.v`) have `wf Σ` in scope and
NO assumption; their one user is `PCUICComputationalNormalSound.v:904`
(soundness of normal forms, also without assumption). Injectivity of products
exists only as `type_ctor_inj_product_injective`
(`PCUICNormalInjectivity.v:676`), under `DeepTypeCtorInjStatement`. So the
risk is real: the arity field case cannot recover the annotations
`sA sB A B` of the field's application from the declared type of the
parameter by inverting a conversion of products, unless the soundness of
normal forms gains that assumption, which it must not.

Way around it, reasoned only: state the arity case of `entry_chain` with the
annotations of the application QUANTIFIED instead of read from the declared
type:

```coq
| tProd _ _ _ (tRel j) (tSort _) (* on [ea ty] *) =>
    forall na sA sB A B na' sA' sB' A' B' x T T',
      typing Σ Γ (tApp na sA sB A B a x) T ->
      typing Σ Γ (tApp na' sA' sB' A' B' a' x) T' ->
      Chain Σ Γ (tApp na sA sB A B a x) (tApp na' sA' sB' A' B' a' x)
```

The field case then applies the chain to the annotations the field carries,
whatever they are. The cost moves to the producers of `entry_chain` (the
raise by `tUpA` through `conv_upA_beta`, the collapse of
`PCUICChainCollapse.v`, the walk of the view), which must prove the chain for
every typed pair of annotations; `conv_upA_beta` already has independent
annotation variables on its two sides (read in its binder list, its premises
were not read). If the producers cannot, option E stops for arity FIELDS, and
by 150.8 that question goes to the user.

### 150.10 The three cheap risks, settled or not (2026-11-12)

(a) Arity field case of `fields_retype` (150.9). READ, not compiled.
`ctor_align_parts` has one user, `ctor_node_align`
(`pcuic/theories/Conversion/PCUICComputationalNormalSound.v:803`), which
already takes `hNorm : DeepNormalizationIn Σ` and
`hInj : DeepTypeCtorInjStatement Σ`. So `fields_retype`, `ctor_walk_retype`
and `ctor_align_parts` may take the same two arguments: internal lemmas, no
root gains a hypothesis. The quantified form proposed in 150.9 is WITHDRAWN:
its producer at a raised argument is `conv_upA_beta`, whose inner application
carries the annotations stored in the `tUpA` node, not free ones, so the
chain cannot be proved for every typed pair of annotations there. What is
needed instead is lemma A1, NOT proved:

```coq
Lemma app_annotations_chain Γ na sA sB A B na' sA' sB' A' B' f a s s' :
  Σ ;;; Γ |- tApp na sA sB A B f a : tSort s ->
  Σ ;;; Γ |- tApp na' sA' sB' A' B' f a : tSort s' ->
  Chain Σ Γ (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f a).
```

Tools read: `inversion_App_parts` (`PCUICNormalSound.v:2255`, gives
`f : tProd na sA sB A B` exactly), `typing_unique` and
`chain_lagree wfΣ hNorm hInj` (as used in
`PCUICNormalAppInjectivity.v:231`: the two products are related, domains
convert, codomains are related by chains), `conv_App` (asks `eq_sort` of the
stored sorts and a CONVERSION of the codomains). A1 follows where the
codomains convert. Where they differ by a lift (`B = tSort l` against
`B' = tUp _ _ (tSort l)`), `conv_App` does not apply; a route through
`conv_η_fun` and `conv_beta` (whose redex and abstraction have independent
annotations) was sketched and not checked. Status: not failed, not proved.
This is the first thing to prove in step 2; if A1 is false at a lifted
codomain, arity fields stop and the question goes to the user.

(b) Valuations in `up_ind_sem` (150.5). READ: the hypotheses of `up_ind_sem`
(`setmodel/theories/ModelSound.v:3121`) are boxed statements quantified over
`v` and `γ` under `satisfies v (global_ext_constraints Σ)`. Every valuation in
scope satisfies the constraints, so `lvl v` agrees on two stored sorts equal
by `eq_sort` (the lemma itself is to prove). The fallback on `setPi` is not
needed.

(c) MEASURED. Probe `/tmp/claude-1004/r77/pt/Q12.v` (output `Q12.out`,
compiled, exit 0): on the quoted closure of `typing`, for each of the 14
blocks with a variance, every entry, field, arity field argument and
constructor index is classified as accepted by a structural clause, accepted
by both `closedn && closedu` and `first_order`, accepted by the closed clause
only (LOST under option E), or rejected by both. Result: NO item is lost.
Closed items found, all `first_order`: fields `positive` (`PExpr.PEX`,
`Pol.Pinj`, `Pol.PX`), `N` (`PExpr.PEpow`), `Op2` (`Formula`), parameter
`nat` (`Params`), and the variable argument of the arity fields of `sigma`,
`sig`, `sigT`, `ex`. `list`, `option`, `prod`, `eq`, `VarMap.t` have
structural clauses only. Rejected by both tests, as before:
`DefaultRelation` (parameter `relation A`, a constant applied to a variable)
and `Formula` (fields `PExpr@{u} T`, not universe closed; variance
Invariant). `sigma` has two projections and is not movable under either
test. The probe is a Template approximation of the test, not the test: it
does not model the early exits of `ind_movable` nor the own occurrence check
in full. Standard library blocks outside this closure were not quoted.

Accepted loss, stated plainly: a closed entry or field whose erasure
contains a constant, a product, an application of a non constructor, a
match and so on makes its block lose cumulativity under option E where the
present test kept it. Concrete example:

```coq
Definition N' := nat.
Polymorphic Cumulative Inductive Tagged@{u} (A : Type@{u}) : Type@{u} :=
| tag : N' -> A -> Tagged A.
```

`Tagged` is movable today (the field `N'` is `closedn` and `closedu`) and is
not under option E (`tConst N'` is not `first_order`); the same block with
`nat` written in place of `N'` stays movable. The same holds for a field
`nat -> nat`.

### 150.11 Old text of the definitions of 150.2 (quoted from `PCUICCumulativitySpec.v` at `c7cbdf127`, comments and lemmas omitted)

```coq
Definition entry_movable (pre : list term) (ty : term) : bool :=
  match ty with
  | tSort _ => true
  | tRel j =>
    match nth_error pre j with
    | Some (tSort _) => true
    | _ => false
    end
  | tProd _ sA sB (tRel j) (tSort l) =>
    match nth_error pre j with
    | Some (tSort lA) => eqb sA lA && eqb sB (Sort.super l)
    | _ => false
    end
  | _ => closedn 0 ty && closedu 0 ty
  end.

Definition entry_sort_ok (d : context_decl) : bool :=
  match d.(decl_type) with
  | tProd _ _ _ _ _ => negb (Sort.is_sprop d.(decl_sort))
  | _ => true
  end.

Fixpoint movable_tel (pre : list term) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => entry_movable pre d.(decl_type) && entry_sort_ok d
    | Some _ => false
    end && movable_tel (d.(decl_type) :: pre) tel
  end.

Fixpoint is_rels (k n : nat) (args : list term) : bool :=
  match args, n with
  | [], 0 => true
  | tRel j :: args, S n => Nat.eqb j (k + n) && is_rels k n args
  | _, _ => false
  end.

Definition own_occurrence (i : inductive) (mdecl : mutual_inductive_body) (k : nat)
    (ty : term) : bool :=
  match ty with
  | tInd j uj args =>
    eqb j i
    && eqb uj (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))
    && is_rels k #|mdecl.(ind_params)| args
  | _ => false
  end.

Definition arity_field_ok (mdecl : mutual_inductive_body) (k : nat) (ty : term) : bool :=
  match ty with
  | tApp na sA sB (tRel jA) (tSort l) (tRel jP) x =>
    closedn k x && closedu 0 x && Nat.leb k jP &&
    match nth_error mdecl.(ind_params) (jP - k) with
    | Some d =>
      match d.(decl_type) with
      | tProd na' sA' sB' (tRel j) (tSort l') =>
        eqb na na' && eqb sA sA' && eqb sB sB' && eqb l l'
        && Nat.eqb jA (k + ((jP - k) + 1 + j))
        && Nat.ltb ((jP - k) + 1 + j) #|mdecl.(ind_params)|
      | _ => false
      end
    | None => false
    end
  | _ => false
  end.

Definition field_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (ty : term) : bool :=
  (closedn k ty && closedu 0 ty)
  || arity_field_ok mdecl k ty
  || match ty with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => match d.(decl_type) with tSort _ => true | _ => false end
       | None => false
       end
     | _ => own && own_occurrence i mdecl k ty
     end.

Fixpoint fields_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => field_ok own i mdecl k d.(decl_type)
    | Some _ => false
    end && fields_ok own i mdecl (S k) tel
  end.

Definition other_entry (ty : term) : bool :=
  match ty with
  | tSort _ => false
  | tProd _ _ _ (tRel _) (tSort _) => false
  | _ => true
  end.

Definition index_ok (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  (closedn k t && closedu 0 t)
  || match t with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => other_entry d.(decl_type)
       | None => false
       end
     | _ => false
     end.

Definition ctor_movable (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) : bool :=
  fields_ok own i mdecl 0 (List.rev cdecl.(cstr_args))
  && forallb (index_ok mdecl #|cdecl.(cstr_args)|) cdecl.(cstr_indices).

Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  if eta_record idecl then false else
  if isCoFinite mdecl.(ind_finite) then false else
  match idecl.(ind_projs) with
  | [] =>
    movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
    && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
    && forallb (ctor_movable (match idecl.(ind_indices) with [] => true | _ => false end)
         i mdecl) idecl.(ind_ctors)
  | _ :: _ => false
  end.

Definition ind_var (i : inductive) (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    : option (list Variance.t) :=
  if ind_movable i mdecl idecl then mdecl.(ind_variance) else None.
```

## 151. Obligations of note 150: A1 is proved; K and R meet a dependency cycle at the telescope entries (decided, to review, 2026-11-13)

### 151.1 A1 is true

`pcuic/theories/Conversion/PCUICErasedMovable.v` (new file) proves, under the two open assumptions
`DeepNormalizationIn Σ` and `DeepTypeCtorInjStatement Σ` taken as section arguments (note 150.10 (a)):

```coq
Lemma app_annotations_chain Γ na sA sB A B na' sA' sB' A' B' f a s s' :
  Σ ;;; Γ |- tApp na sA sB A B f a : tSort s ->
  Σ ;;; Γ |- tApp na' sA' sB' A' B' f a : tSort s' ->
  Chain Σ Γ (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f a).
```

The proof is `conv_app_step` (`PCUICQuotReductRetyping.v`, already in the tree) at the two types of `f`,
which unicity of typing relates by a chain. So arity fields are not sent back: the case where the two
codomains differ by a lift is covered.

### 151.2 K and R are not false, but they are not local lemmas

Once `entry_movable` reads the erasure only, every fact of the form "the stored annotation is the one
typing forces" is a fact of sort unicity. This already holds with no tower of lifts at all. For an arity
entry `f : tProd na sA sB (tRel j) (tSort l)` the old test read

```coq
  | tProd _ sA sB (tRel j) (tSort l) =>
    match nth_error pre j with
    | Some (tSort lA) => eqb sA lA && eqb sB (Sort.super l)
```

and the raise of the argument (`tUpA`, then `conv_up_dom`) used these two syntactic equalities. With the
test of 150.2 typing gives only `tRel j : tSort sA` and `tRel j : tSort lA`, and `tSort l : tSort sB` and
`tSort l : tSort (Sort.super l)`. The equalities `eq_sort sA lA` and `eq_sort sB (Sort.super l)` are then
instances of `sort_of_type_compare` (`PCUICChainCollapse.v`), which rests on `chain_collapse` and on the two
open assumptions. The same holds for a tower in the codomain (`type_UpA` wants a syntactic arity, and
`conv_up_Prod`, `conv_up_up` match the middle sort syntactically) and for excluding a root `tUpA` over an
entry whose erasure is a sort (`chain_prod_sort_absurd`).

The cycle: `movable_ctx_inst` (`PCUICIndMovable.v`) is used by `indV_upper_core` and `indV_upper` in
`PCUICNormalSound.v`, and `PCUICNormalSound.v` is imported by `PCUICChainCollapse.v`, where
`sort_of_type_compare` is proved. So K cannot be used where its consumer stands today.

Consequences for the texts of 150.4:
1. `canon` is not a function of `(pre, ea ty)`: the binder sorts of the canonical arity are stored sorts.
   It is a function of the annotated type.
2. K as a conversion, and R for a `first_order` type that has arguments, need the two open assumptions.
   Only the movement of a TERM through a tower of lifts is free of them (`type_Lower` with
   `inversion_tUp`, back by `type_Raise`), and R for an erasure `tInd j uj []`.

### 151.3 Decision: split `PCUICNormalSound.v`, let the entry lemmas take the two assumptions

Measured: `PCUICChainCollapse.v` uses no name of `PCUICNormalSound.v` defined after line 8651
(`ind_typing_consistent`), and `indV_upper_core` starts at line 8666. So the cycle is broken by a split:

1. `PCUICNormalSound.v` keeps its first part, statements unchanged, free of assumptions.
2. `movable_ctx_inst`, `raise_args_ind_to`, `raise_args_ind`, `conv_Ind_irr_upper` move after
   `PCUICChainCollapse.v` and take the two assumptions.
3. A new file holds `indV_upper_core` to `deep_normal_comparison_sound`, in a section with the two
   assumptions.

Statements that change (old text: no assumption; new text: the same conclusion with
`(hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)` added):
`normal_derivation_comparison_sound`, `deep_normal_comparison_sound`, and the four lemmas of item 2.
Every file that uses them already holds both assumptions in a section, and
`comp_deep_normal_comparison_sound` already takes them. No root theorem of the safechecker may gain a
hypothesis from this: to be checked at the gate on the statement of each root, not on its axioms only.

The alternative, keeping the entry lemmas free of assumptions, admits no arity entry at all, hence drops
`sigT` and `ex`, against the ruling that note 126 extends to arities.

### 151.4 Telescope entries inside `PCUICChainCollapse.v`

`args_chain_trans` and `args_chain_of_conv` stand before `chain_collapse`, so they cannot use sort
unicity. They are to be redone on the erased shapes with the free movement of terms through towers and
`conversion_retype`. If a `first_order` entry with arguments cannot be handled there, telescope ENTRIES
are restricted to closed nodes without arguments (`tInd j uj []`), and the full `first_order` class is
kept for FIELDS. Measured on the 14 variance blocks (150.10 (c)): no block is lost by that restriction.
This item is open until the proofs are written.

## 152. The entry relation under the erased test: clauses guarded by typing; the meaning of the injectivity assumption (decided, to review, 2026-11-13)

### 152.1 Two files added, no statement changed

`pcuic/theories/PCUICLiftTower.v`: `up_core` strips the lifts `tUp` at the root of a type. Free of every
assumption: `tower_lower` (`T : tSort s -> t : T -> t : up_core T`), `tower_raise`, `chain_to_core`,
`chain_from_core`, `chain_same_core`.

`pcuic/theories/PCUICEraseAnnotations.v`: `erase_annotations` (`ea`), `erase_context`, `erase_def`,
`erase_lift`, `erase_subst`, `erase_subst_instance`, moved verbatim out of
`Conversion/PCUICErasureSimulation.v` (which now exports the new file), so that
`PCUICCumulativitySpec.v` can read the erasure (note 150.1).

### 152.2 `entry_chain` has to change, and it sits inside an open assumption

`entry_chain` (`Conversion/PCUICNormalInjectivity.v`) matches the annotated entry type:

```coq
  match ty with
  | tSort _ => Chain Σ Γ a a'
  | tProd na sA sB (tRel j) (tSort l) => forall x, typing Σ Γ x (nth j s (tRel 0)) -> Chain Σ Γ (tApp ...) (tApp ...)
  | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
  end
```

It is reached from the conclusion of the open assumption `DeepTypeCtorInjStatement` (through
`ind_args_chain`). Under the erased test of note 150 an entry `tUp s s' (tSort l)` is movable, falls in the
last clause, and the assumption would then claim that an argument and its lift convert: false. So the
definition must follow the test. The TEXT of the assumption does not change; what it unfolds to does.
This is to be reviewed as a change of an assumption.

### 152.3 Planned text (not yet in the tree)

A lift `tUpA` at the root of an entry is erased by `ea`, cannot be excluded before `chain_collapse`
(that needs `chain_prod_sort_absurd`), and no rule lowers a term through it. So the clauses are guarded by
typing instead of resting on the test:

```coq
  match ea ty with
  | tSort _ => forall S, typing Σ Γ a (tSort S) -> Chain Σ Γ a a'
  | tProd _ _ _ (tRel j) (tSort _) =>
      match up_core ty with
      | tProd na sA sB D C =>
          forall x S,
            typing Σ Γ (tApp na sA@[u] sB@[u] (subst0 s D@[u]) (subst s 1 C@[u]) a x) (tSort S) ->
            Chain Σ Γ (tApp na sA@[u] sB@[u] (subst0 s D@[u]) (subst s 1 C@[u]) a x)
                      (tApp na sA@[u'] sB@[u'] (subst0 s' D@[u']) (subst s' 1 C@[u']) a' x)
      | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
      end
  | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
  end
```

With the guards, transitivity of the relation needs no movability hypothesis (the middle typing is the
target of a chain from a typed source), and the relation is produced from a conversion of arguments by
`conversion_retype` and `tower_lower`. Reasoned, not yet proved.

### 152.4 Order of work

The erased machinery is developed additively, under new names in new files, with pcuic green at each
commit; the definitions of `PCUICCumulativitySpec.v` are switched and `PCUICNormalSound.v` is split
(note 151.3) in one step once the new lemmas are proved.

### 152.5 Text as implemented: the classification reads the lift cores, not the erasure

Compiled in `pcuic/theories/Conversion/PCUICErasedEntryChain.v` (the planned text of 152.3 is superseded):

```coq
  match up_core ty with
  | tSort _ => forall S, typing Σ Γ a (tSort S) -> Chain Σ Γ a a'
  | tProd na sA sB D C =>
      match up_core D with
      | tRel _ =>
          match up_core C with
          | tSort _ => forall x S, typing Σ Γ (tApp na sA@[u] sB@[u] (subst0 s D@[u]) (subst s 1 C@[u]) a x) (tSort S) ->
                       Chain Σ Γ (tApp ... u ... s ... a x) (tApp ... u' ... s' ... a' x)
          | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
          end
      | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
      end
  | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
  end
```

Reason: `ea` also erases `tUpA`. A `tUpA` over a sort or at the root of an arity entry is ill typed, but
showing so needs `chain_prod_sort_absurd`, which comes after the collapse of chains. `up_core` strips `tUp`
only, so on such a ghost entry the relation falls back to the conversion clause, which is always derivable
from a conversion of arguments and is vacuous on a typed declaration. On every typed entry the two
classifications agree (to be proved after the collapse, with the movability test, which does read `ea`).
The relation no longer mentions the earlier entries `pre`: the domain `D` of an arity entry is a tower over
any variable, and the conversion of the two instances of the tower is proved from the conversion of the
earlier arguments.

Proved, with `wf Σ` only and no movability hypothesis:
`entry_chain_e_trans`, `args_chain_e_trans` (`PCUICErasedEntryChain.v`);
`tower_inst_conv`, `entry_chain_e_of_conv`, `args_chain_e_of_conv` (`PCUICErasedArgsChain.v`), the last
under `forall l, eq_sort Σ l@[u] l@[u']`, `forall l, wf_sort Σ l@[u] -> wf_sort Σ l@[u']`, and a telescope
without let entries.

## 153. The erased test as a module beside the current one; shape lemmas after the collapse (decided, to review, 2026-11-13)

### 153.1 `Er`: the text of note 150.2, not yet the definition the rules use

`pcuic/theories/PCUICErasedMovableTest.v` holds, in a module `Er`, the definitions of note 150.2 verbatim
(`first_order`, `entry_movable`, `movable_tel`, `arity_field_ok`, `field_ok`, `fields_ok`, `other_entry`,
`index_ok`, `ctor_movable`, `ind_movable`), with `Er.entry_movable_ea` and `Er.first_order_subst_instance`
(`first_order k e = true -> e@[u] = e`). `conv_up_Ind` and `conv_Construct_irr` still read the OLD
`ind_movable` of `PCUICCumulativitySpec.v`: no rule and no statement changed in this commit. The lemmas
over the new test are proved against `Er` first, with pcuic green, and the switch (replace the text in the
spec, drop the module) is one later step.

### 153.2 Shape lemmas (under the normalization and injectivity assumptions)

`pcuic/theories/Conversion/PCUICErasedMovable.v`, section with `hNorm` and `hInj`:
`upA_not_sorted` (`tUpA T s' f : tSort s -> False`), `sorted_ea_sort`
(`T : tSort s -> ea T = tSort l -> up_core T = tSort l`), `sorted_ea_rel`, `sorted_ea_arity`
(`ea T = tProd n a b (tRel j) (tSort l)` gives `up_core T = tProd na sA sB D C` with
`up_core D = tRel j` and `up_core C = tSort l`). They are what makes the classification of
`entry_chain_e` (on `up_core`, note 152.5) agree with the classification of `Er.entry_movable` (on `ea`)
on a typed telescope. They need the two assumptions because excluding an arity lift at a type position
goes through `chain_prod_sort_absurd`.

Consequence for the order of files (note 151.3 stands): every lemma that reads the erased test on a typed
entry comes after `PCUICChainCollapse.v`.

## 154. The closed clause accepts argument free nodes only; obligation K becomes a chain (decided, to review, 2026-11-13)

### 154.1 `first_order`, old and new text

Old text (note 150.2):

```coq
Fixpoint first_order (k : nat) (e : term) : bool :=
  match e with
  | tRel j => Nat.ltb j k
  | tInd _ uj args | tConstruct _ _ uj args =>
    closedu_instance 0 uj && forallb (first_order k) args
  | _ => false
  end.
```

New text (`Er.first_order`, `pcuic/theories/PCUICErasedMovableTest.v`):

```coq
Definition first_order (k : nat) (e : term) : bool :=
  match e with
  | tRel j => Nat.ltb j k
  | tInd _ uj [] | tConstruct _ _ uj [] => closedu_instance 0 uj
  | _ => false
  end.
```

Reason. Obligation R of note 150.4 is not false for a node with arguments, but its proof is a
congruence over nested argument lists: `conv_Ind` and `conv_Construct` along the telescopes of
arbitrary blocks, with lifts and arity lifts hidden inside the arguments, each stored sort compared by
unicity of sorts. For an argument free node the two instances of the type have the SAME core under
their lifts, and R is `chain_same_core` (`PCUICLiftTower.v`). Note 150.2 already says that wider
classes come later, each with its own proof of R.

Loss, beyond note 150.10: a closed entry, field, index or arity field argument whose erasure is an
inductive type or a constructor WITH arguments (`list nat`, `S O`, `@nil nat`). The closed items
measured on the 14 variance blocks of the `typing` target (PROGRESS 256: `positive`, `N`, `Op2`,
`nat`) are all argument free.

### 154.2 K is not proved as stated; the raise goes through chains

The text of K in note 150.4 asks for a canonical type `canon pre (ea ty)` and a CONVERSION
`ty =s tUp s0 s (canon ..)`. The canonical arity cannot be a function of the erasure (its binder sorts
are stored annotations), and the conversion collapses a tower of lifts, which needs unicity of sorts.
What the consumers need is weaker and is what is proved: the argument of an entry at instance `u`
is retyped at the entry at the upper instance through a CHAIN of types
(`chain_retype`), built from `along_chain_to` / `along_chain_from` (lifts of a declared type, at an
instance and a substitution), `prod_cod_chain_of` and `prod_dom_chain_of`
(`pcuic/theories/Conversion/PCUICProductChains.v`: a chain of codomains, or of domains under a sort
codomain, gives a chain of products). These two lemmas use the normalization and injectivity
assumptions (unicity of sorts).

### 154.3 The raised argument

`raise_arg_e` (`pcuic/theories/Conversion/PCUICErasedRaise.v`) reads the declared type through
`up_core`: a sort entry gives `tUp l@u l@uJ a`; an arity entry `tProd na sA sB D C` (cores `tRel _`
and `tSort l`) gives `tUpA (tProd na sA@uJ (super l@u) (subst0 sJ D@[uJ]) (tSort l@u)) l@uJ a`;
otherwise `a`. One lift at most, so `up_shape` in `conv_up_Ind` keeps its text.

### 154.4 Open: terms with an accepted erasure

A constructor index or the argument of an arity field is a TERM; its erasure hides lifts that, after
instantiation, are not excludable (`eq Type nat nat`). The plan is to exclude them in the generic
context of the declaration (`on_cindices`), by the absurdity of a chain from a sort or a product to a
type whose core is a variable or an inductive type. Not proved yet.

## 155. The normal form layer read through the towers of lifts (decided, to review, 2026-11-13)

### 155.1 What is added

New file `pcuic/theories/Conversion/PCUICTowerNormal.v`, beside the old walk
of `PCUICNormalSound.v` (the specification still uses the old test; the
switch of note 150.7 is not in this commit). Nothing existing is changed.

The reader of the declared type of an argument, old text
(`PCUICNormalForms.v`):

```coq
Definition el_arg (u : Instance.t) (ty : term) (a : normal_form) : normal_form :=
  match ty with
  | tSort l => nfEl (subst_instance_sort u l) a
  | tProd _ _ _ (tRel _) (tSort l) =>
    match a with
    | nfLambda _ _ _ _ _ body => nfElFam (subst_instance_sort u l) body
    | _ => a
    end
  | _ => a
  end.
```

New text, beside it:

```coq
Definition el_arg_e (u : Instance.t) (ty : term) (a : normal_form) : normal_form :=
  match up_core ty with
  | tSort l => nfEl (subst_instance_sort u l) a
  | tProd _ _ _ D C =>
    match up_core D, up_core C with
    | tRel _, tSort l =>
      match a with
      | nfLambda _ _ _ _ _ body => nfElFam (subst_instance_sort u l) body
      | _ => a
      end
    | _, _ => a
    end
  | _ => a
  end.
```

`up_core` strips the lifts at the root of a type. On a declared type with
no lift the two readers agree.

### 155.2 Consequence for an open assumption, to judge

`el_args` occurs in the rules `dn_type_indV` and `dn_normal_indV` of the
normalization judgment. At the switch `el_arg` takes the body of
`el_arg_e`, so the UNFOLDED content of `DeepNormalizationIn` changes while
its text does not, exactly as note 152.2 says for
`DeepTypeCtorInjStatement` through `entry_chain`. The change concerns only
blocks with `ind_variance = Some _` whose declared telescope has an entry
written with a lift at its root (or at the root of the domain or codomain
of an arity entry); on every other block the two readers compute the same
form.

### 155.3 Statements proved (assumptions: `wf Σ`, `DeepNormalizationIn Σ`, `DeepTypeCtorInjStatement Σ`)

- `tower_sort_step`, `tower_sort_red`: a weak head reduction of a tower over
  a sort keeps the sort at the core.
- `tower_prod_step`, `tower_prod_red`, `tower_prod_whnf`: a tower over a
  product reduces to towers over products with the same binder, domain sort
  and domain, and its weak head normal form IS that product.
- `tower_sort_normal_is_type`: a term normalized at a tower over a sort has
  the form its normalization as a type gives.
- `deep_normal_at_tower_prod_inv`: a term normalized at a tower over an
  arity is a lambda form. The old `deep_normal_at_prod_inv` asked
  `Sort.is_sprop sA = false`, which the old test supplied by
  `entry_sort_ok`; the new one asks `up_core C = tSort l` and refutes the
  `SProp` case by typing (`tower_arity_not_sprop`), so `entry_sort_ok` is
  not needed (note 150.2).
- `arity_raise_conv_e`, `arity_walk_conv`: the raised forms of two arity
  arguments are convertible. The old `arity_raise_conv_red` is not reused:
  its domain is the canonical `tUp a J X`, while the erased raise annotates
  with the declared domain at the upper instance, which is a tower.
- `indV_args_walk_e`: the walk. Old hypothesis removed:
  `All (fun d => forall l, arity_concl (decl_type d) = Some l -> wf_sort Σ l@uJ) tel`.
  New hypotheses: the two raised argument lists are typed against the
  declared telescope at the upper instance (`ctx_inst`, both in the left
  context). The caller gets them from `movable_ctx_inst_e`.

## 156. Open point 154.4: a term with an accepted erasure, at the type of an index or of an arity argument, carries no lift (decided, to review, 2026-11-13)

### 156.1 Decision

Point 154.4 is settled by a PROOF, not by a change of the test. The test
reads the erasure only, so it cannot see a lift; no text of the test
changes.

### 156.2 Statements proved (`pcuic/theories/Conversion/PCUICErasedFieldRetyping.v`; assumptions `wf Σ`, `DeepNormalizationIn Σ`, `DeepTypeCtorInjStatement Σ`)

```coq
Definition atom (X : term) : bool :=
  match X with tRel _ | tInd _ _ _ => true | _ => false end.

Lemma chain_former_atom_absurd {Γ W X s0} :
  (match W with tSort _ | tProd _ _ _ _ _ => True | _ => False end) ->
  typing Σ Γ W (tSort s0) -> atom X = true -> whnf Σ Γ X -> Chain Σ Γ W X -> False.

Lemma no_lift_at_atom {Γ t T X k} :
  typing Σ Γ t T -> Chain Σ Γ T X -> atom X = true -> whnf Σ Γ X ->
  Er.first_order k (ea t) = true -> ea t = t.
```

A lift `tUp s s' A` has a sort for type and an arity lift `tUpA P K f` has a
product for type; neither is related by a chain to a variable that is not a
let or to a node of an inductive type. So a term whose erasure is a
variable or an argument free node, typed at such a type, is its own
erasure.

### 156.3 Where it applies

The context in which the parameters and the fields are variables is
`Γ ,,, cstr_telescope i mdecl cdecl u`, well formed IN `Σ` by
`conv_boundary_cstr_telescope`; no change of global environment is needed,
so the two assumptions on `Σ` apply. There:

- a constructor index is typed at the declared type of its index entry,
  whose erasure the test restricts (`other_entry` and `entry_movable`) to a
  variable or an argument free node;
- the argument `x` of an arity field `P x` is typed at the domain of the
  type of `P`, related by a chain to the domain of the declared type of the
  parameter, whose erasure is a variable.

### 156.4 What the lemma does not cover (not a loss of the test, work left)

- The HEAD of an arity field may carry arity lifts: `tApp (tUpA P K (tRel jP)) x`
  is typable and erases to `tApp (tRel jP) x`. It is not excluded; it is
  related by a chain to the application of the core
  (`conv_upA_beta` then a lowering).
- The arguments of an occurrence of the block itself in a field (clause
  `own_occurrence`) erase to the parameters; an argument at a sort
  parameter may be a tower of lifts over the variable (for instance the
  trivial lift `tUp l l A`). The two nodes are then related through the
  entry relation of their arguments (`args_chain_e`), not literally equal
  to the nodes over the parameters. Not proved yet.

## 157. The block's own occurrence in a field is accepted only under plain parameters (decided, to review, 2026-11-13)

**157.1 What changes.** In the erased test (module `Er` of
`pcuic/theories/PCUICErasedMovableTest.v`, not yet the test of the
specification) the flag `own`, which allows a field whose type is the block
itself at its parameters, was "the block has no index". Old text, inside
`Er.ind_movable`:

```
&& forallb (ctor_movable (match idecl.(ind_indices) with [] => true | _ => false end)
     i mdecl) idecl.(ind_ctors)
```

New text:

```
Definition own_entry (ty : term) : bool :=
  match ea ty with
  | tSort _ => true
  | tInd _ uj [] => closedu_instance 0 uj
  | _ => false
  end.

Definition own_params (mdecl : mutual_inductive_body) (idecl : one_inductive_body) : bool :=
  match idecl.(ind_indices) with
  | [] => forallb (fun d => match d.(decl_body) with Some _ => false | None => own_entry d.(decl_type) end)
            mdecl.(ind_params)
  | _ :: _ => false
  end.

... && forallb (ctor_movable (own_params mdecl idecl) i mdecl) idecl.(ind_ctors)
```

**157.2 Why.** The test reads the erasure of the field type, so the field
`tInd i X args0` is only known to have arguments that ERASE to the parameter
variables. Each argument may carry lifts: at a sort parameter a trivial tower
`tUp l l' A` with `l` and `l'` equal sorts, at an arity parameter a `tUpA`.
The retyping of the fields needs the node at these arguments to be convertible
to the node at the parameter values. This is proved
(`own_core_conv` in `Conversion/PCUICErasedFieldRetyping.v`) when every
parameter entry is a sort (the tower is trivial by sort unicity and antisymmetry,
`tower_var_conv`, rule `conv_up_refl`) or a closed node without argument (a lift
at such a type is absurd, `atom_var_literal`). It is not proved at an arity
parameter (it would need an eta argument for a trivial arity lift) nor at a
parameter whose type is an earlier parameter (the instantiated type is then an
arbitrary type of the ambient context, where a lift cannot be refuted).

**157.3 What is lost in phase 1.** A block with a recursive field is not
movable as soon as one of its parameters is an arity or has a variable type.
Concrete blocks:

```
Inductive dlist (A : Type) (P : A -> Type) :=
| dnil | dcons : forall a : A, P a -> dlist A P -> dlist A P.

Inductive t (A : Type) (a : A) := c : t A a -> t A a.
```

`list`, `option`, `prod`, `sigT`, `ex` and a `vector` like block without index
are unaffected (`sigT` and `ex` have an arity parameter and no recursive
field). The Template test must mirror the flag.

**157.4 Statements proved** (section with `wfΣ`, `hNorm`, `hInj`):

```
Lemma tower_var_leq t : forall Γ σ k u j s r,
  ea t = tRel j ->
  typing Σ Γ (subst σ k t@[u]) (tSort s) -> typing Σ Γ (subst σ k (tRel j)) (tSort r) ->
  leq_sort Σ r s.
Lemma tower_var_conv t : forall Γ σ k u j s r,
  ea t = tRel j ->
  typing Σ Γ (subst σ k t@[u]) (tSort s) -> typing Σ Γ (subst σ k (tRel j)) (tSort r) ->
  eq_sort Σ r s ->
  conv Γ (subst σ k t@[u]) (subst σ k (tRel j)) (tSort s).
Lemma own_core_conv {Γ i mdecl idecl u} {fs ps : list term} {args0 S} :
  declared_inductive Σ i mdecl idecl ->
  Er.own_params mdecl idecl = true ->
  #|ps| = #|mdecl.(ind_params)| ->
  is_rels #|fs| #|mdecl.(ind_params)| (map ea args0) = true ->
  ctx_inst (typing Σ) Γ (List.rev ps) (List.rev (subst_instance u mdecl.(ind_params))) ->
  typing Σ Γ (tInd i u (map (fun t => subst0 (fs ++ ps) t@[u]) args0)) (tSort S) ->
  convSpec0 typing Σ Γ (tInd i u (map (fun t => subst0 (fs ++ ps) t@[u]) args0))
    (tInd i u (List.rev ps)) (tSort S).
```

## 158. The switch: the specification tests movability on the erased declaration (decided, to review, 2026-11-13)

This note records the switch planned in note 150.7 (option E). It is written
with the commit that implements it.

### 158.1 Decision

The test `ind_movable` of `pcuic/theories/PCUICCumulativitySpec.v`, the guard
of the rule `conv_up_Ind` and the test behind `ind_var`, now reads only
`erase_annotations` (`ea`) of the declared types. The old test, which matched
the annotated declared types, is removed, with the duplicate module `Er` and
its file `PCUICErasedMovableTest.v`. The texts of `ind_var`, `up_shape`,
`conv_up_Ind` and `conv_Construct_irr` are unchanged. A block with
`ind_variance = None` is not concerned: `ind_var` returns `None` for it before
and after, and `conv_up_Ind` has the premise `ind_variance = Some v`.

### 158.2 The test, old text (removed)

```coq

(** A telescope is MOVABLE when it has no let entry and each entry's type is
    a sort, a variable bound to an earlier sort entry, an arity over such a
    variable ([forall _ : X, Type l], stored annotations compared), or a type
    with neither variables nor universe variables; a product typed entry must
    not be stored at [SProp] ([entry_sort_ok]).  Arguments walking such a telescope at one instance can be
    raised to arguments walking it at a larger instance
    ([PCUICIndMovable.movable_ctx_inst]); [conv_up_Ind] fires only for a block
    whose telescope is movable (TO_REVIEW notes 126 and 127). *)
Definition entry_movable (pre : list term) (ty : term) : bool :=
  match ty with
  | tSort _ => true
  | tRel j =>
    match nth_error pre j with
    | Some (tSort _) => true
    | _ => false
    end
  | tProd _ sA sB (tRel j) (tSort l) =>
    match nth_error pre j with
    | Some (tSort lA) => eqb sA lA && eqb sB (Sort.super l)
    | _ => false
    end
  | _ => closedn 0 ty && closedu 0 ty
  end.

(** An entry whose declared type is a product stores a sort that is not
    [SProp]: a family of types lives in a [Type].  The stored annotation is
    compared, never forced (TO_REVIEW note 127). *)
Definition entry_sort_ok (d : context_decl) : bool :=
  match d.(decl_type) with
  | tProd _ _ _ _ _ => negb (Sort.is_sprop d.(decl_sort))
  | _ => true
  end.

(** [pre] lists the declared types of the entries already walked, the most
    recent first. *)
Fixpoint movable_tel (pre : list term) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => entry_movable pre d.(decl_type) && entry_sort_ok d
    | Some _ => false
    end && movable_tel (d.(decl_type) :: pre) tel
  end.

(** [is_rels k n args]: [args] are the [n] variables above the [k] most
    recent ones, the outermost first. *)
Fixpoint is_rels (k n : nat) (args : list term) : bool :=
  match args, n with
  | [], 0 => true
  | tRel j :: args, S n => Nat.eqb j (k + n) && is_rels k n args
  | _, _ => false
  end.

(** The block's own type at its parameters, under [k] fields. *)
Definition own_occurrence (i : inductive) (mdecl : mutual_inductive_body) (k : nat)
    (ty : term) : bool :=
  match ty with
  | tInd j uj args =>
    eqb j i
    && eqb uj (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))
    && is_rels k #|mdecl.(ind_params)| args
  | _ => false
  end.

(** A field whose type is an arity parameter applied to a term built from
    earlier fields only, as the second field of a dependent pair: the
    annotations of the application are those of the declared type of the
    parameter (TO_REVIEW note 137). *)
Definition arity_field_ok (mdecl : mutual_inductive_body) (k : nat) (ty : term) : bool :=
  match ty with
  | tApp na sA sB (tRel jA) (tSort l) (tRel jP) x =>
    closedn k x && closedu 0 x && Nat.leb k jP &&
    match nth_error mdecl.(ind_params) (jP - k) with
    | Some d =>
      match d.(decl_type) with
      | tProd na' sA' sB' (tRel j) (tSort l') =>
        eqb na na' && eqb sA sA' && eqb sB sB' && eqb l l'
        && Nat.eqb jA (k + ((jP - k) + 1 + j))
        && Nat.ltb ((jP - k) + 1 + j) #|mdecl.(ind_params)|
      | _ => false
      end
    | None => false
    end
  | _ => false
  end.

(** The type of a field that follows [k] fields.  [own] tells whether the
    block's own type may occur: it may when the body has no index. *)
Definition field_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (ty : term) : bool :=
  (closedn k ty && closedu 0 ty)
  || arity_field_ok mdecl k ty
  || match ty with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => match d.(decl_type) with tSort _ => true | _ => false end
       | None => false
       end
     | _ => own && own_occurrence i mdecl k ty
     end.

Fixpoint fields_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => field_ok own i mdecl k d.(decl_type)
    | Some _ => false
    end && fields_ok own i mdecl (S k) tel
  end.

(** An entry that [entry_chain] relates by a conversion. *)
Definition other_entry (ty : term) : bool :=
  match ty with
  | tSort _ => false
  | tProd _ _ _ (tRel _) (tSort _) => false
  | _ => true
  end.

(** An index of a constructor's conclusion, under [k] fields: a term that
    mentions neither a parameter nor a universe of the block, or a parameter
    whose entry is related by a conversion. *)
Definition index_ok (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  (closedn k t && closedu 0 t)
  || match t with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => other_entry d.(decl_type)
       | None => false
       end
     | _ => false
     end.

(** A constructor whose fields and conclusion can be read at another node
    of the block (TO_REVIEW note 130). *)
Definition ctor_movable (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) : bool :=
  fields_ok own i mdecl 0 (List.rev cdecl.(cstr_args))
  && forallb (index_ok mdecl #|cdecl.(cstr_args)|) cdecl.(cstr_indices).

(** The telescope is movable, every index is compared by a conversion, and
    every constructor is movable.  The block's own type may be a field type
    when the body has no index.  A body with primitive projections is not
    movable: its projection nodes store an instance and parameters, and no
    rule compares two such nodes across instances (TO_REVIEW note 131).  A
    coinductive block is not movable: the constructor rule relates two
    constructors whose parameters are not convertible, which the
    injectivity assumed for coinductive constructors excludes (TO_REVIEW
    note 134). *)
Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  if eta_record idecl then false else
  if isCoFinite mdecl.(ind_finite) then false else
  match idecl.(ind_projs) with
  | [] =>
    movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
    && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
    && forallb (ctor_movable (match idecl.(ind_indices) with [] => true | _ => false end)
         i mdecl) idecl.(ind_ctors)
  | _ :: _ => false
  end.

Lemma ind_movable_no_projs i mdecl idecl : ind_movable i mdecl idecl = true ->
  idecl.(ind_projs) = [].
Proof.
  unfold ind_movable. destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|].
  destruct (ind_projs idecl); [reflexivity|discriminate].
Qed.

(** A record with eta is not movable either: with no projection declared,
    that is the block with one constructor, no index and no field, whose
    values are compared by eta (TO_REVIEW note 131). *)
Lemma ind_movable_no_eta i mdecl idecl : ind_movable i mdecl idecl = true ->
  eta_record idecl = false.
Proof.
  unfold ind_movable. destruct (eta_record idecl); [discriminate|reflexivity].
Qed.

Lemma ind_movable_finite i mdecl idecl : ind_movable i mdecl idecl = true ->
  isCoFinite mdecl.(ind_finite) = false.
Proof.
  unfold ind_movable. destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|reflexivity].
Qed.

Lemma ind_movable_tel i mdecl idecl : ind_movable i mdecl idecl = true ->
  movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))) = true.
Proof.
  unfold ind_movable. destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|].
  destruct (ind_projs idecl); [|discriminate].
  destruct (movable_tel _ _); [reflexivity|discriminate].
Qed.

(** The variance the conversion rules use: the declared one when the
    block is movable, none otherwise. *)
Definition ind_var (i : inductive) (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    : option (list Variance.t) :=
  if ind_movable i mdecl idecl then mdecl.(ind_variance) else None.
```

### 158.3 The test, new text

`is_rels` and `own_occurrence` are kept as they were. The rest is:

```coq
  end.

(** Inductive types and constructors at universe closed instances, applied
    to such terms, and variables below [k]. *)
Definition first_order (k : nat) (e : term) : bool :=
  match e with
  | tRel j => Nat.ltb j k
  | tInd _ uj [] | tConstruct _ _ uj [] => closedu_instance 0 uj
  | _ => false
  end.

(** [pre] lists the ERASED declared types of the entries already walked. *)
Definition entry_movable (pre : list term) (ty : term) : bool :=
  match ea ty with
  | tSort _ => true
  | tRel j =>
    match nth_error pre j with Some (tSort _) => true | _ => false end
  | tProd _ _ _ (tRel j) (tSort _) =>
    match nth_error pre j with Some (tSort _) => true | _ => false end
  | e => first_order 0 e
  end.

Fixpoint movable_tel (pre : list term) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => entry_movable pre d.(decl_type)
    | Some _ => false
    end && movable_tel (ea d.(decl_type) :: pre) tel
  end.

Definition arity_field_ok (mdecl : mutual_inductive_body) (k : nat) (ty : term) : bool :=
  match ea ty with
  | tApp _ _ _ _ _ (tRel jP) x =>
    first_order k x && Nat.leb k jP &&
    match option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) (jP - k)) with
    | Some (tProd _ _ _ (tRel j) (tSort _)) =>
      Nat.ltb ((jP - k) + 1 + j) #|mdecl.(ind_params)|
    | _ => false
    end
  | _ => false
  end.

Definition field_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (ty : term) : bool :=
  first_order k (ea ty)
  || arity_field_ok mdecl k ty
  || match ea ty with
     | tRel j =>
       Nat.leb k j &&
       match option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) (j - k)) with
       | Some (tSort _) => true
       | _ => false
       end
     | e => own && own_occurrence i mdecl k e
     end.

Fixpoint fields_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => field_ok own i mdecl k d.(decl_type)
    | Some _ => false
    end && fields_ok own i mdecl (S k) tel
  end.

Definition other_entry (ty : term) : bool :=
  match ea ty with
  | tSort _ => false
  | tProd _ _ _ (tRel _) (tSort _) => false
  | _ => true
  end.

Definition index_ok (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  first_order k (ea t)
  || match ea t with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => other_entry d.(decl_type)
       | None => false
       end
     | _ => false
     end.

Definition ctor_movable (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) : bool :=
  fields_ok own i mdecl 0 (List.rev cdecl.(cstr_args))
  && forallb (index_ok mdecl #|cdecl.(cstr_args)|) cdecl.(cstr_indices).

(** A parameter entry under which the block's own occurrence is accepted:
    its erased type is a sort or a closed node without argument. *)
Definition own_entry (ty : term) : bool :=
  match ea ty with
  | tSort _ => true
  | tInd _ uj [] => closedu_instance 0 uj
  | _ => false
  end.

Definition own_params (mdecl : mutual_inductive_body) (idecl : one_inductive_body) : bool :=
  match idecl.(ind_indices) with
  | [] => forallb (fun d => match d.(decl_body) with Some _ => false | None => own_entry d.(decl_type) end)
            mdecl.(ind_params)
  | _ :: _ => false
  end.

Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  if eta_record idecl then false else
  if isCoFinite mdecl.(ind_finite) then false else
  match idecl.(ind_projs) with
  | [] =>
    movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
    && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
    && forallb (ctor_movable (own_params mdecl idecl) i mdecl) idecl.(ind_ctors)
  | _ :: _ => false
  end.
```

Differences in what is accepted, already recorded: `entry_sort_ok` is gone
(note 150), a closed entry or field must be `first_order` (note 154.1: a
variable, or an inductive type or constructor without argument at a universe
closed instance), the block's own occurrence needs `own_params` (note 157).

### 158.4 Definitions that follow the test, old and new

These three definitions matched the annotated declared type; they now read
its core under the stuck lifts (`up_core`, moved from `PCUICLiftTower.v` to
`PCUICEraseAnnotations.v`, text unchanged).

`el_arg` (`Conversion/PCUICNormalForms.v`), old:

```coq
Definition el_arg (u : Instance.t) (ty : term) (a : normal_form) : normal_form :=
  match ty with
  | tSort l => nfEl (subst_instance_sort u l) a
  | tProd _ _ _ (tRel _) (tSort l) =>
    match a with
    | nfLambda _ _ _ _ _ body => nfElFam (subst_instance_sort u l) body
    | _ => a
    end
  | _ => a
  end.
```

new:

```coq
Definition el_arg (u : Instance.t) (ty : term) (a : normal_form) : normal_form :=
  match up_core ty with
  | tSort l => nfEl (subst_instance_sort u l) a
  | tProd _ _ _ D C =>
    match up_core D, up_core C with
    | tRel _, tSort l =>
      match a with
      | nfLambda _ _ _ _ _ body => nfElFam (subst_instance_sort u l) body
      | _ => a
      end
    | _, _ => a
    end
  | _ => a
  end.
```

`raise_arg` (`Conversion/PCUICIndMovable.v`), old:

```coq
Definition raise_arg (u uJ : Instance.t) (sJ : list term) (ty a : term) : term :=
  match ty with
  | tSort l => tUp (subst_instance_sort u l) (subst_instance_sort uJ l) a
  | tProd na sA sB (tRel j) (tSort l) =>
    tUpA (tProd na (subst_instance_sort uJ sA) (subst_instance_sort u sB)
            (nth j sJ (tRel 0)) (tSort (subst_instance_sort u l)))
      (subst_instance_sort uJ l) a
  | _ => a
  end.
```

new:

```coq
Definition raise_arg (u uJ : Instance.t) (sJ : list term) (ty a : term) : term :=
  match up_core ty with
  | tSort l => tUp (subst_instance_sort u l) (subst_instance_sort uJ l) a
  | tProd na sA sB D C =>
    match up_core D, up_core C with
    | tRel _, tSort l =>
      tUpA (tProd na (subst_instance_sort uJ sA) (Sort.super (subst_instance_sort u l))
              (subst0 sJ D@[uJ]) (tSort (subst_instance_sort u l)))
        (subst_instance_sort uJ l) a
    | _, _ => a
    end
  | _ => a
  end.
```

`entry_chain` (was in `Conversion/PCUICNormalInjectivity.v`, now the one of
`Conversion/PCUICErasedEntryChain.v`, notes 152 and 155), old:

```coq
Definition entry_chain {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
    (u u' : Instance.t) (s s' : list term) (ty : term) (a a' : term) : Type :=
  match ty with
  | tSort _ => Chain Σ Γ a a'
  | tProd na sA sB (tRel j) (tSort l) =>
      forall x, typing Σ Γ x (nth j s (tRel 0)) ->
        Chain Σ Γ
          (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
             (nth j s (tRel 0)) (tSort (subst_instance_sort u l)) a x)
          (tApp na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
             (nth j s' (tRel 0)) (tSort (subst_instance_sort u' l)) a' x)
  | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
  end.
```

new:

```coq
Definition entry_chain {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
    (u u' : Instance.t) (s s' : list term) (ty : term) (a a' : term) : Type :=
  match up_core ty with
  | tSort _ => forall S, typing Σ Γ a (tSort S) -> Chain Σ Γ a a'
  | tProd na sA sB D C =>
      match up_core D with
      | tRel _ =>
          match up_core C with
          | tSort _ =>
              forall x S,
                typing Σ Γ
                  (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
                     (subst0 s D@[u]) (subst s 1 C@[u]) a x) (tSort S) ->
                Chain Σ Γ
                  (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
                     (subst0 s D@[u]) (subst s 1 C@[u]) a x)
                  (tApp na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
                     (subst0 s' D@[u']) (subst s' 1 C@[u']) a' x)
          | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
          end
      | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
      end
  | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
  end.
```

`args_chain` and `ind_args_chain` keep their texts, over the new
`entry_chain`.

### 158.5 TO JUDGE: two open assumptions keep their text but unfold differently

This was announced in notes 152.2 and 155.2 and happens with this commit.

- `DeepTypeCtorInjStatement`: its conclusion mentions `ind_args_chain`, hence
  `entry_chain`. Its text is unchanged; what it unfolds to is the new
  `entry_chain` of 158.4. For a sort entry and for an arity entry the new
  conclusion is WEAKER in one respect (the chain is given only for an
  argument typed at a sort, respectively for an application typed at a sort)
  and reads the entry through `up_core` instead of the annotated type.
- `DeepNormalizationIn`: the rules `dn_type_indV` and `dn_normal_indV` of the
  normalization judgment mention `el_args`, hence `el_arg`. Its text is
  unchanged; it unfolds to the new `el_arg` of 158.4.

Both changes concern only blocks with `ind_variance = Some _` that pass the
test; for every other block `ind_var` is `None` and neither definition is
reached. I did not STOP on this, because the texts are unchanged and the
point was already put to review in notes 152.2 and 155.2; it is nevertheless
a change of what two assumptions say and must be reviewed as such.

### 158.6 Statements changed in pcuic

`normal_derivation_comparison_sound` and `deep_normal_comparison_sound`
(moved from `Conversion/PCUICNormalSound.v` to the new file
`Conversion/PCUICNormalSoundVariance.v`, the split of note 151.3) gain the
two assumptions. Old:

```coq
Theorem normal_derivation_comparison_sound {Σ} (wfΣ : wf Σ) j (h : certified_derivation Σ j) :
  normal_comparison_property Σ j.
Theorem deep_normal_comparison_sound {Σ} (wfΣ : wf Σ) Γ t u A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true -> convSpec0 typing Σ Γ t u A.
```

New: the same with `(hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)`
after `wfΣ`. Reason: comparing two nodes of a cumulative block raises both
argument lists to a common instance, and typing the raised lists now goes
through the collapse of chains (`raise_args_ind_to`), which uses both
assumptions. Every caller already had both assumptions in scope; no root
gains a hypothesis (158.7). `PCUICNormalSound.v` keeps its first part, up to
`ind_typing_consistent`, free of assumptions.

Other statements:

- `indV_args_walk` (now in `Conversion/PCUICTowerNormal.v`) and its twin
  `comp_indV_args_walk` (`Conversion/PCUICComputationalNormalComparison.v`):
  the hypothesis
  `All (fun d => forall l, arity_concl (decl_type d) = Some l -> wf_sort Σ l@[uJ]) tel`
  is replaced by the two hypotheses
  `ctx_inst (typing Σ) Γ (raise_args_from u uJ sJ tel args) (subst_telescope sJ 0 (subst_instance uJ tel))`
  and the same for `u'`, `sJ'`, `args'`. Both are in sections with the two
  assumptions.
- `indV_upper_core` (`PCUICNormalSoundVariance.v`): its continuation
  hypothesis receives the two typings
  `ctx_inst (typing Σ) Γ (raise_args u uJ tel args) (List.rev (ind_telescope mdecl idecl uJ))`
  (and for `u'`, `args'`) in place of the same `All .. wf_sort ..` fact.
- `indV_args_comparison` (`Conversion/PCUICNormalComparisonSteps.v`) gains
  `(hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)` as
  first hypotheses; its caller `indV_el_comparison_step` had both.
- `movable_ctx_inst`, `raise_args_ind_to`, `raise_args_ind`,
  `conv_Ind_irr_upper` now live in `Conversion/PCUICErasedRaise.v`, in a
  section with both assumptions (statements otherwise as before).
- `ctor_align_parts` (`Conversion/PCUICErasedFieldRetyping.v`): premise
  `ind_var i mdecl idecl = Some v` replaced by `ind_movable i mdecl idecl = true`,
  and `ind_args_chain Σ Γ mdecl idecl u u' ..` written unfolded as
  `args_chain Σ Γ u u' [] [] (List.rev (ind_params ,,, ind_indices)) ..`;
  same conclusion; it takes both assumptions. Its only user `ctor_node_align`
  keeps its statement.
- Removed, false or without user after the switch: `closed_el_arg`
  (`closedn 0 ty -> (forall l, ty <> tSort l) -> el_arg u ty a = a`, false for
  a closed arity now that `el_arg` reads cores; replaced by
  `el_arg_atom : first_order 0 (ea ty) = true -> el_arg u ty a = a`), the old
  `entry_movable_inv`, `entry_chain_closed`, `app_head_chain`, the old field
  lemmas of `PCUICFieldRetyping.v` (their erased versions in
  `PCUICErasedFieldRetyping.v` take their names, the suffix `_e` is dropped
  everywhere).
- New small lemmas: `nested_map_names_erase`, `first_order_rename`
  (`PCUICInductiveRenamingFacts.v`; `entry_movable_rename` and
  `movable_tel_rename` keep their statements), `movable_tel_no_let`,
  `wf_sort_instance_transport` (`PCUICChainCollapse.v`), the plain tower
  lemmas `comp_tower_sort_normal_is_type`, `comp_tower_prod_normal` and their
  helpers (`PCUICComputationalNormalComparison.v`).

### 158.7 Roots and assumption texts

Compared by script (`/tmp/claude-1004/r77/bin/cmpst.py`) between the commit
before the switch and this one: the statement text of the 63 roots of the
Print Assumptions files (among them `isconv_template_split_total`,
`isconv_template_iff`, `check_template_kernel_environment_sound` and
`_complete`, the nested and untyped roots, the roundtrip theorems) and the
texts of `DeepTypeCtorInjStatement`, `DeclarativeNeutralInjectivity`,
`DeepNormalizationIn`, `DeclarativeComparisonInjectivity`, `ind_args_chain`,
`ind_var`: no difference. What is NOT covered by a comparison of texts is
158.5.

## 159. The checker walks entries whose declared types are towers of lifts (decided, to review, 2026-11-13)

Follows note 158. Internal to `safechecker/theories/pcuic-typechecker`; no root statement
changes (compared by text, see 159.5).

### 159.1 Why

After the switch, an entry of a movable telescope is classified on the erasure of its declared
type, so the declared type itself may be a tower of lifts `tUp .. (tUp .. X)` whose core
(`up_core`) is a sort, or a product from an earlier sort variable to a sort. The walk of
`PCUICSafeConversionNodeWalk.v` matched the literal shapes `tSort l` and
`tProd na sA sB (tRel j) (tSort l)`. It now classifies on `up_core`, exactly as `entry_chain`
of the specification side does (note 158.4).

### 159.2 Decider types, old and new

Old (`PCUICSafeConversionNodeWalk.v`):

```coq
Definition sort_decider : Type :=
  forall l U U' a a',
    entry_cover a a' (tSort (subst_instance_sort u l)) (tSort (subst_instance_sort u' l)) U U' ->
    option (conversion_result (∥ Chain Σ Γ a a' ∥)).

Definition arity_decider : Type :=
  forall na sA sB l x x' U U' a a', ∥ Chain Σ Γ x x' ∥ ->
    entry_cover a a' (arity_type u na sA sB l x) (arity_type u' na sA sB l x') U U' ->
    Sort.is_sprop U = false -> Sort.is_sprop U' = false ->
    option (conversion_result (∥ arity_chain na sA sB l x x' a a' ∥)).
```

New (`uc` is `up_core`):

```coq
Definition sort_decider : Type :=
  forall T T' l l' U U' a a', uc T = tSort l -> uc T' = tSort l' ->
    entry_cover a a' T T' U U' ->
    option (conversion_result (∥ Chain Σ Γ a a' ∥)).

Definition arity_decider : Type :=
  forall T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a',
    uc T = tProd na sA sB D C -> uc C = tSort l ->
    uc T' = tProd na' sA' sB' D' C' -> uc C' = tSort l' ->
    ∥ Chain Σ Γ D D' ∥ -> entry_cover a a' T T' U U' ->
    Sort.is_sprop U = false -> Sort.is_sprop U' = false ->
    option (conversion_result
      (∥ arity_body (Σ := Σ) Γ na sA sB D C na' sA' sB' D' C' a a' ∥)).
```

`other_decider` keeps its text. `arity_body` (`PCUICSafeConversionElChains.v`) is now stated
for arbitrary annotations, domains and codomains on the two sides:

```coq
Definition arity_body Γ na sA sB D C na' sA' sB' D' C' a a' : Type :=
  Chain Σ (Γ ,, vass na sA D)
    (tApp na sA sB (lift0 1 D) (lift 1 1 C) (lift0 1 a) (tRel 0))
    (tApp na' sA' sB' (lift0 1 D') (lift 1 1 C') (lift0 1 a') (tRel 0)).
```

(old text: the same chain with domain `nth j s (tRel 0)` and codomain `tSort l@[u]`, one
name and one pair of annotations for both sides). `arity_chain`, `arity_type` and their
lemmas are removed. `entry_kind` returns one of: `up_core ty = tSort l`; `up_core ty =
tProd na sA sB D C` with `up_core D = tRel j` and `up_core C = tSort l`; or the new
proposition `entry_other ty` (the negation of the two, by computation on `up_core`). The
test `entry_sort_ok` being gone (note 150), the non proof facts the arity decider needs come
from `PCUICTowerNormal.tower_arity_not_sprop`. The section variables `norm`, `inj` of the
walk are now squashed, since the walk is called from a section holding squashed assumptions.

### 159.3 The sort decider

The comparison state is at the core sorts `l`, `l'`. The term is typed there by
`tower_lower`. Its certificate at the tower type is turned into one at `tSort l`, of size
not larger, by the new `retained_tower_sort_residual` (`PCUICSafeConversionView.v`), which
iterates the existing `retained_type_residual` (the type steps) and
`retained_lift_peel_residual` (the lift is stuck).

### 159.4 The arity decider

Certificates speak of exact terms, and the body compared under the binder must carry the
annotations of an actual product. So the decider first computes the weak head form of the
tower type as a type: `tower_head k Γ T U typed`, by fuel `k = S (size T)`, iterating the
guard free head stepper `guarded_head_step_using empty_guards`. A view `prod_view` reads the
result as a product `W`; the decider answers `None` otherwise. Then `vw_arity_at` runs the
former code at `W`: the function is normalized at `W`, its eta body is compared in the
extended contexts at the core sorts, and `tower_arity_bridge` (through
`app_annotations_conv`) converts between the body annotated by `W` and the body annotated by
the core product that the goal `arity_body` mentions.

Totality (`PCUICSafeConversionHeadComparison.v`): `tower_head_total` shows the result is a
product when `up_core T` is one. A tower over a product holds no guard
(`tower_prod_no_guard`), so a failure of the stepper gives a weak head normal form, which is
then the product itself (`tower_prod_whnf`); and each step of a tower either lands on a
product or lowers the size, so the fuel suffices.

Decision to judge: the fuel. The alternative was a structural function computing the head
product from the syntax of the tower; it was rejected because the head rules for lifts have
side conditions on sorts (`dn_up_refl`, `dn_up_up`, `dn_up_prod`) that such a function would
have to replicate and keep in step with the stepper.

### 159.5 Statements

Roots and open assumption texts compared by text against the tip before the switch
(`754c84ae3`) with `/tmp/claude-1004/r77/bin/cmpst.py`: no difference.

## 160. The variance mask on the Template side: data in the universe comparison (decided, to review, 2026-11-13)

This note implements route B of notes 149 and 150 and corrects one claim made
there.

**160.1 What the Template checker reads.** The record
`template_universe_comparison` (TemplateConversion.v) has the field

```
template_instance_mask : inductive -> option (list Variance.t)
```

and the test used at an inductive head, a constructor head and an iota redex is

```
Definition template_masked_compare universes ind u u' :=
  match universes.(template_instance_mask) ind with
  | Some v => universes.(template_instance_compare) u (template_blend_instance v u u')
  | None => universes.(template_instance_compare) u u'
  end.
```

`template_blend_instance v u u'` is `u'` with the positions `v` declares
`Irrelevant` replaced by those of `u`; the lengths are still compared. A body
with no mask is tested exactly as before, so a block with `ind_variance = None`
behaves as before. Constants, the instance pair of two `tCase` predicates and
array universes stay unmasked: the PCUIC normal form of a case keeps
`normal_instance p.(puinst)`.

**160.2 How the mask is carried.** As the quotient names were. The carrier of
the quotient names (`list kername`) becomes a record

```
Record template_env_summary := {
  summary_quots : list kername;
  summary_masks : PCUICToTemplateMovable.mask_entries }.   (* list (inductive * list Variance.t) *)
```

`template_prepared_universes prepared retro summary` and
`template_environment_universes constraints retro summary` take it where they
took the quotient names, and set `template_instance_mask := mask_lookup
summary.(summary_masks)`. The mask is a LIST, so two summaries are compared by
plain equality and no function extensionality is needed. Renamed, shape kept:

| old | new |
|---|---|
| `template_quot_names_of ds` | `template_summary_of ds` (fields `template_quots_of ds`, `template_masks_of ds`) |
| `pcuic_quot_names_of ds` | `pcuic_summary_of ds` (fields `pcuic_quots_of ds`, `pcuic_masks_of ds`) |
| `staged_quot_names_of ds` | `staged_summary_of ds` (fields `staged_quots_of ds`, `staged_masks_of ds`) |
| `template_quot_names_translated : trans_global_decls ds = Some raw -> template_quot_names_of raw = pcuic_quot_names_of ds` | `template_summary_translated : trans_global_decls ds = Some raw -> template_summary_of raw = pcuic_summary_of ds` |
| `staged_quot_names_translated : staged_declarations_translation ds raw -> staged_quot_names_of raw = pcuic_quot_names_of ds` | `staged_summary_translated : staged_declarations_translation ds raw -> staged_summary_of raw = pcuic_summary_of ds` |

Both translation lemmas stay free of well formedness, as before. A pending
block of the staged checker (a signature without variance, against the PCUIC
`arities_decl`, whose `ind_variance` is `None`) contributes no entry on either
side. `template_constraint_universes` and `template_exact_universes` carry the
empty mask.

The mask is never a trusted input: every caller computes it from declarations
it holds (`template_summary_of decls` in the environment checker, on the
Template blocks it has checked or is checking).

**160.3 The Template test.** `template_block_masks kn md` (new file
template/translation/PCUICToTemplateMovable.v) gives, for a Template block
with `ind_variance = Some v`, one entry `(mkInd kn i, v)` per body `i` that
passes `template_movable_parts`; a block without variance gives no entry. The
test mirrors `ind_movable` of note 158 clause by clause, including
`first_order`, `own_params`, `own_occurrence`, `arity_field_ok`, the eta record
and coinductive exclusions and the absence of projections. It is written once,
on "shapes" (`mv_shape`: sort, variable, arity over a variable, inductive node
with its arguments, constructor node, variable applied to one argument, other),
as `sh_ind_movable`; `p_ind_movable` proves `ind_movable i mdecl idecl` EQUAL
to `sh_ind_movable` on the shapes of the erased PCUIC types, and the Template
test is `sh_ind_movable` on the shapes read off the Template parts, where the
reading undoes the abstraction of the block (`abstract_inductive_block` turns
the own block at its own instance into a variable; the reading turns that
variable back).

**160.4 Correction of notes 149 and 150.** Those notes say that option E makes
`template_movableb (trans ..) = ind_movable ..` a syntactic equality. It is
not: `erase_annotations` keeps `tApp` binary and keeps the argument list of
`tInd`, while `trans` flattens both, so `tInd i u [x]` and
`tApp (tInd i u []) x` have different erasures and the same translation. The
tests differ on exactly one shape: an application chain standing on a node of
the OWN block with exactly `#|ind_params|` arguments in total (`own_bad`), which
the erased test reads as "other" and the Template test reads as an own
occurrence. What is proved:

```
Theorem template_movable_parts_trans mdecl i idecl :
  (own_params mdecl idecl = true -> forall cd, In cd idecl.(ind_ctors) ->
     forall d, In d cd.(cstr_args) ->
     own_bad (mkInd kn i) #|mdecl.(ind_params)| (decl_type d) = false) ->
  template_movable_parts kn ninds (p_u0 mdecl) mdecl.(ind_finite)
    (trans_local mdecl.(ind_params)) i (trans_local idecl.(ind_indices))
    (map (trans_constructor_body kn ninds #|mdecl.(ind_params)| (p_u0 mdecl)) idecl.(ind_ctors))
    #|idecl.(ind_projs)| = ind_movable (mkInd kn i) mdecl idecl.
```

and the hypothesis is discharged for every declared block of a well formed
environment, WITHOUT any injectivity or normalization assumption
(TemplateInstanceMasks.v, `declared_fields_not_own_bad`): a typed `tInd` node
is fully applied, so a typed chain standing on a node of the own block has
strictly more arguments than the block has parameters when `own_params` holds
(no let among the parameters, no index).

**160.5 The PCUIC side list and the bridge.** `pcuic_masks_of ds` is DEFINED as
the Template test run on the translated parts of each PCUIC block
(`pcuic_block_masks`), so that
`template_block_masks_trans : trans_minductive_body kn md = Some md' ->
template_block_masks kn md' = pcuic_block_masks kn md` needs no typing, and
`template_universes Σ` uses `pcuic_summary_of Σ.1.declarations`. The one
semantic lemma is

```
Theorem pcuic_masks_lookup Σ (wfΣ : wf Σ) ind mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  mask_lookup (pcuic_masks_of Σ.1.(declarations)) ind = ind_var ind mdecl idecl.

Lemma template_universes_masked_eqb (wfΣ : wf Σ) ind md id inst inst' :
  declared_inductive Σ ind md id ->
  template_masked_compare (template_universes Σ) ind inst inst' =
  Some (PCUICDeepNormal.iota_instance_eqb Σ ind md id inst inst').
```

**160.6 Restated lemma.** `template_iota_instance_agreement`
(TemplateConversionFoundations.v), same hypotheses, conclusion

old:
```
(template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true
```
new:
```
template_masked_compare (template_universes Σ) ci.(ci_ind) inst p.(puinst) = Some true
```

The old text is false on a movable block (note 159: `T@{u} (A : Type@{u}) :
Type@{max(u,5)} := c`, variance `[Irrelevant]`, a match on `c@{0} A` with the
predicate at instance `[1]`). The new proof is `certified_constructor_instance`
(note 159) through the bridge.

**160.7 Checker tests changed** (old text has
`universes.(template_instance_compare) inst inst'` where the new one has
`template_masked_compare universes ind inst inst'`):
TemplateConversionPartial.v, the iota step of `reduce` at a relevant case
(`template_masked_compare universes ind inst p.(T.puinst)`);
TemplateConversionTwoContexts.v, `neutral_step` at `tInd`/`tInd` and
`tConstruct`/`tConstruct`; UntypedConversion.v, `global_heads` and
`neutral_step` at the same two head pairs.

**160.8 The environment checker.** It already passed
`template_quot_names_of decls` for the declarations it holds; it now passes
`template_summary_of decls`, which computes the masks from those same Template
blocks. Nothing is trusted and no root statement mentions the summary.

To judge: (a) the carrier record instead of a second argument; (b) the PCUIC
side list defined through the translation rather than by `ind_var`; (c) the
correction 160.4.

### 160.9 Further statements changed while porting (2026-11-13)

Removed, `TemplateConversionSimulations.v`: the theorem
`template_case_heterogeneous_conversion`. Old text:

```coq
Theorem template_case_heterogeneous_conversion {Γ ci p p' c c' brs brs'}
  (scrutinees : template_heterogeneous_conversion Σ Γ c c')
  (returns : forall Δ, template_heterogeneous_conversion Σ Δ p.(preturn) p'.(preturn))
  (branches : All2 (fun br br' => forall Δ,
    template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) brs brs') :
  template_heterogeneous_conversion Σ Γ (tCase ci p c brs) (tCase ci p' c' brs').
```

It derived the equality of the two predicate instances from the conversion
of the scrutinees. On a movable block two scrutinee types may differ at an
irrelevant level, the case normal form keeps the whole predicate instance
(`nfCase` with `normal_instance p.(puinst)`), and no rule relates the two
case nodes, so the statement is false there. It had no user in any package
(checked by grep over all `.v` files). Its two helper lemmas
`template_case_branch_heterogeneous` and
`template_case_branches_heterogeneous` take the instances as a hypothesis
and are kept unchanged. To judge: delete the two helpers as well, or keep a
version of the theorem with the instance hypothesis.

Restated, same change in four places (`template_partial_iota` and
`template_partial_typed_iota` in `TemplateConversionPartialProofs.v`, and
their two twins in `TemplateStaged.v`): the hypothesis

```coq
(instances : universes.(template_instance_compare) inst p.(puinst) = Some true)
```

is now

```coq
(instances : template_masked_compare universes ci.(ci_ind) inst p.(puinst) = Some true)
```

which is the test the evaluator runs at iota (160.7). These lemmas are
generic in `universes`; their callers discharge the hypothesis by
`template_iota_instance_agreement` (160.6).

`positivity_step_computational` (`PCUICNestedPositivitySpec.v`) keeps its
statement; its iota case now reads the masked test through
`template_universes_masked_eqb`.

Proof only changes: `template_projection_retyping` now is the first
component of `PCUICProjectionRetyping.projection_retyping_full`; the
lemmas of `TemplateConversionSimulations.v` and
`TemplateConversionPrincipalReaders.v` that split a `lagree` discharge its
third case (`lagree_var`) by computation, since a sort or a product is not
an inductive node.

### 160.10 Open: the argument walk of the Template checker on a movable block (not implemented)

State at the handoff commit: the safechecker compiles up to
`TemplateConversionPrincipalReaders.v` and stops in
`TemplateConversionSplitNeutrals.v` at `template_split_global_head_agreement`
(line 735). Nothing below is implemented; no root statement was touched.

The lemma relates the head test of the checker to

```coq
Definition template_global_head_agree (Σ : global_env_ext) h g : Prop :=
 match h,g with
 | Ast.tInd i u, Ast.tInd j v => i = j /\ cmp_universe_instance (compare_universe Σ Conv) u v
 | Ast.tConstruct i k u, Ast.tConstruct j l v =>
     i = j /\ k = l /\ cmp_universe_instance (compare_universe Σ Conv) u v
 | _,_ => False
 end.
```

which is the whole instance relation, while the test is now masked (160.7).
Changing the definition to the masked relation is easy, but it is not the
whole work. Its users, `template_split_inductive_node_agreement`,
`template_split_constructor_node_agreement`,
`template_split_inductive_conversion_iff` and
`template_split_type_inductives_agreement` (`TemplateConversionSplitTypes.v`),
all pair the head relation with

```coq
∥ conv_ctx_inst conversion Γ args args' (List.rev (ind_telescope md id inst)) ∥
```

and obtain it from `template_split_declared_arguments_from_shared_order`
(`TemplateConversionSplitNeutrals.v`), whose hypothesis
`common : ctx_inst (typing Σ) Γ args' tel` says that the right arguments are
typed in the LEFT telescope. On a movable block with instances that differ
at an irrelevant level this hypothesis is false (a sort argument of the
right node lives at another level), and the specification side relates the
arguments by `ind_args_chain` (`entry_chain` per entry: a chain of types at
a sort entry, a chain of the applied bodies at an arity entry, a conversion
elsewhere), not by `conv_ctx_inst`.

So the Template checker needs what note 159 gave the PCUIC checker: a
second argument walk agreement, stated against `args_chain`, with

1. a prefix invariant relating the two substitutions by entry chains instead
   of `conv_subslet2 Γ values values' Ξ Ξ`;
2. per entry, an agreement of `split_compare` at two DIFFERENT types: at a
   sort entry the answer must be equivalent to `∥ Chain Σ Γ a a' ∥` (the
   present induction hypothesis `earlier` only covers `CompareValue`
   children and concludes a conversion at the left type), at an arity entry
   to the chain of the eta bodies;
3. the node lemmas restated with the masked head relation and, in the
   variance case, `ind_args_chain` (inductive nodes) or the premises of
   `conv_Construct_irr` (constructor nodes: parameters are not compared by
   the normal form, see `dn_normal_constructV`, while the Template checker
   walks every argument of the erased node, so its acceptance of the
   parameters has to be derived from the agreement of the two node types);
4. the same for the heads of the almost untyped checker
   (`UntypedGlobalCompleteness.v`, `UntypedNeutralSoundness.v`,
   `UntypedNeutralCompleteness.v`).

Blocks with `ind_variance = None`, and blocks that are not movable, have
mask `None`; for them `template_masked_compare` is the old test by
computation and the existing lemmas apply unchanged. The proposed shape is
therefore a case split on `template_instance_mask universes ind` at each
node lemma, the `None` branch being the present proof.

Risk to judge before the work: whether the roots stay provable as stated.
The checker compares erased terms; a sort argument compared "as a value at
a sort" must be accepted exactly when the two types are related by a chain.
If the evaluator of `split_compare` at a sort type is not already the type
comparison, the checker itself (not only its proof) needs a typed walk of
the arguments of a masked node, as the PCUIC checker got in note 159.

### 160.11 The nested positivity certificate of `typing`

`PCUICNativeTypingPositivityTests.v`: the quoted conversion declaration has
one more constructor (`conv_Construct_irr`, number 44). Added
`native_conv_Construct_irr_constructor_positive` and the entry in the list
of `native_conversion_all_constructors_positive`. Compiled.

## 161. Cumulative blocks that are not movable, shape by shape (decided, to review, 2026-11-13)

Task 3 of the handoff. Every line below is read off the text of
`ind_movable` (note 158.3). None of them has been run through the checker
yet: the rejection tests of task 4 are not written. A block that is not
movable keeps its variance field in the declaration, but `ind_var` is
`None` on it, so no lift moves through it and its instances are compared
whole, as before this work.

All examples are universe polymorphic with one level `u` and a declared
variance; `T` is the block.

Whole block:

1. Coinductive. `CoInductive stream@{u} (A : Type@{u}) := scons : A -> stream A -> stream A.`
2. Primitive record (projections declared). `Record box@{u} (A : Type@{u}) := mk { unbox : A }.` with primitive projections.
3. Eta record: one constructor, no index, as many projections as fields. By the text of `eta_record` this includes EVERY body with one constructor, no index and no field (zero projections, zero fields), for instance `Inductive T@{u} (A : Type@{u}) := c.` Hence in the examples below that end in `:= c.`, read a second constructor `| c'` so that the named shape is the only obstacle. To judge: whether a fieldless single constructor block should be movable (it is eta for unit, note on record eta).
4. Mutual bodies that mention each other. `Inductive tree@{u} (A : Type@{u}) := node : A -> forest A -> tree A with forest@{u} (A : Type@{u}) := fnil | fcons : tree A -> forest A -> forest A.` The occurrence of `forest` in `tree` is neither first order (its instance is not closed and it has arguments) nor the own body.

Parameters and indices (`movable_tel`):

5. A let entry. `Inductive T@{u} (A : Type@{u}) (B := A) := c : B -> T A.`
6. A parameter whose type is an applied inductive. `Inductive T@{u} (A : Type@{u}) (l : list nat) := c.`
7. A parameter whose type is a constant, even one that unfolds to a closed inductive. `Definition N' := nat. Inductive T@{u} (A : Type@{u}) (n : N') := c.` (No unfolding is done by the test.)
8. A parameter whose type is a polymorphic inductive at a non closed instance. `Inductive T@{u} (A : Type@{u}) (x : punit@{u}) := c.`
9. A function parameter that is not an arity over a parameter variable. `Inductive T@{u} (A : Type@{u}) (f : nat -> nat) := c.` and `Inductive T@{u} (P : nat -> Type@{u}) := c.` (the domain must be a variable).
10. A parameter of a type given by an applied parameter. `Inductive T@{u} (A : Type@{u}) (P : A -> Type@{u}) (a : A) (p : P a) := c.` (the type `P a` of a telescope entry is an application; applications are accepted in fields only).
11. An index that is a sort or an arity. `Inductive T@{u} : Type@{u} -> Type@{u+1} := c : forall A, T A.` (indices must be `other_entry`).

Fields (`fields_ok`):

12. A let among the fields. `c : forall (a : A), let b := a in T A`.
13. A function field. `Inductive T@{u} (A : Type@{u}) := c : (nat -> A) -> T A.` This excludes `Acc`, W types and every infinitely branching type.
14. A sort field. `Inductive T@{u} := c : Type@{u} -> T.`
15. A nested occurrence, of the block or of anything else. `Inductive rose@{u} (A : Type@{u}) := node : A -> list (rose A) -> rose A.` and `c : list A -> T A`, `c : A * A -> T A`.
16. A field whose type is a parameter variable that is not a type, or an application `P x` where `P` is not an arity parameter over a parameter variable or `x` is not first order. `Inductive T@{u} (A : Type@{u}) (P : nat -> Type@{u}) := c : P 0 -> T A P | c'.` (the domain of `P` is not a variable, and this block already fails at item 9).
17. The own occurrence under indices. `Inductive vec@{u} (A : Type@{u}) : nat -> Type@{u} := vnil : vec A 0 | vcons : A -> forall n, vec A n -> vec A (S n).` (`own_params` requires no index.)
18. The own occurrence under parameters that are not plain (a sort, or a closed inductive without arguments). `Inductive dlist@{u} (A : Type@{u}) (P : A -> Type@{u}) := dnil | dcons : forall a, P a -> dlist A P -> dlist A P.` and `Inductive t@{u} (A : Type@{u}) (a : A) := c : t A a -> t A a.` (note 157).
19. The own occurrence at other arguments than the parameters in order (non uniform recursion). `Inductive nest@{u} (A : Type@{u}) := nnil | ncons : A -> nest (A * A) -> nest A.` (already nested, and the argument list is not the parameter variables).
20. The own occurrence at another instance than the abstract one.

Constructor indices (`index_ok`):

21. An index of the conclusion that is neither first order (a field variable, a closed inductive or constructor without arguments) nor a parameter variable of a non sort, non arity type. `Inductive T@{u} (A : Type@{u}) : option nat -> Type@{u} := c : T A (Some 0).` (an applied constructor) and `Inductive T@{u} (A : Type@{u}) : nat -> Type@{u} := c : T A (S O)`.

Accepted, for contrast: `list`, `option`, `prod`, `sum`, `sigT`, `ex`,
`eq` (the index is the parameter variable `x`, whose type `A` is a
variable), a block with parameters `(A : Type) (n : nat) (b : bool)` and
first order fields.

To judge: items 7 (no unfolding of aliases), 13 (function fields), 17
(indexed families such as `vec`) are the ones most likely to be wanted
later; each needs a rule for moving a lift through the corresponding
field shape and is phase 2 material.

### 162. The Template mirror of the walk of a movable block (decided, to review, 2026-11-13)

This note closes, in steps, the blocker recorded in 160.10. It is written with
the commits that implement it and is extended as the later steps land.

162.1 Check of the checker code. `compare_step`
(TemplateConversionTwoContexts.v) was reread against the claim of 160.10 that
the checker needs no further change. The claim is confirmed. The walk
`TemplateSplit.arguments` reads each side's own product type, so the right
argument is compared at the right entry type. At an entry whose type is a sort
the two types translate to `Ast.tSort` (the translation erases lifts), the
product and record tests fail, and the comparison is the type comparison of the
two arguments. At an arity entry both types are products with one binder
relevance, and the checker compares the eta bodies of the head normal forms of
the two arguments under the extended contexts, at the codomains, which are
sorts again. At any other entry the comparison is the value comparison that was
there before. The only change of code was made in the previous session: the
masked instance test at the heads (note 160).

162.2 The head relation. Old text (TemplateConversionAgreements.v):

    Definition template_global_head_agree {cf : checker_flags} (Σ : global_env_ext) h g : Prop :=
     match h,g with
     | Ast.tInd i u, Ast.tInd j v => i = j /\ cmp_universe_instance (compare_universe Σ Conv) u v
     | Ast.tConstruct i k u, Ast.tConstruct j l v =>
       i = j /\ k = l /\ cmp_universe_instance (compare_universe Σ Conv) u v
     | _,_ => False end.

New text:

    Definition template_global_head_agree {cf : checker_flags} (Σ : global_env_ext) h g : Prop :=
     match h,g with
     | Ast.tInd i u, Ast.tInd j v =>
       i = j /\ template_masked_compare (template_universes Σ) i u v = Some true
     | Ast.tConstruct i k u, Ast.tConstruct j l v =>
       i = j /\ k = l /\ template_masked_compare (template_universes Σ) i u v = Some true
     | _,_ => False end.

The relation now states what the checker computes at a head. On a block without
a mask (`template_instance_mask` answers `None`) the masked test is the whole
instance test, so the relation is the old one there. New lemmas beside it:
`template_blend_instance_refl`, `template_masked_compare_some`,
`template_masked_compare_refl`. The statement of
`template_split_global_head_agreement` is unchanged and its proof no longer
needs a well formed environment.

162.3 The walk. New file
safechecker/theories/template-cumulativity-checker/TemplateConversionSplitMovable.v,
compiled before TemplateConversionSplitTests.v. It reuses the Prop level lemmas
of the PCUIC walk (PCUICSafeConversionNodeWalk.v, note 159) and proves, by
induction on the declared telescope,

    Theorem template_split_movable_walk tel :
     forall pre s s' args args' S Tb S' Tb',
     movable_tel pre tel = true -> NW.walk_inv (Σ := Σ) Γ pre s s' ->
     NW.args_cover (Σ := Σ) Γ Δ u u' B s s' tel args args' ->
     template_movable_relevances u tel -> template_movable_relevances u' tel ->
     exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s 0 tel@[u])) S Tb))
       (trans (it_mkProd_or_LetIn (List.rev (subst_telescope s' 0 tel@[u'])) S' Tb'))
       (map trans args) (map trans args')) (Some answer) /\
       (answer = true <-> ∥ EC.args_goal (Σ := Σ) Γ u u' s s' tel args args' ∥) /\
       (All2 (fun a b => template_partial_shortcut (trans a) (trans b) = true) args args' -> answer = true).

where `B bl br` fixes the sizes of the two argument certificates. The three
kinds of entry are three lemmas:

- `template_split_sort_entry_agreement`: an entry whose type is a tower over a
  sort. The certificate of the argument at the tower is read at the core sort
  (`retained_tower_sort_residual`) and the pair is a type child of the
  induction (`earlier_types`); the answer is true exactly when the two
  arguments are joined by a chain.
- `template_split_arity_entry_agreement`: an entry `P : A -> Type` over a
  parameter. The certificate exposes the product the tower reduces to and the
  head normal form of the argument (`template_split_normal_parts`,
  `template_split_arity_side`); the head runs come from `earlier_heads`, the
  eta bodies are a type child, and `template_split_arity_bridge` moves the
  chain between the eta bodies of the head normal forms and
  `EC.arity_body` of the arguments themselves.
- any other entry: the present value child
  (`template_split_retained_argument_agreement`), the right argument retyped at
  the left entry type by `NW.other_retype`.

So the node lemmas of a movable block need the three induction hypotheses
(`earlier_heads`, `earlier_types`, `earlier_values`) where the present ones
need only the value children.

162.4 Inductive nodes. New theorem, same file, for a block with
`ind_var ind md id = Some v`:

    Theorem template_split_movable_inductive_node_agreement ind inst args md id v n T
     (declared : declared_inductive Σ ind md id)
     (hv : ind_var ind md id = Some v)
     (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
     (typed : typing Σ Γ (tInd ind inst args) T)
     (left : C.deep_args Σ Γ args (List.rev (ind_telescope md id inst)) n)
     ind' inst' args' md' id' m U
     (declared' : declared_inductive Σ ind' md' id')
     (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
     (own : typing Σ Δ (tInd ind' inst' args') U)
     (right : C.deep_args Σ Δ args' (List.rev (ind_telescope md' id' inst')) m)
     (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
     exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
       (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer) /\
       (answer = true <->
         template_global_head_agree Σ (Ast.tInd ind inst) (Ast.tInd ind' inst') /\
         ∥ EC.args_goal (Σ := Σ) Γ inst inst' [] [] (ind_declared_telescope md id) args args' ∥).

The present theorem `template_split_inductive_node_agreement` keeps its
conclusion and is to be restricted to `ind_var ind md id = None` (its proof
assumes the right arguments typed in the left telescope, which holds there).
The steps still to land are listed in 162.5 as they are done.

162.5 Constructor nodes and the rest of TemplateConversionSplitTypes.v
(decided, to review, 2026-11-13).

(a) New theorem in TemplateConversionSplitMovable.v (section Nodes), the
constructor node of a block with `ind_var ind md id = Some v`. The rule
`conv_Construct_irr` compares the fields in the LEFT telescope, with the left
parameters on both sides, and never compares the right parameters as
arguments; the conclusion therefore names the aligned list
`firstn npars args ++ skipn npars args'`, as the PCUIC view does
(`try_compare_origin_constructor_var`):

    Theorem template_split_movable_constructor_node_agreement ind k inst args md id cd v n T
     (declared : declared_constructor Σ (ind,k) md id cd)
     (hv : ind_var ind md id = Some v)
     (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
     (typed : typing Σ Γ (tConstruct ind k inst args) T)
     (left : C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd inst)) n)
     ind' k' inst' args' md' id' cd' m U
     (declared' : declared_constructor Σ (ind',k') md' id' cd')
     (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
     (common_typed : typing Σ Γ (tConstruct ind' k' inst' args') T)
     (own : typing Σ Δ (tConstruct ind' k' inst' args') U)
     (right : C.deep_args Σ Δ args' (List.rev (cstr_telescope ind' md' cd' inst')) m)
     (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
     exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
       (trans (tConstruct ind k inst args)) (trans (tConstruct ind' k' inst' args'))) (Some answer) /\
       (answer = true <->
         template_global_head_agree Σ (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst') /\
         ∥ conv_ctx_inst (fun Ξ a b A => convSpec0 typing Σ Ξ a b A) Γ args
             (firstn md.(ind_npars) args ++ skipn md.(ind_npars) args')
             (List.rev (cstr_telescope ind md cd inst)) ∥).

Proof: the parameters are walked by the movable prefix walk (162.3) over
`rev params`; the parameter goal is read off `EC.ind_nodes_goal` on the two
principal family types of the nodes (`constructor_at_parameterized_family`,
`typing_unique`) and cut to the parameters by the new `args_goal_app_prefix`;
the fields are walked by `template_split_declared_prefix_agreement` with
`values = values' = rev (firstn npars args)`, the right fields being typed in
the left telescope through `construct_field_alignment`. New helper lemmas,
same file: `movable_tel_app_l`, `movable_tel_assumptions`,
`args_goal_app_prefix`, `template_split_telescope_relevances_subst`,
`template_split_subst_products_all`.

(b) `template_split_constructor_agreement` splits on `ind_var`. For `Some v`
it uses (a), then `construct_conversion` at the left instance on the aligned
node and `construct_alignment_forward` for soundness, and
`construct_alignment_backward` with `construct_arguments_conversion_inverse`
for completeness; the masked head comes from `constructor_instance_at_family`
on both nodes and `template_masked_some`. For `None` the old proof is kept.

(c) Changed statements in TemplateConversionSplitTypes.v (all internal, none
is a root):

- `template_split_inductive_node_agreement`,
  `template_split_constructor_node_agreement`,
  `template_split_inductive_conversion_iff`: new hypothesis
  `(hv : ind_var ind md id = None)` after `declared`; the conclusions are
  unchanged. `template_split_inductive_conversion_iff` lost its unused
  `hHeads` argument.
- `template_split_constructor_agreement`,
  `template_split_constructor_frame_agreement`,
  `template_split_type_inductives_agreement`,
  `template_split_exposed_types_agreement`: two new recursion hypotheses
  before `earlier`, both already available at every caller (they are the
  induction hypotheses the totality proof carries):

      (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
        template_partial_evidence_lt
          (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
        forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
        graph (@template_split_body declarations (template_universes Σ) backend)
          (split_local (request_whnf (trans_local Γ) (trans t)))
          (Some (trans query.(head_task_end))))
      (earlier_types : forall child residual,
        template_partial_represents (partial_comparison (simulation_types child)) residual ->
        template_partial_evidence_lt residual evidence ->
        template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)

  Reason: a sort entry of the movable walk compares two types (162.1).
- Section `Branches` gained the context variable
  `(hComparison : DeclarativeComparisonInjectivity Σ)` (already an open
  assumption of every root; text unchanged), needed by
  `branch_body_moved_raised`.
- `template_split_type_ctor_canonical_agreement`. Old:

      (agreement : deep_type_ctor_agree Σ Γ  t u) :
      template_split_canonical_type t = template_split_canonical_type u.

  New:

      (agreement : deep_type_ctor_agree Σ Γ  t u) (neutral : C.whne Σ Γ t) :
      template_split_canonical_type u = false.

  The old text is false since `dtca_Ind_irr` relates `tInd` to
  `tUp s s' (tInd ..)`; its only caller (`template_split_mixed_chain_absurd`)
  uses it with a neutral left side.
- New lemma `template_split_record_var_absurd` (a record with eta is never
  movable); the two record eta proofs refute the `var_nodes` and
  `ind_injective_irr` cases with it.

162.6 TemplateConversionSplitValues.v and TemplateConversionSplitTotality.v.
Proofs only, except one lemma statement.
(a) SplitValues: both callers of `positive_head_tags_agree` now pass the
new `distinct` premise (the left node is a constructor, so it is never a
movable pair); `template_split_eta_types_covered` gained the case
`dtca_Ind_irr`, closed because a movable block is never an eta record
(`ind_movable` is false when `eta_record` holds), so the non eta branch
applies; the call of the branch section drops `hHeads` (162.5).
(b) SplitTotality: the new normal form cases (`dn_normal_ind` for a
variance block, `dn_normal_constructV`) are dispatched like the old ones;
`deep_ind_agreement_left`, `type_ctor_inj_ind_left` and `chain_lagree`
return the extra movable case, which is refuted where the inductive is an
eta record or has projections (`ind_movable_no_projs`), and which cannot
occur at a sort.  The constructor frame and the exposed type call pass
`earlier_heads` and `earlier_types` (162.5 (c)).
(c) Changed statement. Old text:

    Lemma template_backend_reader_inductive {Γ c ind u args}
     (typed : typing Σ Γ c (tInd ind u args))
     (reader : template_backend_reader_complete Γ c (tInd ind u args)) : ...

New text:

    Lemma template_backend_reader_inductive {Γ c ind u args md id}
     (declared : declared_inductive Σ ind md id) (projections : id.(ind_projs) <> [])
     (typed : typing Σ Γ c (tInd ind u args))
     (reader : template_backend_reader_complete Γ c (tInd ind u args)) : ...

Its only caller is the projection case of
`template_backend_reader_full_total`, where the declared projection gives
both premises.  The reason: the computed head may be another node of a
movable block under a lift, at which the scrutinee is not typed; a block
with projections is never movable, so the case does not arise.

### 162.7 STOP: the almost untyped checker at a movable node (decided, to review, 2026-11-13) (RULED 2026-11-13: option 4)

Ruling (user, 2026-11-13): "go with option 4"

Work on the almost untyped checker stopped here; nothing below is
implemented. Status: `UntypedRecordSoundness.v` is repaired (commit
`5020a37a1`); `UntypedNeutralSoundness.v` is repaired up to `up_not_ind`
(uncommitted, the file does not compile) and fails at
`global_application_sound` (line 456), the inductive head case.

The handoff commit `d82ad43aa` made the head test of this checker masked
(`global_heads` and `neutral_step` in `UntypedConversion.v` call
`template_masked_compare`), as in the split checker. Its soundness roots
(`untyped_reference_checker_sound`, `untyped_checker_sound`, and through
the obligations `untyped_sound`) conclude `untyped_convertible Γ t u`: for
ANY two typings `t : A`, `u : B` with `A`, `B` both sorts or chained, an
erased join `t =s t' : A`, `u =s u' : B`, `ea t' = ea u'`. Two nodes of a
movable block at instances that differ at an irrelevant level have types
`tSort ind_sort@[u]` and `tSort ind_sort@[u']`. A join can only be built
through a common LOWER node `tInd i w a` (`conv_up_Ind` lowers, a conversion
at a fixed type cannot raise, and `ea` keeps instances): `w` must satisfy
`ind_sort@[w] <= ind_sort@[u]`, `ind_sort@[w] <= ind_sort@[u']`, and the
stripped arguments must be typed at `w`. The PCUIC side never needed this:
its soundness goes UP to `join_instance u u'` (`conv_Ind_irr_upper`,
`PCUICErasedRaise.v`), and the split checker compares at one type.

Reasoned counterexample to the soundness root with the masked test (not
checked by Rocq): block `T@{i} (X : Type@{i}) : Type@{i}` with variance
`[Irrelevant]`, no constraints, movable; levels `a < c`, `a < d`, `c` and `d`
unrelated. `T@{c} (tUp (a+1) c (tSort a))` and `T@{d} (tUp (a+1) d (tSort a))`
erase to the same Template term up to the instance, the masked test accepts
them, and a join needs a level expression `w` with `a+1 <= w <= c` and
`w <= d`, which the constraints do not give. With the old, unmasked test the
completeness root `untyped_reference_complete` fails instead: for `eq`
(`Prop` sorted, irrelevant level), `eq@{0} nat 0 0` and
`eq@{1} (tUp 0 1 nat) 0 0` are convertible at `Prop` by `conv_up_refl` and
`conv_up_Ind`, and the unmasked test rejects them.

So no change of the head test alone keeps both roots: soundness at two types
needs a common lower instance read off the stripped arguments (the lemma
planned as item (a) of the S2 analysis, never written, and doubted in
general for constrained or phantom levels, NOTES 1222), plus a lowering of
the arguments the checker accepted only up to joins; for constructor nodes
at two types also a term lift (`tUpA`) of a constructor node. Options, for
your decision:

1. restrict the soundness root of this checker to a type relation that
   excludes two different sorts (for example `Chain` only, dropping the
   "both sorts" disjunct of `comparable_types`): a change of a root
   statement, so not done;
2. a typed step in this checker at a masked node (infer the two node sorts,
   accept masked instances only when the sorts are equal and one instance is
   below the other at every irrelevant position): sound with the lower node
   as the join, but incomplete for incomparable instances at one sort
   (`T@{c}` and `T@{d}` over a stripped argument at `a`, at `Prop`);
3. prove the common lower instance lemma in general (large, truth open).

Consequence: the rest of the safechecker cannot be made green past this
point. The lazy delta checkers of the Template side
(`TemplateConversionLazyDeltaSoundness.v`, `...LazyDeltaCompleteness.v`,
`...LazyDeltaInferred.v`, `...DeltaHeightCorrectness.v`) import
`UntypedNeutralSoundness`, and the template typechecker, environment and
nested checkers sit above them (a build of `TemplateDirectCheck.vo` stops on
`UntypedNeutralSoundness.v:456`). Option 2 keeps the soundness root but
breaks `untyped_reference_complete` (at `Prop`, `T@{c} (tUp a c A)` and
`T@{d} (tUp a d A)` are convertible through the node at `a`, with `c`, `d`
unrelated); option 1 changes a root; so the work stops for your decision.

## 163. The join of the almost untyped checker goes up at two sorts (decided, to review, 2026-11-13)

Implements the ruling on 162.7 (option 4, proposed by the coordinator: restate
the join so it goes UP instead of down when the two types are sorts, as the
PCUIC side does with `conv_Ind_irr_upper` and `join_instance` in
`PCUICErasedRaise.v`).

163.1 Definitions changed (`UntypedConversionSoundness.v`). Old text:

```
Definition untyped_convertible Γ t u : Prop :=
 forall A B, typing Σ Γ t A -> typing Σ Γ u B -> comparable_types Γ A B ->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
```

New text:

```
Definition upper_join Γ t u s s' : Prop :=
 forall U, wf_sort Σ U ->
 leq_sort (global_ext_constraints Σ) s U -> leq_sort (global_ext_constraints Σ) s' U ->
 ∥ ∑ t' u', convSpec0 typing Σ Γ (tUp s U t) t' (tSort U) ×
   convSpec0 typing Σ Γ (tUp s' U u) u' (tSort U) × (ea t' = ea u') ∥.

Definition comparable_join Γ t u A B (c : comparable_types Γ A B) : Prop :=
 match c with
 | inl _ => TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u
 | inr (s; s'; _) => upper_join Γ t u s s'
 end.

Definition untyped_convertible Γ t u : Prop :=
 forall A B (left : typing Σ Γ t A) (right : typing Σ Γ u B) (c : comparable_types Γ A B),
 comparable_join Γ t u A B c.
```

`comparable_types` itself is unchanged (`Chain Σ Γ A B + ∑ s s', A = tSort s × B = tSort s'`).
In the `Chain` case the conclusion is word for word the old one. In the
"both sorts" case the old conclusion implies the new one (wrap both sides of
the old join in `tUp s U` and `tUp s' U` by `conv_Up`; `ea` erases `tUp`), so
the new definition is weaker, and only there. The upper join is asked at EVERY
sort `U` above both (not at one chosen sort): this is what `conv_Ind_irr_upper`
gives, and at `U = s` with `s` and `s'` equal it gives back the downward join
(`conv_up_refl`), which the product case needs when two products sit at one
sort over domains at two sorts (for example `Π (x : T@{c} X), P` and
`Π (x : T@{d} Y), P` at `Prop`).

The property of the neutral requests changes for inductive nodes only. Old text:

```
Definition neutral_sound Γ' t' u' (r : option bool) : Prop :=
 r = Some true -> forall Γ t u, Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
 spine_plain t -> spine_plain u ->
 template_heterogeneous_conversion Σ Γ (strip_up t) (strip_up u).
```

New text: the last line becomes `neutral_convertible Γ (strip_up t) (strip_up u)` with

```
Definition neutral_convertible Γ t u : Prop :=
 match t with
 | tInd _ _ _ => untyped_convertible Γ t u
 | _ => template_heterogeneous_conversion Σ Γ t u
 end.
```

Reason: `template_heterogeneous_conversion` (a conversion at the left type for
ANY two typings) is false for two inductive nodes at instances differing at an
irrelevant level, whose types `tSort ind_sort@[u]` and `tSort ind_sort@[u']`
need not be chain related (the counterexample of 162.7); a rigid head that
is not an inductive node still fixes the type, so nothing changes there.
Constructor nodes keep the heterogeneous conversion: their parameters are
compared, so their two types are chain related, and the movable constructor
rule concludes at the higher type, which retypes along the chain.

The intermediate `value_progress` of the completeness proof (`UntypedCompleteness.v`)
changes its soundness half from `answer = true -> template_erased_join Σ Γ Γ t u`
to `answer = true -> untyped_convertible Γ t u`, so that a task at two sorts
carries the upper join; the `Chain` tasks read the old join back through the `inl` case.

163.2 Roots. No root statement TEXT changes: `untyped_reference_checker_sound`,
`untyped_checker_sound` (and the non root `untyped_argument_checker_sound`,
`untyped_height_checker_sound`) still conclude `untyped_convertible (Σ := Σ) Γ t u`,
and `untyped_sound` still concludes it from `untyped_soundness_obligations`;
their MEANING changes through 163.1, in the "both sorts" case only. The
completeness roots (`untyped_reference_complete` in `UntypedCompleteness.v`
and `UntypedGlobalCompleteness.v`, `untyped_complete`) keep text and meaning.

163.3 Callers. Every use of these roots and definitions outside the
untyped checker's own proofs reads the `Chain` case only:
- `untyped_convertible_conversion` (same file) applies the join at `inl ch`
  and turns it into a conversion at the left type; unchanged.
- The lazy delta layer of this checker (`UntypedLazyDeltaSoundness.v`) passes
  joins along (`delta_height_sound` of `TemplateConversionDeltaHeightCorrectness.v`
  is generic in `untyped_convertible`) and turns them into
  `lazy_delta_comparison_sound` through `untyped_convertible_conversion`, whose
  property `lazy_delta_convertible` is a conversion at `Chain` related types.
- The Template side's lazy delta files (`TemplateConversionLazyDeltaSoundness.v`,
  `...LazyDeltaCompleteness.v`, `...LazyDeltaInferred.v`) import
  `UntypedNeutralSoundness` for `neutral_sound` and `neutral_join`; they produce
  `neutral_sound` only for constant heads (`lazy_delta_constant_heads`,
  `lazy_delta_application_congruence`), where `neutral_convertible` is the old
  heterogeneous conversion (a constant application is not an inductive node),
  and they consume `neutral_join` / `lazy_delta_convertible` at `Chain` types.
- `TemplateDirectCheck`, the environment and nested checkers, the pipeline and
  the roundtrip and kernel roots (`check_template_kernel_environment_sound`,
  `check_template_kernel_environment_complete`, `isconv_template_iff`) reach
  the untyped checker only through the lazy delta conversion properties above
  (a conversion at the left type of `Chain` related types); none mentions
  `untyped_convertible`, `comparable_types` or `neutral_sound` (checked by
  grep: the only files outside `almost-untyped-template-checker/` naming
  `untyped_convertible` are `TemplateConversionDeltaHeightCorrectness.v`,
  generic, and the three Template lazy delta files, `neutral_sound`/`neutral_join` only).
- Inside the checker the "both sorts" case is consumed at four places, all
  comparing TYPES: the domain and the codomain of two products
  (`product_head_sound`, `UntypedConversionStepSoundness.v`), the return types
  of two matches (`UntypedCaseAssembly.v`), the types of two fixpoints
  (`UntypedFixSoundness.v`). Each needs a `Chain` between the two types, which
  the upper join gives (`chain_of_upper`, after
  `template_erased_join_conversion` at the common upper sort), and the product
  case rebuilds its own upper join with `conv_up_Prod` and `prod_domain_swap`
  as `deep_type_el_prod_upper` does on the PCUIC side. No caller needs the
  downward join at two different sorts.

163.4 The counterexample of 162.7 under the new form (reasoned, not checked by
Rocq). `T@{c} (tUp (a+1) c (tSort a))` and `T@{d} (tUp (a+1) d (tSort a))`,
at `tSort c` and `tSort d`: the two types are not chain related (`c`, `d`
unrelated), so only the "both sorts" case applies, and it asks for every `U`
with `c <= U`, `d <= U` an erased join of the two lifted nodes at `tSort U`.
`conv_Ind_irr_upper` gives it with the common node at `join_instance c d = c ⊔ d`:
the raised arguments are `tUp (a+1) (c ⊔ d) (tSort a)` on both sides, up to
`conv_up_up`, so they are convertible at the telescope at `c ⊔ d`, and both
lifted nodes convert to the same term. The old form asked for a node below
both, at some `w` with `a+1 <= w <= c` and `w <= d`, which does not exist.

163.5 Amendments found while implementing (decided, to review, 2026-11-13).
These replace the "both sorts" join of 163.1 and add one case to
`comparable_types`; the roots of 163.2 still keep their TEXT, and their
meaning changes only in the cases named here.

(a) The "both sorts" join is a chain between the two terms, not an upper join
asked at every common upper sort. New text of the two definitions (replacing
the `upper_join` and `comparable_join` of 163.1):

```
Definition comparable_join Γ t u A B (c : comparable_types Γ A B) : Prop :=
 match c with
 | inl (inl _) => TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u
 | inl (inr _) => ∥ Chain Σ Γ t u ∥
 | inr (na; sA; sB; D; C; na'; sA'; sB'; D'; C'; _) =>
     ∥ arity_body Γ na sA sB D C na' sA' sB' D' C' t u ∥
 end.
```

Reason: the upper join "for every `U` above `s` and `s'`" is vacuous when no
sort lies above both (an `SProp` type against a `Type` one), while the four
consumers of 163.3 need a `Chain` between the two types in every case. Where a
common upper sort exists the two forms are equivalent: a chain gives the upper
join at each such `U` (`chain_raise`/`chain_lower` to a chain at `tSort U`, then
`chain_conversion_at_sort`), and the upper join gives a chain (`chain_of_upper`).
At equal sorts a chain is the old downward join (`chain_conversion_at_sort`
one way, `erased_type_chain` the other), so the statement says the same as
today there. The counterexample of 162.7 is covered: the two nodes are chain
related through `T@{c ⊔ d}` (`chain_raise`, the step of `conv_Ind_irr_upper`,
`chain_lower`), as `ind_nodes_goal_chain` (`PCUICSafeConversionElChains.v`) states.

(b) A third comparable case: two arities. Old text:

```
Definition comparable_types Γ A B : Type :=
 PCUICConversionChain.Chain Σ Γ A B
 + (∑ s s', (A = tSort s) * (B = tSort s')).
```

New text:

```
Definition comparable_types Γ A B : Type :=
 (PCUICConversionChain.Chain Σ Γ A B
  + (∑ s s', (A = tSort s) * (B = tSort s')))
 + (∑ na sA sB D C na' sA' sB' D' C' l l',
    (up_core A = tProd na sA sB D C) * (up_core C = tSort l) *
    (up_core B = tProd na' sA' sB' D' C') * (up_core C' = tSort l') *
    PCUICConversionChain.Chain Σ Γ D D').
```

with `arity_body` the definition of `PCUICSafeConversionElChains.v` (a chain of
the two terms applied to the bound variable, under the left binder). Reason:
the masked head test lets two nodes of a movable block differ at an irrelevant
level that occurs in the codomain sort of an ARITY entry of the telescope
(`T@{i} (A : Type@{i}) (P : A -> Type@{i})`): the two arguments `P` and `P'` then
have the types `A -> Type@{c}` and `A' -> Type@{d}`, which are neither chain
related nor sorts, and the old statement says nothing about them, so the node
case of soundness cannot be proved from it. The new case is exactly the arity
entry fact `entry_goal_arity` of the PCUIC walk asks. It is a new case, so the
roots' conclusions get stronger (more pairs of typings are covered), never weaker;
every producer of `untyped_convertible` must now also cover it (abstractions:
the bodies are compared under the left binder at two sorts; every other step
through its conversion at the left type, applied to the variable).

(c) `neutral_convertible` of 163.1 is kept.

(d) Open points of (b), found before implementing it (2026-11-13, not yet
decided, to settle when the arity case is implemented):
- [SUPERSEDED by 163.6 (d) point 1 and the review remark of 2026-11-13 below:
  the sentence is wrong, a `Chain` already suffices to retype the variable,
  no conversion of the domains is required anywhere.]
  The right side of `arity_body` applies `u` at the annotation `D'` to the
  variable of the LEFT binder `D`; by `type_App` and the typed endpoints of a
  nontrivial `Chain`, it can hold only when `D` and `D'` are convertible. The
  condition `Chain Σ Γ D D'` of (b) is then too weak and should read
  `convSpec0 typing Σ Γ D D' (tSort sA)`; this is what a movable telescope
  gives if the domain variable of an arity entry always refers to an entry at
  a level the mask keeps (to check against `entry_movable` / `movable_tel`).
- (b) reads `A` and `B` through `up_core`; a value typed at an outer tower
  `tUp s s' (tProd ...)` is not typed at the bare product (`conv_up_Prod` moves
  the tower to the codomain), so either the case asks `A`, `B` to be products
  literally, or the join reads the tower as the PCUIC walk does
  (`tower_head`, `tower_arity_bridge` in `PCUICSafeConversionView.v`).

163.6 Decision (coordinator, 2026-11-13) on 163.5 (decided, to review, 2026-11-13).
(a) to (c) of 163.5 stand: `Chain` join at two sorts, a third (arity) case in
`comparable_types`, `neutral_convertible`, no root text change.
(d) point 1: the arity case keeps `PCUICConversionChain.Chain Σ Γ D D'` and
does NOT require conversion. Reason: by `entry_movable` (PCUICCumulativitySpec.v)
the domain of an arity entry is `tRel j` with `pre[j]` a SORT entry, and the
two arguments of a sort entry in two nodes are only chain related (for example
`nat` against `tUp 0 1 nat`). `arity_body` stays as it is: its right
application is typed under `vass na' sA' D'`, and the comparison moves it to
the left context `vass na sA D` with `ctx_moves_vass_chain` (a `Chain` between
the binder types suffices), as the PCUIC node walk does
(`template_split_arity_bridge`). The obstacle stated in 163.5 (d) (a `Chain`
between applications at `D` and `D'` would need `D ≡ D'`) does not arise,
because each `Chain` lives in its own context and the right one is transported.
(d) point 2: `A`, `B` are read through `up_core`, as the PCUIC walk does: a
value typed at a tower is typed at its core product (`PCUICLiftTower.tower_lower`),
and `tower_arity_bridge` is applied with `T :=` the core product.
Implemented (compiled) in `UntypedConversionSoundness.v`, final text:
```
Definition comparable_types Γ A B : Type :=
 (PCUICConversionChain.Chain Σ Γ A B
  + (∑ s s', (A = tSort s) * (B = tSort s')))
 + (∑ na sA sB D C na' sA' sB' D' C' l l',
    (up_core A = tProd na sA sB D C) * (up_core C = tSort l) *
    (up_core B = tProd na' sA' sB' D' C') * (up_core C' = tSort l') *
    PCUICConversionChain.Chain Σ Γ D D').
Definition comparable_join Γ t u A B (c : comparable_types Γ A B) : Prop :=
 match c with
 | inl (inl _) => template_erased_join Σ Γ Γ t u
 | inl (inr _) => ∥ Chain Σ Γ t u ∥
 | inr (na; sA; sB; D; C; na'; sA'; sB'; D'; C'; _) =>
     ∥ arity_body Γ na sA sB D C na' sA' sB' D' C' t u ∥
 end.
Definition untyped_convertible Γ t u : Prop :=
 forall A B, typing Σ Γ t A -> typing Σ Γ u B -> forall c : comparable_types Γ A B,
 comparable_join Γ t u A B c.
Definition neutral_convertible Γ t u : Prop :=
 match t with
 | tInd _ _ _ => untyped_convertible Γ t u
 | _ => template_heterogeneous_conversion Σ Γ t u
 end.
```
Old `untyped_convertible`: `forall A B, typing Σ Γ t A -> typing Σ Γ u B ->
comparable_types Γ A B -> template_erased_join Σ Γ Γ t u`. Old last line of
`neutral_sound`: `template_heterogeneous_conversion Σ Γ (strip_up t) (strip_up u)`;
new: `neutral_convertible Γ (strip_up t) (strip_up u)`.
Changed lemma statements: `neutral_join` (conclusion `join Γ Γ t u`) is
replaced by `neutral_convertible_sound` (same hypotheses, conclusion
`untyped_convertible Γ t u`, extra hypothesis `hComparison`);
`shortcut_sound` keeps its text and now also takes `hComparison` (section
`Comparable`). New lemmas: `convertible_of_joins` (join at all typings gives
`untyped_convertible`), `type_chain_convertible` (a `Chain` of two terms typed
at sorts gives `untyped_convertible`), `chain_up_core`,
`arity_chain_sort_absurd`, `ind_under_lifts_sorted`, `lifts_at_sort`,
`neutral_cases`. None of them changes a root or adds a hypothesis to a root.

Review remark (2026-11-13), from the user's review agent on `db4859c53`:
[P1] the masked head comparison of `UntypedConversion.v` (`global_heads`,
`neutral_step`, `template_masked_compare`) accepts instances for which the old
downward join is unsound, and `UntypedNeutralSoundness.v` still expected the
unmasked comparator. Answer: this is what the option 4 contract of 162.7 and
163 replaces; the masked node cases of `UntypedNeutralSoundness.v` are proved
against the NEW contract (`neutral_convertible`, `untyped_convertible` with
`comparable_join`) with the masked test, see 163.7. [P2] 163.5 (d) point 1
claimed that applying the right function to the left variable needs
convertible domains. That is wrong: a `Chain` between the domains suffices to
retype the variable (`PCUICSafeConversionElChains.v`, around line 709, transports
the typing along the chain). Answer: `Chain D D'` is kept (163.6), the typing
of the variable is transported along the chain by that code, conversion is
required nowhere; the old sentence of 163.5 (d) is marked superseded.

### 163.7 Constructor nodes in `neutral_convertible`; masked node cases proved (decided, to review, 2026-11-13)

Context: 162.7 option 4 and 163.6. The masked inductive and constructor node
cases of `global_application_sound` (UntypedNeutralSoundness.v) are now proved
against the new contract, so the replacement contract of 163.6 is implemented
for the neutral step.

Decision 1 (statement change, not a root). In
`UntypedConversionSoundness.v`, `neutral_convertible` also treats constructor
nodes specially.

Old text:
```
Definition neutral_convertible Γ t u : Prop :=
 match t with
 | tInd _ _ _ => untyped_convertible Γ t u
 | _ => template_heterogeneous_conversion Σ Γ t u
 end.
```
New text:
```
Definition neutral_convertible Γ t u : Prop :=
 match t with
 | tInd _ _ _ => untyped_convertible Γ t u
 | tConstruct i _ _ _ => untyped_convertible Γ t u ×
     (forall md id, declared_inductive Σ i md id -> ind_var i md id = None ->
      template_heterogeneous_conversion Σ Γ t u)
 | _ => template_heterogeneous_conversion Σ Γ t u
 end.
```
Reason: two constructor nodes compared by the almost untyped checker can sit at
unrelated types (two instances `v`, `v'` of a block with a variance give types
`tInd i v ..` and `tInd i v' ..` with no chain between them in general), and
`conv_Construct_irr` needs a common type, so the heterogeneous conversion is
not provable for masked constructor nodes. `untyped_convertible` supplies a
`comparable_types` witness, which for a constructor can only be a `Chain` of
the two types (`construct_comparable`); the right node is then retyped at the
left type and aligned (`ctor_node_align`, then `constructor_nodes_conversion`
at the same instance). The second component keeps the old heterogeneous
conversion for blocks without variance, so those behave exactly as before; it
is what projections need: the subject of a projection is typed at a record,
and a record has no variance (`ind_movable_no_projs`), so
`neutral_projection_subject` recovers the heterogeneous conversion of the
subjects.

`neutral_cases`, old text:
```
Lemma neutral_cases {Γ x y} : neutral_convertible Γ x y ->
 template_heterogeneous_conversion Σ Γ x y \/ exists i v args, x = tInd i v args /\ untyped_convertible Γ x y.
```
New text:
```
Lemma neutral_cases {Γ x y} : neutral_convertible Γ x y ->
 template_heterogeneous_conversion Σ Γ x y \/ (exists i v args, x = tInd i v args /\ untyped_convertible Γ x y)
 \/ (exists i k v args, x = tConstruct i k v args /\ untyped_convertible Γ x y).
```
`neutral_convertible_sound` keeps its statement; its proof has a third case
for constructors (`construct_under_lifts`, `construct_comparable`,
`construct_family`, `lifts_at_ind`).

Decision 2 (proof structure). `global_application_sound` keeps its statement.
Its node cases now read the masked comparison (`template_masked_compare`) and
no longer go through `template_constraint_instance_accepts`. New lemmas in
UntypedNeutralSoundness.v: `heterogeneous_neutral`, `untyped_movable_walk`
(the untyped analogue of the movable telescope walk, giving `EC.args_goal`),
`neutral_of_typed_head`, `constructor_nodes_convertible`,
`inductive_nodes_convertible` (mask `Some`: `masked_instance_eqb_cmp`, the
walk, `ind_nodes_goal_chain`, `type_chain_convertible`; mask `None`: the old
`inductive_nodes_conversion`), `constructor_neutral_of_typed_right`,
`constructor_nodes_neutral`, `neutral_ordinary_head` (an ordinary application
head is not a node: an applied node has no prefix, a bare one is a global
head), `neutral_projection_subject`. New lemmas in
UntypedConversionSoundness.v: `construct_family`, `lifts_at_ind`,
`construct_under_lifts`, `construct_comparable`. No root and no assumption
text changes.

### 163.8 Internal statements of the step soundness under the three case contract (decided, to review, 2026-11-13)

Context: with the ruling on 162.7 (option 4) a comparison now guarantees
`comparable_join c` for each case `c` of `comparable_types` (note 163.6). The
step soundness file `UntypedConversionStepSoundness.v` and the hook in
`UntypedRecordSoundness.v` were ported. No root, no assumption and no
definition of note 163.6 changes; only internal lemmas change.

Decision, changed statements (old and new text):

1. `untyped_convertible_vass_chain` (hypotheses unchanged).
   Old conclusion:
   ```
   untyped_convertible (Σ := Σ) (Γ ,, vass na s C) t u -> untyped_convertible (Σ := Σ) (Γ ,, vass na' s' C') t u
   ```
   New conclusion:
   ```
   untyped_convertible (Σ := Σ) (Γ ,, vass na s C) t u ->
   TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ (Γ ,, vass na' s' C') (Γ ,, vass na' s' C') t u
   ```
   Reason: moving an `untyped_convertible` to the other context would need
   every case of `comparable_types` to move along the chain; the callers only
   use it at two terms of the same type, where the join is what is needed.

2. `eta_sound`. Old hypothesis:
   ```
   (bodies : untyped_convertible (Σ := Σ) (Γ ,, vass na sa C) (eta_body na sa sb C B t) (eta_body na sa sb C B u))
   ```
   New hypothesis:
   ```
   (bodies : TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ (Γ ,, vass na sa C) (Γ ,, vass na sa C)
     (eta_body na sa sb C B t) (eta_body na sa sb C B u))
   ```
   The conclusion `∥ convSpec0 typing Σ Γ t u (tProd na sa sb C B) ∥` is unchanged.

3. `product_default_hook` (UntypedRecordSoundness.v). Old text:
   ```
   forall Γ t u X Y s na sa C na' sa' sb' D' B,
     Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
     Ast.isLambda t' || Ast.isLambda u' = false ->
     typing Σ Γ t X -> typing Σ Γ u Y -> comparable_types (Σ := Σ) Γ X Y ->
     wf_local Σ (Γ ,, vass na sa C) -> PCUICConversionChain.Chain Σ Γ C D' ->
     typing Σ Γ t (tProd na' sa' sb' D' B) -> typing Σ Γ (tProd na' sa' sb' D' B) (tSort s) ->
     under (Untyped.conv (Ast.Env.vass na (trans C) :: trans_local Γ)
       (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0]) (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0])) (Some true) ->
     ∥ convSpec0 typing Σ Γ  t u X ∥.
   ```
   New text: the hypothesis `comparable_types (Σ := Σ) Γ X Y ->` is removed
   and the conclusion is
   ```
     forall comparable : comparable_types (Σ := Σ) Γ X Y, comparable_join (Σ := Σ) Γ t u X Y comparable.
   ```
   Reason: in the arity case the right side is not typed at `X` (only its
   domain is chain related), so a conversion at `X` does not hold; the
   guarantee is `arity_body`, as for every other comparison.

4. `irrelevance_sound`. Old conclusion `∥ convSpec0 typing Σ Γ t u A ∥`, new
   conclusion `comparable_join (Σ := Σ) Γ t u A B comparable`. In the sort and
   arity cases the premises are contradictory (a sort or an arity has a
   relevant sort, by `irrelevant_sort_absurd` and the new `arity_sort_relevant`).

5. `comparable_product` (a term typed at a type comparable with a product is
   typed at the product) is removed: false in the arity case. Its callers
   (`lambda_head_sound`, `product_default_sound`) go through the new
   `eta_comparable_sound`.

New lemmas (all in UntypedConversionStepSoundness.v, no new hypothesis):
`surface_product_sorted` (a typed term whose core is a product is a lift tower
over it: sorted and chain related); `prod_dom_chain_any` (a chain of domains
gives a chain of products over any codomain, by `conv_Prod` and `conv_up_dom`,
the codomain transported along the chain; compare `prod_dom_chain_of` whose
codomain is a sort; per review remark P2 the domains are only chain related,
typing is transported along the chain); `chain_moved` (a chain moves along a
`normal_ctx_transport`, the empty extension case of `chain_transport` of
PCUICRaiseJoin); `eta_comparable_sound` (eta expansion at a product typing one
side, all three cases; the arity case compares the bodies at their codomain
sorts through the `inl (inr _)` case, obtains a chain of the bodies and moves
it to the left binder); `arity_sort_relevant`; `eta_app_step` (a conversion of
a side typed at an arity gives the conversion of its application to the bound
variable at the codomain sort, by weakening and `conv_app_step`);
`comparable_join_conversions` (each case of the guarantee is stable under
conversion of either side at its own type; replaces `join_conversions` at the
end of `conv_step_sound`). `product_head_sound` now builds a `Chain` of the two
products (domains and codomains compared as sorts give chains through the
`inl (inr _)` case) and concludes through `type_chain_convertible`;
`sort_head_sound` concludes through `convertible_of_joins`.

### 163.9 The lazy delta and delta height layers take the type relation as a parameter (decided, to review, 2026-11-13)

Context. The generic lazy delta files (`TemplateConversionLazyDeltaCompleteness.v`,
`TemplateConversionDeltaHeightCorrectness.v`) are shared by the typed Template checker and the
almost untyped checker. They required the pairs of types of compared operands to be
`comparable_types`. With 163.5 to 163.6 that relation has a third case (arities with Chain
related domains). The typed Template reference (`TemplateConversionLazyDeltaInferred.v`) only
compares at a common type or at two sorts, so it cannot be defined in the arity case.

Decision. Both sections take the relation as a parameter, with a map from a base relation:

```
Definition lazy_delta_base_types {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ A B : Type :=
  PCUICConversionChain.Chain Σ Γ A B + ∑ s s', A = tSort s × B = tSort s'.
Context ... {related : context -> term -> term -> Type}
  {related_base : forall Γ A B, lazy_delta_base_types Σ Γ A B -> related Γ A B}.   (* LazyDeltaCompleteness *)
Context ... (related : context -> term -> term -> Type)
  (related_base : forall Γ A B, lazy_delta_base_types Σ Γ A B -> related Γ A B).   (* HeightCorrectness *)
```

The typed Template side instantiates `related := lazy_delta_base_types Σ`, `related_base := id`
(its old relation, the two case `comparable_types` before 163.5, written out); the untyped side
instantiates `related := comparable_types`, `related_base := fun _ _ _ x => inl x`.

Changed statements (old, then new; every occurrence of the type relation premise):

```
(* LazyDeltaCompleteness, Context reference_defined, and lazy_delta_defined's last premise *)
old:  comparable_types (Σ := Σ) Γ A B ->        (related : comparable_types (Σ := Σ) Γ A B) :
new:  related Γ A B ->                          (related_types : related Γ A B) :
(* record field *)
old:  pair_types : comparable_types (Σ := Σ) pair_context pair_left_type pair_right_type
new:  pair_types : related pair_context pair_left_type pair_right_type
(* HeightCorrectness: the `ready` premise of delta_height_progress, delta_height_common,
   delta_height_types, and delta_height_progress's last premise *)
old:  comparable_types (Σ := Σ) Γ A B ->        (related : comparable_types (Σ := Σ) Γ A B) :
new:  related Γ A B ->                          (relatedAB : related Γ A B) :
(* LazyDeltaInferred.lazy_delta_inferred_reference_defined, HeightInferred.height_argument_ready *)
old:  (comparable : comparable_types (Σ := Σ) Γ A B) :     (related : comparable_types (Σ := Σ) Γ A B) :
new:  (comparable : lazy_delta_base_types Σ Γ A B) :       (related : lazy_delta_base_types Σ Γ A B) :
```

`delta_height_sound` keeps its text (`untyped_convertible` premise and conclusion); its proof now
moves the comparable join along the scheduled reductions with
`UntypedConversionStepSoundness.comparable_join_conversions` (163.8), so the file requires
`UntypedConversionStepSoundness`. The conclusions of the typed roots
(`lazy_delta_inferred_common`, `lazy_delta_inferred_types`, `delta_height_inferred_*`,
`height_lazy_inferred_*`) are unchanged.

Reason. Option 4 (162.7) only moves the untyped checker's guarantee; the typed Template checker
keeps its old contract, so the shared layer must not force the arity case on it.
Alternative rejected: proving the typed reference defined at arities (would need a common upper
arity through `type_UpA`, a new obligation on the typed checker).

### 164 The almost untyped checker's completeness keeps the two case type relation (decided, to review, 2026-11-13)

Context. Option 4 of 162.7 gave `comparable_types` a third (arity) case for
soundness (163.5, 163.6). The completeness side (`task_progress`,
`untyped_completeness_obligations`, `progress_of_answer`,
`comparable_types_sorted`, `obligation_head`, the lazy delta definedness
lemmas) used `comparable_types` as its precondition. In the arity case a
completeness statement would have to show `answer = true` from
`untyped_related`, and the callers (task children, the lazy delta height
argument, 163.9) only ever produce the two old cases.

Decision. Completeness and definedness keep the relation of `754c84ae3`,
under the name `lazy_delta_base_types` (the definition of 163.9, moved from
TemplateConversionLazyDeltaCompleteness.v to UntypedConversionSoundness.v so
both checkers import it; its body is the old body of `comparable_types`).
Soundness keeps the three case `comparable_types`; a base pair enters it by
`inl`.

Old text (UntypedCompleteness.v, `task_progress` and `obligation_values`,
same change in both):
```
   comparable_types (Σ := Σ) Γ A A' -> value_progress Γ t u A
```
New text:
```
   lazy_delta_base_types Σ Γ A A' -> value_progress Γ t u A
```
with
```
Definition lazy_delta_base_types {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ A B : Type :=
  PCUICConversionChain.Chain Σ Γ A B + ∑ s s', A = tSort s × B = tSort s'.
```
which is word for word the body `comparable_types` had at `754c84ae3`, so
these statements are unchanged in meaning against that base. The same
renaming is applied (not yet compiled, see 164.1) in UntypedCompletenessSteps
(`progress_of_answer`, `comparable_types_sorted`, `obligation_head`),
UntypedHeadCompleteness (`comparable_sym`, `hi_comparable`) and
UntypedLazyDeltaCompleteness (instantiating `related := lazy_delta_base_types Σ`
and `related_base := fun _ _ _ x => x`).

Reason. The arity case is produced only by the soundness of the join at
two arity types; no completeness task is created at such a pair.

### 164.1 Open: the untyped completeness has no case for two nodes of a movable block (decided, to review, 2026-11-13)

Not a decision, a record of the blocker met. `chain_lagree` has a third
constructor `lagree_var` since note 128. In UntypedCompletenessSteps
`values_complete` (lifted heads, line ~355 and ~371) the case is open: the
cores are `tInd i u args` and `tInd i u' args'` with
`cmp_universe_instance_variance` and `ind_args_chain`, and
`obligation_head`'s completeness premise accepts only
`∥convSpec0 t u A∥` or two products in a Chain. The same case is missing in
UntypedHeadCompleteness (169, 201, 659: `chain_lagree`; 182, 664:
`type_ctor_inj_ind_left`, which returns a sum), UntypedRecordCompleteness 214
and UntypedGlobalCompleteness 432. Needed: the untyped mirror of the
Template movable walk (note 162, TemplateConversionSplitMovable.v), with a
third disjunct in `obligation_head`'s premise for two variance related
inductive nodes. Proposed text of the premise:
```
     ((∥ convSpec0 typing Σ Γ  t u A ∥ +
       (is_prod t = true × is_prod u = true × ∥ PCUICConversionChain.Chain Σ Γ t u ∥) +
       (∑ i u0 u1 args args' mdecl idecl v, t = tInd i u0 args × u = tInd i u1 args' ×
          declared_inductive Σ i mdecl idecl × ind_var i mdecl idecl = Some v ×
          cmp_universe_instance_variance (eq_universe Σ) v u0 u1 ×
          ind_args_chain Σ Γ mdecl idecl u0 u1 args args')) -> answer = true)
```

## F. Spec changes awaiting review (condensed, from `fully-annotated-syntax`)

Short list of what still needs a ruling and of decisions taken without one.
The current state is in `PLAN.md`, `safechecker/theories/README.md`,
and `docs/abstract-positivity.md`. The long
historical log (detailed change list, 2026-10-21 status, untyped checker
plan, primitives plan) is in git: `git show b095d2c13:TO_REVIEW.md` (the last
long version); older ones at `6a9cc119f` and `eb88a8f0`. Comments in the
code citing "section N" or numbers like (49) refer to those versions.

Guiding principle: duplicated data in a node is compared, never forced equal.

### F1. Awaiting your ruling

**F1.1 SProp subsingleton large elimination** (`e75a09764`). In
`check_ind_sorts` an SProp inductive with one constructor eliminates into any
sort when every relevant field occurs literally as an index of the conclusion
(`constructor_indices_cover`, EnvironmentTyping.v); gives `Eq`, `HEq`, `Acc`.
The singleton iota rules require `constructor_fields_are_proofs`.
*Question:* is Lean's literal test `In (tRel k) cstr_indices` the right one?

**F1.2 Matches and fixpoints on records are ruled out** (`8571bf412`,
`f7999a5c1`). `case_side_conditions` has `no_eta`, `wf_fixpoint` has
`check_no_projections` (PCUICCumulativitySpec.v). Alternative: an
eta-expanding weak head rule as in Lean (`toCtorWhenStructure`) and Rocq,
needed if Lean `casesOn` on structures should stay a match. Which one?

**F1.3 Structure-like inductives without projections are not records**
(`f7999a5c1`). `eta_record` requires declared projections; Lean treats every
one-constructor non-indexed inductive as a structure. Deliberate divergence,
closed only by the rule of 1.2.

**F1.4 `dn_neutral_proj` carries `consistent_instance_ext`** (`fe8c0340c`).
Premise put on the normalization rule (normalization assumption asks more)
rather than derived through the typing boundary (which would make
`normal_derivation_typing` depend on `wf Σ`).

**F1.5 `DeepTypeCtorInjStatement` is assumed in its sorted form** (`c3a271b26`). Both types
and the returned component comparisons are typed at sorts. A strengthening:
equivalent to the unsorted form only under the conversion boundary.

**F1.6 `ind_type_sort` may be removable** (`85c004e63`, `f75562469`). Only
reader is `idecl_binder`, where only the name matters
(Environment.v:479). *Question:* remove it or keep it as recorded data?

**F1.7 `destArity_spec` only under `sorted_arity`** (`edd37e7b3`,
PCUICLiftSubst.v:710). Alternative: a `destArity` that checks recorded sorts.

**F1.8 Guard contract strengthenings** (`ef2dfeb4e`, `4c7a14c16`).
`guard_extends` uses `lookup_agree` (forced by `arities_env`) instead of
`extends`; `guard_term_reannotation`/`guard_environment_reannotation` added;
the axiom `guard_red1` was dropped. *Please confirm* the contract shape
(PCUICGuardSpecification.v).

**F1.9 Template guard coincidence** (2026-10-22). `TemplateGuardCoincide`
(`template_guard ... <-> fix_guard/cofix_guard`) is stated for every block,
typed or not; the earlier interface only asked it of well-typed blocks, which
suffices. Plus the class `TemplateGuardObligations`. Extraction uses
`direct_unguarded_template_guard` at `accept_all_guard`. Keep the stronger
statement?

**F1.10 Lean quotients** (2026-10-23; the overall approach was ruled, the
details below were not). `cst_quot`/`on_quot_decl` against a schema;
retroknowledge `retro_quot`, `retro_quot_mk`, `retro_eq`; `quot_eq_shape`
pins `Eq` and its constructor `Eq.refl`; the `QuotType`/`QuotMk` constants
are the ones retroknowledge names (unique, as in Lean); no declaration order
imposed beyond what typing the schema forces; `conv_quot_lift`/
`conv_quot_ind` as typed redex rules; checked by `direct_quot_declaration`.

**F1.11 Quotient reductions in normal forms** (2026-10-23/25).
- Matched argument must be relevant (Lean also reduces in Prop): divergence.
- `conv_quot_lift` asks the `Quot.mk` codomain annotation to be
  non-propositional (needed by the set model): second divergence.
- `Quot.sound` is a safe axiom (setmodel `quot_sound_type`); a second shape
  `sprop_eq_type` (ConsistencySpec.v) admits the importer's `Quot.sound@1`.
  Checked only on hand-written terms (`AxiomExamples`), not on importer output.

**F1.12 Uniform parameters** (`85144f509`, `958644196`, `b095d2c13`). Status unclear whether these need a
ruling: `ind_npars_rec` is recorded and authoritative (your choice);
`constructor_uniform` rejects the Rocq-accepted phantom-hidden neutral
application (you authorized this); SProp proofs stay opaque to the
uniformity comparison.

### F2. Decisions taken without you, still relevant

- **Abstract positivity** (`f241695b3` and follow-ups): `PositivityCriterion`
  is a parameter of `wf`; the production instance is opt-in
  (`PCUICPositivityDefault.v`), never global.
- **Nested kernel is the executable kernel** (`318d62e03`, `be6d7aa41`,
  `b095d2c13`); the direct kernel is the refinement reference; no Core/public
  split, uniformity checked per declaration.
- **Nested positivity restrictions**: fixpoint unfolding refused inside
  opened containers (`986ccbc6a`); openings bounded by an LPO on erased
  boundaries (`ba14db925`, `e6fc6cc34`), which decides which nested blocks
  are accepted; `rc_notin` capture condition (`ead08ea79`). Completeness is
  only for `nested_env_fixfree` environments.
- **Only the typed nested checker kept** (`e6ebf5e2d`, `9f922142a`).
- **Template inductives** translated as polymorphic blocks with Prop copies
  (`7834d9fe2`, `d04ec95fe`, `4cf83141f`); irrelevant variance decided on
  Template blocks and required well formed (`ca9477dbc`, `9176752e9`,
  `c346c39bd`).
- **Positivity up to reduction** (`17d8e19c3`): `pos_arg_red` with the
  untyped `positivity_step` (iota only at relevant inductives, fixpoints only
  on relevant declared arguments, closed bodies). Applies to the ordinary
  criterion; the production criterion is comparison-based. Status unclear
  whether still relevant.
- **Spec choices** (numbers refer to the long log): no inductive
  cumulativity (49, 50, 53, your ruling); `DeepTypeCtorInjStatement` and
  `DeclarativeComparisonInjectivity` are assumptions (`32a978b72`); redex
  equations stay (`02672c34a`); constructor instance free in iota/proj;
  `conv_LetIn` keeps `vdef` (`977d0bd84`); both iota rules use the declared
  relevance; `conv_Case` without operational relevance selector
  (`c3818d02a`); match carries `pindices`/`psort` (`b9b981d39`);
  deterministic weak head strategy (19, 20); `DeepNormalizationIn` repaired
  (`0319b7fb5`).
- **Primitives** (`651531c67`, `a3e191d21`): `type_Prim` is active;
  `RetroknowledgeWellformed` replaces the primitive-free assumption; the
  set model keeps an empty-retroknowledge premise.

### F3. Open (not rulings)

- Normalization, `DeepTypeCtorInjStatement`, declarative injectivity remain assumptions.
- No structural Template guard; consistency corollary for checker runs.
- Template checker entries use the certified recursive lazy-delta comparator.
  Unrestricted speculative reduction remains open under the present
  normalization assumptions (see old plan step 4 above).
- General nested set-model completion unfinished.

## 165. Untyped movable-node completeness: proof architecture

The public soundness contract keeps the three cases introduced in 163.6;
ordinary completeness and definedness continue to use `lazy_delta_base_types`.
Movable arity arguments are compared using final-sort-raised witnesses with the
same Template erasure. Their assigned products are related by a domain Chain,
and their pointwise argument goal supplies conversion of the raised witnesses.
This reduces the new argument task to the existing completeness hypothesis.

The private movable-head witness retains an actual node Chain alongside
`var_nodes`. The Chain supplies agreement after weakening under a fresh binder.
Bare argument agreement in the original context would be insufficient: its
arity clause can be vacuous when the domain has no inhabitants in that context.

`nf_core_size` now descends through `nfIndV`, `nfEl` and `nfElFam`. Lambda cost
counts the body; the lambda and eta comparison cases do not visit its annotation
normal forms. Consequently `el_arg` and `el_args` do not decrease this measure,
and the argument bounds retained in movable node certificates suffice for the
raised-witness comparisons. Existing comparison and Chain size-invariance
statements are preserved. This changes the termination proof without adding a
normalization hypothesis.

Movable constructor comparison obtains its parameter agreement from common
result typing. Its positive premise requires conversions of the remaining
fields. V certificates retain the normalized result family and the remaining
fields, so parameter bounds are recovered through the encoded result family.
Nonmovable constructors continue to use full instance and argument comparison.

The helper modules separate arity joins, normalization/measure facts, entry
comparison, inductive walks and constructor fields. `TemplateMovableMaskTests`
checks 44 metadata and comparison-dispatch examples, including pending arity
mask suppression. These declaration-data tests do not establish end-to-end
acceptance of the fixtures by the environment checker. Four additional CoreSize
regressions cover the termination-measure boundaries.

The positivity traversal uses a separate full rank, `nested_positive_size`: it
visits lambda annotations that conversion ignores. Its comparison and Chain
invariance lemmas therefore accompany the full rank rather than borrowing the
conversion measure. Movable telescope bounds track the preceding sort entries;
an arity parameter's domain refers to one of those retained entries. This keeps
annotation traversal accounted for despite the compressed `nfElFam` encoding.

### 166 Statements changed by the cumulative completeness work, old and new text (decided, to review, 2026-11-13)

Context. Note 165 describes the movable node completeness work (`f848b55d5`,
first written as `a79a92f83` on `1ae99bc88`) in prose only. Its reconciliation
with recursive conversion (`c63a55430`) changed further statements and has no
note. This note quotes the old and the new text of every statement the two
commits changed. Statements only added (helper lemmas, new modules) are
named, not quoted; their text is new.

Decision. Record the changes below for review. None of them is a root
statement or an open assumption: `cmpst.py 754c84ae3` reports no difference in
the roots, and the shared statements file is unchanged.

#### 166.1 `f848b55d5`: completeness of the untyped checker on movable nodes

Old text is from `1ae99bc88` (equal to `9ad43b88f`, its rebased copy, except
for the `backend engine` arguments of `task_progress`, which `9ad43b88f`
already has and which are not changes of this work).

Reason, for the first five items. Two nodes of a movable block can be
convertible with distinct universe instances, and a constructor of a movable
block can be typed at the instance of its type after a lift. The head and
constructor obligations therefore conclude from a relation that admits these
pairs (`head_comparison`, `construct_positive`) instead of the exact instance
comparison, and the constructor case takes one common type so that its
parameters agree by typing. The old conclusions were strictly stronger
premises of `answer = true`, so the new ones prove more acceptances.

The new definitions (UntypedCompletenessSteps.v and UntypedGlobalCompleteness.v):

```coq
Definition movable_head_related Γ t u : Type :=
  PCUICChainCollapse.var_nodes (Σ := Σ) Γ t u × ∥ PCUICConversionChain.Chain Σ Γ t u ∥.
Definition head_comparison Γ t u A : Type :=
  (∥ convSpec0 typing Σ Γ t u A ∥ +
   (is_prod t = true × is_prod u = true × ∥ PCUICConversionChain.Chain Σ Γ t u ∥)) +
  movable_head_related Γ t u.
Definition construct_positive Γ i k ui args Y (md : mutual_inductive_body) (id : one_inductive_body) :=
  ∑ ui' args', (Y = tConstruct i k ui' args') ×
  (template_masked_compare universes i ui ui' = Some true) ×
  match ind_var i md id with
  | None => All2 (fun x y => ∑ A, convSpec0 typing Σ Γ x y A) args args'
  | Some _ => All2 (fun x y => ∑ A, convSpec0 typing Σ Γ x y A)
      (skipn md.(ind_npars) args) (skipn md.(ind_npars) args')
  end.
```

`template_masked_compare` (TemplateConversion.v) compares the instances
exactly when the block has no mask and blends the irrelevant positions of the
right instance into the left one when it has.

`construct_complete` (UntypedGlobalCompleteness.v). Old:

```coq
Lemma construct_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations child)
  Γ i k ui args Y TX TY :
  typing Σ Γ (tConstruct i k ui args) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < bound) args ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tConstruct i k ui args)) (trans Y)) (Some answer) /\
    ((∑ ui' args', (Y = tConstruct i k ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
       All2 (fun x y => ∑ A, convSpec0 typing Σ Γ  x y A) args args') -> answer = true).
```

New:

```coq
Lemma construct_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ i k ui args Y mdecl idecl cdecl A s :
  declared_constructor Σ (i,k) mdecl idecl cdecl ->
  typing Σ Γ (tConstruct i k ui args) A -> typing Σ Γ Y A ->
  typing Σ Γ A (tSort s) -> Sort.is_sprop s = false -> C.whnf Σ Γ Y ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < bound) args ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tConstruct i k ui args)) (trans Y)) (Some answer) /\
    (construct_positive Γ i k ui args Y mdecl idecl -> answer = true).
```

`obligation_head` (field of `untyped_head_obligations`, UntypedCompletenessSteps.v). Old:

```coq
Record untyped_head_obligations := {
 obligation_head : forall Γ t0 t u A A2 s s' n n' A' A'' nA nA'
   (cert0 : C.deep_normal Σ Γ t0 n A nA s)
   (certT : C.certified_derivation Σ (C.nj_normal_whnf Γ t n A' nA s))
   (certU : C.certified_derivation Σ (C.nj_normal_whnf Γ u n' A'' nA' s')),
   convSpec0 typing Σ Γ  t0 t A -> C.whnf Σ Γ t -> C.whnf Σ Γ u -> unlifted t -> unlifted u ->
   (forall child, task_size child < nf_core_size n -> @task_progress cf gc pc pst Σ declarations child) ->
   typing Σ Γ t A -> typing Σ Γ u A2 -> typing Σ Γ A (tSort s) -> typing Σ Γ A2 (tSort s') ->
   lazy_delta_base_types Σ Γ A A2 -> Sort.is_sprop s = false ->
   exists answer,
     exec (Untyped.head_step declarations universes (trans_local Γ) (trans t) (trans u)) (Some answer) /\
     ((∥ convSpec0 typing Σ Γ  t u A ∥ +
       (is_prod t = true × is_prod u = true × ∥ PCUICConversionChain.Chain Σ Γ t u ∥)) -> answer = true) }.
```

New:

```coq
Record untyped_head_obligations := {
 obligation_head : forall Γ t0 t u A A2 s s' n n' A' A'' nA nA'
   (cert0 : C.deep_normal Σ Γ t0 n A nA s)
   (certT : C.certified_derivation Σ (C.nj_normal_whnf Γ t n A' nA s))
   (certU : C.certified_derivation Σ (C.nj_normal_whnf Γ u n' A'' nA' s')),
   convSpec0 typing Σ Γ  t0 t A -> C.whnf Σ Γ t -> C.whnf Σ Γ u -> unlifted t -> unlifted u ->
   (forall child, task_size child < nf_core_size n -> @task_progress cf gc pc pst Σ declarations backend engine child) ->
   typing Σ Γ t A -> typing Σ Γ u A2 -> typing Σ Γ A (tSort s) -> typing Σ Γ A2 (tSort s') ->
   lazy_delta_base_types Σ Γ A A2 -> Sort.is_sprop s = false ->
   exists answer,
     exec (Untyped.head_step declarations universes (trans_local Γ) (trans t) (trans u)) (Some answer) /\
     (head_comparison Γ t u A -> answer = true) }.
```

`head_answer_full` (UntypedHeadCompleteness.v). Old:

```coq
Definition head_answer_full (i : head_input) (tree : Untyped.action bool) : Prop :=
 exists answer, exec tree (Some answer) /\
   ((∥ convSpec0 typing Σ i.(hi_Γ)  i.(hi_t) i.(hi_u) i.(hi_A) ∥ +
     (is_prod i.(hi_t) = true × is_prod i.(hi_u) = true ×
      ∥ PCUICConversionChain.Chain Σ i.(hi_Γ) i.(hi_t) i.(hi_u) ∥)) -> answer = true).
```

New:

```coq
Definition head_answer_full (i : head_input) (tree : Untyped.action bool) : Prop :=
 exists answer, exec tree (Some answer) /\
   (head_comparison (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) i.(hi_A) -> answer = true).
```

`head_answer_full_of` (UntypedHeadCompleteness.v). Old:

```coq
Lemma head_answer_full_of i tree :
 ast_shape_prod (trans i.(hi_t)) && ast_shape_prod (trans i.(hi_u)) = false ->
 head_answer i tree -> head_answer_full i tree.
```

New:

```coq
Lemma head_answer_full_of i tree :
 ast_shape_prod (trans i.(hi_t)) && ast_shape_prod (trans i.(hi_u)) = false ->
 (movable_head_related (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) -> exec tree (Some true)) ->
 head_answer i tree -> head_answer_full i tree.
```

`neutral_answer_sound` (UntypedNeutralCompleteness.v). Old:

```coq
Lemma neutral_answer_sound Γ t u :
  graph body (untyped_neutral (trans_local Γ) (trans t) (trans u)) (Some true) ->
  unlifted t -> unlifted u ->
  UntypedSpineNormal.plain t -> UntypedSpineNormal.plain u ->
  template_heterogeneous_conversion Σ Γ t u.
```

New:

```coq
Lemma neutral_answer_sound Γ t u :
  graph body (untyped_neutral (trans_local Γ) (trans t) (trans u)) (Some true) ->
  unlifted t -> unlifted u ->
  UntypedSpineNormal.plain t -> UntypedSpineNormal.plain u ->
  neutral_convertible (Σ := Σ) Γ t u.
```

`neutral_convertible` (UntypedConversionSoundness.v, already present) gives
`untyped_convertible` at an inductive head, `untyped_convertible` together with
`template_heterogeneous_conversion` at a constructor of a block without a
variance and only `untyped_convertible` at a constructor of a block with one,
and `template_heterogeneous_conversion` otherwise. Reason: two neutral nodes of
a movable block accepted at distinct instances are convertible up to lifts,
not heterogeneously convertible in the template sense.

`untyped_head_case_obligations` (record `untyped_head_case_obligations`, new field `case_movable`, UntypedHeadCompleteness.v). Old:

```coq
Record untyped_head_case_obligations := {
 
 case_record : forall i ind inst args mdecl idecl rmd rid count npars instance,
   convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) (tInd ind inst args) (tSort i.(hi_s)) ->
   typing Σ i.(hi_Γ) (tInd ind inst args) (tSort i.(hi_s)) ->
   declared_inductive Σ ind mdecl idecl -> eta_record idecl = true ->
   trans_minductive_body ind.(inductive_mind) mdecl = Some rmd ->
   trans_one_ind_body ind.(inductive_mind) count npars instance idecl = Some rid ->
   head_answer i (Untyped.all_conv (trans_local i.(hi_Γ))
     (template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) (trans i.(hi_t)))
     (template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) (trans i.(hi_u))));
 
 case_neutral : forall i H,
   head_plain (trans i.(hi_t)) (trans i.(hi_u)) = true ->
   convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) H (tSort i.(hi_s)) ->
   typing Σ i.(hi_Γ) H (tSort i.(hi_s)) -> C.whnf Σ i.(hi_Γ) H ->
   (forall na sA sB A B, H <> tProd na sA sB A B) ->
   (forall ind inst args mdecl idecl, PCUICChainCollapse.lift_core H = tInd ind inst args ->
     declared_inductive Σ ind mdecl idecl -> eta_record idecl = false) ->
   head_answer i (Untyped.neutral (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))) }.
```

New:

```coq
Record untyped_head_case_obligations := {
 
 case_record : forall i ind inst args mdecl idecl rmd rid count npars instance,
   convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) (tInd ind inst args) (tSort i.(hi_s)) ->
   typing Σ i.(hi_Γ) (tInd ind inst args) (tSort i.(hi_s)) ->
   declared_inductive Σ ind mdecl idecl -> eta_record idecl = true ->
   trans_minductive_body ind.(inductive_mind) mdecl = Some rmd ->
   trans_one_ind_body ind.(inductive_mind) count npars instance idecl = Some rid ->
   head_answer i (Untyped.all_conv (trans_local i.(hi_Γ))
     (template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) (trans i.(hi_t)))
     (template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) (trans i.(hi_u))));
 
 case_neutral : forall i H,
   head_plain (trans i.(hi_t)) (trans i.(hi_u)) = true ->
   convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) H (tSort i.(hi_s)) ->
   typing Σ i.(hi_Γ) H (tSort i.(hi_s)) -> C.whnf Σ i.(hi_Γ) H ->
   (forall na sA sB A B, H <> tProd na sA sB A B) ->
   (forall ind inst args mdecl idecl, PCUICChainCollapse.lift_core H = tInd ind inst args ->
     declared_inductive Σ ind mdecl idecl -> eta_record idecl = false) ->
   head_answer i (Untyped.neutral (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u)));
 
 case_movable : forall i,
   movable_head_related (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) ->
   exec (Untyped.head_step declarations universes (trans_local i.(hi_Γ))
     (trans i.(hi_t)) (trans i.(hi_u))) (Some true) }.
```

`untyped_neutral_top_obligations` (record `untyped_neutral_top_obligations`, new field `top_movable`, UntypedNeutralCompleteness.v). Old:

```coq
Record untyped_neutral_top_obligations := {
  top_ind : forall i H ind ui args, i.(hi_t) = tInd ind ui args -> neutral_case_goal i H;
  top_construct : forall i H ind k ui args, i.(hi_t) = tConstruct ind k ui args -> neutral_case_goal i H;
  top_cofix : forall i H mfix idx args, i.(hi_t) = mkApps (tCoFix mfix idx) args -> neutral_case_goal i H;
  top_prim : forall i H p, i.(hi_t) = tPrim p -> neutral_case_goal i H }.
```

New:

```coq
Record untyped_neutral_top_obligations := {
  top_ind : forall i H ind ui args, i.(hi_t) = tInd ind ui args -> neutral_case_goal i H;
  top_construct : forall i H ind k ui args, i.(hi_t) = tConstruct ind k ui args -> neutral_case_goal i H;
  top_cofix : forall i H mfix idx args, i.(hi_t) = mkApps (tCoFix mfix idx) args -> neutral_case_goal i H;
  top_prim : forall i H p, i.(hi_t) = tPrim p -> neutral_case_goal i H;
  top_movable : forall (i : head_input (Σ := Σ) (declarations := declarations)),
    movable_head_related (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) ->
    exec (Untyped.head_step declarations universes (trans_local i.(hi_Γ))
      (trans i.(hi_t)) (trans i.(hi_u))) (Some true) }.
```

`untyped_neutral_case_obligations` (record `untyped_neutral_case_obligations`, new field `neutral_movable`, UntypedRecordCompleteness.v). Old:

```coq
Record untyped_neutral_case_obligations := {
 neutral_case : forall (i : head_input (Σ := Σ) (declarations := declarations)) H,
   head_plain (trans i.(hi_t)) (trans i.(hi_u)) = true ->
   convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) H (tSort i.(hi_s)) ->
   typing Σ i.(hi_Γ) H (tSort i.(hi_s)) -> C.whnf Σ i.(hi_Γ) H ->
   (forall na sA sB A B, H <> tProd na sA sB A B) ->
   (forall ind inst args mdecl idecl, PCUICChainCollapse.lift_core H = tInd ind inst args ->
     declared_inductive Σ ind mdecl idecl -> eta_record idecl = false) ->
   head_answer i (Untyped.neutral (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))) }.
```

New:

```coq
Record untyped_neutral_case_obligations := {
 neutral_case : forall (i : head_input (Σ := Σ) (declarations := declarations)) H,
   head_plain (trans i.(hi_t)) (trans i.(hi_u)) = true ->
   convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) H (tSort i.(hi_s)) ->
   typing Σ i.(hi_Γ) H (tSort i.(hi_s)) -> C.whnf Σ i.(hi_Γ) H ->
   (forall na sA sB A B, H <> tProd na sA sB A B) ->
   (forall ind inst args mdecl idecl, PCUICChainCollapse.lift_core H = tInd ind inst args ->
     declared_inductive Σ ind mdecl idecl -> eta_record idecl = false) ->
   head_answer i (Untyped.neutral (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u)));
 neutral_movable : forall (i : head_input (Σ := Σ) (declarations := declarations)),
   movable_head_related (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) ->
   exec (Untyped.head_step declarations universes (trans_local i.(hi_Γ))
     (trans i.(hi_t)) (trans i.(hi_u))) (Some true) }.
```

`neutral_obligations_from` (UntypedNeutralCompleteness.v). Old:

```coq
Definition neutral_obligations_from (shapes : untyped_neutral_shape_obligations)
  (tops : untyped_neutral_top_obligations) :
  untyped_neutral_case_obligations (Σ := Σ) (declarations := declarations) :=
  {| neutral_case := fun i H => neutral_case_complete shapes tops i H |}.
```

New:

```coq
Definition neutral_obligations_from (shapes : untyped_neutral_shape_obligations)
  (tops : untyped_neutral_top_obligations) :
  untyped_neutral_case_obligations (Σ := Σ) (declarations := declarations) :=
  {| neutral_case := fun i H => neutral_case_complete shapes tops i H;
     neutral_movable := tops.(top_movable) |}.
```

`head_cases_from_neutral` (UntypedRecordCompleteness.v). Old:

```coq
Definition head_cases_from_neutral (no : untyped_neutral_case_obligations) :
 untyped_head_case_obligations (Σ := Σ) (declarations := declarations) :=
 {| case_record := fun i ind inst args mdecl idecl rmd rid count npars instance =>
      record_complete i ind inst args mdecl idecl rmd rid count npars instance;
    case_neutral := no.(neutral_case) |}.
```

New:

```coq
Definition head_cases_from_neutral (no : untyped_neutral_case_obligations) :
 untyped_head_case_obligations (Σ := Σ) (declarations := declarations) :=
 {| case_record := fun i ind inst args mdecl idecl rmd rid count npars instance =>
      record_complete i ind inst args mdecl idecl rmd rid count npars instance;
    case_neutral := no.(neutral_case);
    case_movable := no.(neutral_movable) |}.
```

`tops_complete` (UntypedGlobalCompleteness.v). Old:

```coq
Definition tops_complete : untyped_neutral_top_obligations (Σ := Σ) (declarations := declarations) :=
  {| top_ind := top_ind_complete; top_construct := top_construct_complete; top_cofix := top_cofix_complete;
     top_prim := top_prim_complete |}.
```

New:

```coq
Definition tops_complete : untyped_neutral_top_obligations (Σ := Σ) (declarations := declarations) :=
  {| top_ind := top_ind_complete; top_movable := top_movable_complete; top_construct := top_construct_complete; top_cofix := top_cofix_complete;
     top_prim := top_prim_complete |}.
```

Reason for the three fields: the head step accepts two movable nodes
related by `movable_head_related`; each obligation record carries the proof of
that case down to the place it is discharged (`top_movable_complete`).

`nf_core_size` (safechecker/theories/nested-checker/PCUICNormalCoreSize.v at
`f848b55d5`; the pcuic copy changed in `c63a55430`, 166.2). Old, the changed
cases:

```coq
  | nfLambda _ _ _ a b t => S (nf_core_size a + nf_core_size b + nf_core_size t)
  | nfInd _ u a => S (nf_core_size u + nf_core_size a)
```

New:

```coq
  | nfLambda _ _ _ _ _ t => S (nf_core_size t)
  | nfInd _ u a | nfIndV _ _ u a => S (nf_core_size u + nf_core_size a)
  ...
  | nfEl _ a | nfElFam _ a => S (nf_core_size a)
```

(the old function sent `nfIndV`, `nfEl` and `nfElFam` to the default `1`).
Reason: lambda and eta comparison never visit the annotations of a lambda, and
the arguments of an `El` node must be smaller than the node for the movable
comparisons to recurse on them. The positivity traversal does visit lambda
annotations, so it keeps the old shape under a new name, `nested_positive_size`
(new file PCUICNestedPositivityCoreSize.v; it adds the `nfIndV`, `nfEl` and
`nfElFam` cases). In PCUICNestedPositivityNormalization.v the following 35
statements changed only by replacing `nf_core_size` with
`nested_positive_size` (checked mechanically): `nested_actual_parameter_rank`, `nested_arity_up_type_core`, `nested_fresh_application_rank`, `nested_function_core_parts`, `nested_inductive_normal_children`, `nested_inductive_term_children`, `nested_lambda_body_context_rank`, `nested_lambda_domain_rank`, `nested_lambda_nonproof_children`, `nested_lambda_normal_children`, `nested_lambda_proof_children`, `nested_lambda_whnf_children`, `nested_nf_rename_core_size`, `nested_nf_rename_core_sizes`, `nested_normal_args_smaller`, `nested_normal_core_conv`, `nested_normal_core_retype`, `nested_normal_rank_conversion`, `nested_normal_rank_retype`, `nested_original_parameter_descent`, `nested_parameter_application_frontier_rank`, `nested_product_normal_children`, `nested_product_normal_parts`, `nested_product_term_children`, `nested_sort_normal_core`, `nested_source_descent_rank`, `nested_source_exact_context_rank`, `nested_term_below`, `nested_type_as_normal_rank`, `nested_type_reduct_rank`, `nested_typed_actual_parameter_rank`, `nested_typed_higher_order_parameter_rank`, `nested_upA_child`, `nested_upA_core_size`, `nested_up_child`. The same file's first
`Section Rank` gained the context variable `(hCompare : DeclarativeComparisonInjectivity Σ)`.
This variable is used: `nested_inductive_normal_children` closes its
`nfIndV` case with `nested_positive_ind_args_bounds`
(PCUICNestedPositivityMovableWalkRanks.v), whose section assumes
`DeclarativeComparisonInjectivity Σ`, and the call site in the second
section passes it explicitly. It was therefore kept, although a review of
`a79a92f83` listed it as unused.

`test_environments` (pipeline/Inputs.v). Old entry and comment:

```coq
(** A Stdlib arithmetic closure used as a rejection regression. The manifest
    below records the expected result for the complete environment. *)
   ...
   (* Rejected Stdlib closure and malformed environments *)
   ("stdlib_nat", prop, REJECT, quoted_stdlib_nat.1);
```

New:

```coq
(** A Stdlib arithmetic closure covering equality at irrelevant universe
    instances. Its [f_equal_nat] declaration requires masked comparison of
    [eq]; exact instance comparison rejects this valid closure. *)
   ...
   (* Stdlib equality across irrelevant universe instances. *)
   ("stdlib_nat", prop, ACCEPT, quoted_stdlib_nat.1);
   (* Malformed environments *)
```

Reason: the closure is valid Rocq. `f_equal_nat` uses `eq` at the instance of
its own parameter sort and at `Set`; `eq` is a block with an Irrelevant level,
so these instances are convertible and the checker now accepts. The old
REJECT recorded the incompleteness, not a property of the input.

Added only (named, not quoted): in UntypedGlobalCompleteness.v
`construct_positive`, `ind_exact_masked`, `ind_head_bounds`,
`ind_movable_accepted`, `top_movable_complete`; in UntypedHeadCompleteness.v
`comparable_product_base`, `ind_agreement_not_up`; the new modules
UntypedMovableArityJoin, UntypedMovableCompleteness, UntypedMovableConstructors,
UntypedMovableEntries, UntypedMovableInductives, PCUICNestedPositivityCoreSize,
PCUICNestedPositivityMovableRanks, PCUICNestedPositivityMovableWalkRanks,
TemplateMovableMaskTests; `direct_projection_no_variance` in
TemplateDirectCheckCompleteness.v; `own_entry_rename`, `own_params_rename` in
setmodel NestedInductiveRenaming.v; the `nf_core_size_*` lemmas `el_arg_le`,
`el_args_le`, `el_child_lt`, `el_family_child_lt`, `lambda_annotations`,
`movable_arguments_lt`.

#### 166.2 `c63a55430`: reconciliation with recursive conversion

Old text is from `f848b55d5`.

`nf_core_size` moved: the safechecker copy
(theories/nested-checker/PCUICNormalCoreSize.v) was deleted and dropped from
safechecker/_RocqProject.in; the pcuic copy
(pcuic/theories/Conversion/PCUICNormalCoreSize.v), which still had the old
lambda case, now has the new definition of 166.1 together with the lemmas of
the deleted file (`core_respecting`, `el_gen_core`, `list_el_gen_core`,
`branches_el_gen_core`, `normal_form_eqb_core`, `nested_nf_eqb_core_size`,
`nested_chain_core_size` and the `nf_core_size_*` lemmas). The old pcuic text
of the changed cases is the old text quoted in 166.1. Reason: one measure, in
the library both checkers import.

Uniform changes (checked mechanically: the substitution is the only
difference in the statement).

- The type relation of the recursive and lazy delta layers became the base
  relation `lazy_delta_base_types` (note 163.9 made it a parameter): every
  `comparable_types (Σ:=Σ) Γ A B` (also spelled `(Σ := Σ)`, and with `A'` in
  `execution_enter`) became `lazy_delta_base_types Σ Γ A B`, in
  `untyped_execution_correct` (field `execution_enter`, UntypedCompleteness.v),
  `public_defined`, `recursive_defined_with`, `recursive_probe_defined`,
  `reference_accepts_join`, `untyped_recursive_base_defined`,
  `untyped_structural_argument_defined` (UntypedRecursiveCompleteness.v),
  `structural_arguments_defined` (UntypedStructuralArguments.v),
  `focus_argument_ready` (TemplateConversionDeltaFocusCorrectness.v) and
  `source_typed_total` (TemplateConversionLazyHeadTotality.v), and in the
  section premises `argument_ready` (TemplateConversionLazyHeadTotality.v,
  UntypedRecursiveCompleteness.v) and `reference_defined`
  (UntypedStructuralArguments.v).
- `@task_progress cf gc pc pst Σ declarations child` became
  `@task_progress cf gc pc pst Σ declarations backend engine child` in the
  `ih` premise of `movable_final_raised_compare`,
  `movable_construct_arguments_complete`, `movable_other_entry_compare`,
  `movable_sort_entry_compare`, `untyped_movable_entry` and
  `movable_ind_arguments_complete`, whose sections replace
  `(translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)`
  by `(translated : untyped_source_contract Σ declarations backend)` and add
  `{engine : untyped_execution declarations universes} {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}`,
  as the other completeness sections already did.
- The section of TemplateConversionDeltaFocusCorrectness.v gained
  `(related : context -> term -> term -> Type) (related_base : forall Γ A B, lazy_delta_base_types Σ Γ A B -> related Γ A B)`.

Removed: `join_prefix` (TemplateConversionLazyHeadSoundness.v). Old:

```coq
Lemma join_prefix Γ t u t' u' A B
 (left:convSpec0 typing Σ Γ t t' A)(right:convSpec0 typing Σ Γ u u' B):
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t' u'->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
```

Its role is taken by the new `comparison_prefix`, stated for
`comparable_join`.

The other changed statements:

`delta_focus_common` (TemplateConversionDeltaFocusCorrectness.v). Old:

```coq
Lemma delta_focus_common
 (ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  comparable_types (Σ := Σ) Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
 (ordinary : forall Γ t u A s, typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort s) ->
   exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥))
 Γ t u A s (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
 exists answer : bool, run (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
   (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
```

New:

```coq
Lemma delta_focus_common
 (ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  related Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
 (ordinary : forall Γ t u A s, typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort s) ->
   exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥))
 Γ t u A s (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
 exists answer : bool, run (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
   (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
```

`delta_focus_progress` (TemplateConversionDeltaFocusCorrectness.v). Old:

```coq
Lemma delta_focus_progress
 (ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  comparable_types (Σ := Σ) Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
 Γ t u A B s r (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
 (related : comparable_types (Σ := Σ) Γ A B) :
 exists answer : bool, run (trans_local Γ) (trans t) (trans u) ↦ Some answer.
```

New:

```coq
Lemma delta_focus_progress
 (ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  related Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
 Γ t u A B s r (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
 (relatedAB : related Γ A B) :
 exists answer : bool, run (trans_local Γ) (trans t) (trans u) ↦ Some answer.
```

`delta_focus_types` (TemplateConversionDeltaFocusCorrectness.v). Old:

```coq
Lemma delta_focus_types
 (ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  comparable_types (Σ := Σ) Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
 (types : forall Γ X Y a b, typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
  exists answer : bool, reference (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥))
 Γ t u a b (left : typing Σ Γ t (tSort a)) (right : typing Σ Γ u (tSort b)) :
 exists answer : bool, run (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
   (answer = true <-> ∥ Chain Σ Γ t u ∥).
```

New:

```coq
Lemma delta_focus_types
 (ready : forall Γ t u A B s r,
  typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  related Γ A B ->
  exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
 (types : forall Γ X Y a b, typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
  exists answer : bool, reference (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥))
 Γ t u a b (left : typing Σ Γ t (tSort a)) (right : typing Σ Γ u (tSort b)) :
 exists answer : bool, run (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
   (answer = true <-> ∥ Chain Σ Γ t u ∥).
```

`context` (TemplateConversionDeltaFocusSoundness.v). Old:

```coq
Inductive context :=
| hole
| function_context (na : aname) (sa sb : sort) (A B : term)
    (inside : context) (argument : term)
| argument_context (na : aname) (sa sb : sort) (A B function : term)
    (inside : context)
| projection_context (p : projection) (u : Instance.t) (pars : list term)
    (s : sort) (inside : context)
| case_context (ci : case_info) (p : predicate term) (inside : context)
    (branches : list (branch term))
| lift_context (s s' : sort) (inside : context).
```

New:

```coq
Inductive context :=
| hole
| function_context (na : aname) (sa sb : sort) (A B : term)
    (inside : context) (argument : term)
| argument_context (na : aname) (sa sb : sort) (A B function : term)
    (inside : context)
| projection_context (p : projection) (u : Instance.t) (pars : list term)
    (s : sort) (inside : context)
| case_context (ci : case_info) (p : predicate term) (inside : context)
    (branches : list (branch term))
| lift_context (s s' : sort) (inside : context)
| arity_lift_context (stored_type : term) (s : sort) (inside : context).
```

`erase` (TemplateConversionDeltaFocusSoundness.v). Old:

```coq
Fixpoint erase (inside : context) : TemplateDeltaFocus.delta_context :=
 match inside with
 | hole => TemplateDeltaFocus.dc_hole
 | function_context _ _ _ _ _ inside a =>
   TemplateDeltaFocus.dc_application (erase inside) [trans a]
 | argument_context _ _ _ _ _ f inside =>
   TemplateDeltaFocus.dc_argument (trans f) [] (erase inside) []
 | projection_context p _ _ _ inside => TemplateDeltaFocus.dc_projection p (erase inside)
 | case_context ci p inside brs =>
   TemplateDeltaFocus.dc_case ci
    {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
       Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn);
       Ast.pinvert := Some (map trans p.(pindices)) |} (erase inside)
    (map (fun b => {| Ast.bcontext := map decl_name b.(bcontext);
                     Ast.bbody := trans b.(bbody) |}) brs)
 | lift_context _ _ inside => erase inside
 end.
```

New:

```coq
Fixpoint erase (inside : context) : TemplateDeltaFocus.delta_context :=
 match inside with
 | hole => TemplateDeltaFocus.dc_hole
 | function_context _ _ _ _ _ inside a =>
   TemplateDeltaFocus.dc_application (erase inside) [trans a]
 | argument_context _ _ _ _ _ f inside =>
   TemplateDeltaFocus.dc_argument (trans f) [] (erase inside) []
 | projection_context p _ _ _ inside => TemplateDeltaFocus.dc_projection p (erase inside)
 | case_context ci p inside brs =>
   TemplateDeltaFocus.dc_case ci
    {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
       Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn);
       Ast.pinvert := Some (map trans p.(pindices)) |} (erase inside)
    (map (fun b => {| Ast.bcontext := map decl_name b.(bcontext);
                     Ast.bbody := trans b.(bbody) |}) brs)
 | lift_context _ _ inside => erase inside
 | arity_lift_context _ _ inside => erase inside
 end.
```

`fill` (TemplateConversionDeltaFocusSoundness.v). Old:

```coq
Fixpoint fill (inside : context) (subject : term) : term :=
 match inside with
 | hole => subject
 | function_context na sa sb A B inside a => tApp na sa sb A B (fill inside subject) a
 | argument_context na sa sb A B f inside => tApp na sa sb A B f (fill inside subject)
 | projection_context p u pars s inside => tProj p u pars s (fill inside subject)
 | case_context ci p inside brs => tCase ci p (fill inside subject) brs
 | lift_context s s' inside => tUp s s' (fill inside subject)
 end.
```

New:

```coq
Fixpoint fill (inside : context) (subject : term) : term :=
 match inside with
 | hole => subject
 | function_context na sa sb A B inside a => tApp na sa sb A B (fill inside subject) a
 | argument_context na sa sb A B f inside => tApp na sa sb A B f (fill inside subject)
 | projection_context p u pars s inside => tProj p u pars s (fill inside subject)
 | case_context ci p inside brs => tCase ci p (fill inside subject) brs
 | lift_context s s' inside => tUp s s' (fill inside subject)
 | arity_lift_context T s inside => tUpA T s (fill inside subject)
 end.
```

`focused_quot_universes` (TemplateConversionDeltaFocusTests.v). Old:

```coq
Definition focused_quot_universes : template_universe_comparison :=
 {| template_sort_compare := template_exact_universes.(template_sort_compare);
    template_sort_leq := template_exact_universes.(template_sort_leq);
    template_instance_compare := template_exact_universes.(template_instance_compare);
    template_retroknowledge := template_exact_universes.(template_retroknowledge);
    template_quot_names := [dh_name "Quot.lift";dh_name "Quot.ind"] |}.
```

New:

```coq
Definition focused_quot_universes : template_universe_comparison :=
 {| template_sort_compare := template_exact_universes.(template_sort_compare);
    template_sort_leq := template_exact_universes.(template_sort_leq);
    template_instance_compare := template_exact_universes.(template_instance_compare);
    template_instance_mask := fun _ => None;
    template_retroknowledge := template_exact_universes.(template_retroknowledge);
    template_quot_names := [dh_name "Quot.lift";dh_name "Quot.ind"] |}.
```

`constant_spine_unlifted` (TemplateConversionDeltaFreeQuotSoundness.v). Old:

```coq
Lemma constant_spine_unlifted Γ t T name instance raw_arguments
 (typed : typing Σ Γ t T) (unlifted : strip_up t = t)
 (erased : trans t = Ast.tApp (Ast.tConst name instance) raw_arguments) :
 ∑ arguments, t = mkApps (tConst name instance) arguments ×
   map (fun a => trans a.(aa_arg)) arguments = raw_arguments.
```

New:

```coq
Lemma constant_spine_unlifted Γ t T name instance raw_arguments
 (typed : typing Σ Γ t T) (unlifted : strip_up t = t)
 (plain : UntypedSpineNormal.spine_plain t)
 (erased : trans t = Ast.tApp (Ast.tConst name instance) raw_arguments) :
 ∑ arguments, t = mkApps (tConst name instance) arguments ×
   map (fun a => trans a.(aa_arg)) arguments = raw_arguments.
```

`ordinary_spine_origin` (TemplateConversionDeltaFreeSoundness.v). Old:

```coq
Lemma ordinary_spine_origin Γ source A raw_head raw_arguments
 (typed : typing Σ Γ source A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (ordinary : TemplateConversionSpine.template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 ∑ head arguments,
   (source = mkApps head arguments) *
   ((trans head = raw_head) *
     (map (fun a => trans a.(aa_arg)) arguments = raw_arguments)).
```

New:

```coq
Lemma ordinary_spine_origin Γ source A raw_head raw_arguments
 (typed : typing Σ Γ source A)
 (unlifted : match source with tUp _ _ _ => False | _ => True end)
 (head_unraised : match (decompose_app source).1 with
                  | tUpA _ _ _ => False | _ => True end)
 (ordinary : TemplateConversionSpine.template_global_head raw_head = false)
 (decomposed : AstUtils.decompose_app (trans source) = (raw_head,raw_arguments)) :
 ∑ head arguments,
   (source = mkApps head arguments) *
   ((trans head = raw_head) *
     (map (fun a => trans a.(aa_arg)) arguments = raw_arguments)).
```

`arguments_only_ready` (TemplateConversionLazyHeadArguments.v). Old:

```coq
Theorem arguments_only_ready Γ t u(ready:lazy_delta_domain(Σ:=Σ)Γ t u):
 exists answer,TemplateLazyHead.arguments_only declarations universes argument_compare Γ t u↦answer.
```

New:

```coq
Theorem arguments_only_ready Γ t u(ready:lazy_delta_domain (Σ:=Σ) (related:=lazy_delta_base_types Σ)Γ t u):
 exists answer,TemplateLazyHead.arguments_only declarations universes argument_compare Γ t u↦answer.
```

`probe_ready` (TemplateConversionLazyHeadArguments.v). Old:

```coq
Theorem probe_ready state t u(ready:lazy_delta_domain(Σ:=Σ)(fst state)t u):
 exists answer,TemplateLazyDelta.compare reference(TemplateLazyDeltaBackend.same_constant universes)head argument
   t state u↦answer.
```

New:

```coq
Theorem probe_ready state t u(ready:lazy_delta_domain (Σ:=Σ) (related:=lazy_delta_base_types Σ)(fst state)t u):
 exists answer,TemplateLazyDelta.compare reference(TemplateLazyDeltaBackend.same_constant universes)head argument
   t state u↦answer.
```

`domain` (TemplateConversionLazyHeadDomain.v). Old:

```coq
Inductive domain(Γraw:Ast.Env.context)(left right:Ast.term):Prop:=
| domain_intro Γ t u A B:
 Γraw=trans_local Γ->left=trans t->right=trans u->typing Σ Γ t A->typing Σ Γ u B->
 is_relevant typing Σ Γ A->is_relevant typing Σ Γ B->comparable_types(Σ:=Σ)Γ A B->domain Γraw left right.
```

New:

```coq
Inductive domain(Γraw:Ast.Env.context)(left right:Ast.term):Prop:=
| domain_intro Γ t u A B:
 Γraw=trans_local Γ->left=trans t->right=trans u->typing Σ Γ t A->typing Σ Γ u B->
 is_relevant typing Σ Γ A->is_relevant typing Σ Γ B->lazy_delta_base_types Σ Γ A B->domain Γraw left right.
```

`domain_arguments` (TemplateConversionLazyHeadDomain.v). Old:

```coq
Lemma domain_arguments Γ t u:domain Γ t u->lazy_delta_domain(Σ:=Σ)Γ t u.
```

New:

```coq
Lemma domain_arguments Γ t u:domain Γ t u->lazy_delta_domain (Σ:=Σ) (related:=lazy_delta_base_types Σ)Γ t u.
```

`domain_initial` (TemplateConversionLazyHeadDomain.v). Old:

```coq
Lemma domain_initial Γ t u A B:
 typing Σ Γ t A->typing Σ Γ u B->is_relevant typing Σ Γ A->is_relevant typing Σ Γ B->
 comparable_types(Σ:=Σ)Γ A B->domain(trans_local Γ)(trans t)(trans u).
```

New:

```coq
Lemma domain_initial Γ t u A B:
 typing Σ Γ t A->typing Σ Γ u B->is_relevant typing Σ Γ A->is_relevant typing Σ Γ B->
 lazy_delta_base_types Σ Γ A B->domain(trans_local Γ)(trans t)(trans u).
```

`comparison` (TemplateConversionLazyHeadSoundness.v). Old:

```coq
Definition comparison Γraw left right:=
 forall Γ t u,Γraw=trans_local Γ->left=trans t->right=trans u->
 forall A B,typing Σ Γ t A->typing Σ Γ u B->
 is_relevant typing Σ Γ A->is_relevant typing Σ Γ B->comparable_types(Σ:=Σ)Γ A B->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
```

New:

```coq
Definition comparison Γraw left right:=
 forall Γ t u,Γraw=trans_local Γ->left=trans t->right=trans u->
 forall A B,typing Σ Γ t A->typing Σ Γ u B->
 is_relevant typing Σ Γ A->is_relevant typing Σ Γ B->
 forall related:comparable_types(Σ:=Σ)Γ A B,
 comparable_join(Σ:=Σ)Γ t u A B related.
```

`run_sound` (TemplateConversionLazyHeadSoundness.v). Old:

```coq
Theorem run_sound Γ t u A B
 (left:typing Σ Γ t A)(right:typing Σ Γ u B)
 (relevantL:is_relevant typing Σ Γ A)(relevantR:is_relevant typing Σ Γ B)
 (comparable:comparable_types(Σ:=Σ)Γ A B):
 @TemplateLazyHead.run declarations universes backend argument_compare(trans_local Γ)(trans t)(trans u)↦Some true->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
```

New:

```coq
Theorem run_sound Γ t u A B
 (left:typing Σ Γ t A)(right:typing Σ Γ u B)
 (relevantL:is_relevant typing Σ Γ A)(relevantR:is_relevant typing Σ Γ B)
 (comparable:comparable_types(Σ:=Σ)Γ A B):
 @TemplateLazyHead.run declarations universes backend argument_compare(trans_local Γ)(trans t)(trans u)↦Some true->
 comparable_join(Σ:=Σ)Γ t u A B comparable.
```

`direct_check` (TemplateDirectCheck.v). Old:

```coq
Definition direct_check declarations universes
    `{backend : template_split_backend declarations universes} Γ
    (inferred : partial (option T.term)) A : partial (option unit) :=
  let* B := inferred in
  let* plan := TemplateConversionCumul.template_backend_cumul declarations universes Γ B A in
  p_ret (match plan with Some _ => Some tt | None => None end).
```

New:

```coq
Definition direct_check declarations universes
    `{backend : template_split_backend declarations universes} Γ
    (inferred : partial (option T.term)) A : partial (option unit) :=
  let* B := inferred in
  let* plan := direct_backend_cumul declarations universes Γ B A in
  p_ret (match plan with Some _ => Some tt | None => None end).
```

`completeness_from_neutral` (UntypedRecordCompleteness.v). Old:

```coq
Definition completeness_from_neutral (no : untyped_neutral_case_obligations) :
 untyped_completeness_obligations (Σ := Σ) (declarations := declarations) :=
 {| obligation_values := fun Γ t u A A' s s' n nA certL earlier left right sorted sorted' comparable =>
      values_complete wfΣ hInj hHeads hNorm hComparison translated
        (head_step_complete wfΣ hInj hHeads hNorm hComparison translated (head_cases_from_neutral no))
        Γ t u A A' s s' n nA certL earlier left right sorted sorted' comparable |}.
```

New:

```coq
Definition completeness_from_neutral (no : untyped_neutral_case_obligations) :
 untyped_completeness_obligations (Σ := Σ) (declarations := declarations) :=
 {| obligation_values := fun Γ t u A A' s s' n nA certL earlier left right sorted sorted' comparable =>
      values_complete wfΣ hInj hHeads hNorm hComparison translated
        (head_step_complete wfΣ hInj hNorm hComparison translated (head_cases_from_neutral no))
        Γ t u A A' s s' n nA certL earlier left right sorted sorted' comparable |}.
```

`recursive_probe_with_defined` (UntypedRecursiveCompleteness.v). Old:

```coq
Lemma recursive_probe_with_defined Γ t u A B s r
 (left:typing Σ Γ t A)(right:typing Σ Γ u B)
 (sortedL:typing Σ Γ A(tSort s))(sortedR:typing Σ Γ B(tSort r))
 (related:comparable_types(Σ:=Σ)Γ A B):
 exists observed,UntypedRecursive.probe_with declarations universes argument_compare(trans_local Γ)(trans t)(trans u)↦observed.
```

New:

```coq
Lemma recursive_probe_with_defined Γ t u A B s r
 (left:typing Σ Γ t A)(right:typing Σ Γ u B)
 (sortedL:typing Σ Γ A(tSort s))(sortedR:typing Σ Γ B(tSort r))
 (related:lazy_delta_base_types Σ Γ A B):
 exists observed,UntypedRecursive.probe_with declarations universes argument_compare(trans_local Γ)(trans t)(trans u)↦observed.
```

`recursive_values_complete_with` (UntypedRecursiveCompleteness.v). Old:

```coq
Lemma recursive_values_complete_with Γ t u A B s r
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
 (related : comparable_types (Σ:=Σ) Γ A B) :
 exists answer,
  untyped_recursive_conversion_with declarations universes argument_compare
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true -> TemplateConversionJoin.template_erased_join Σ Γ Γ t u) /\
  (untyped_related (Σ:=Σ) Γ t u -> answer=true).
```

New:

```coq
Lemma recursive_values_complete_with Γ t u A B s r
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
 (related : lazy_delta_base_types Σ Γ A B) :
 exists answer,
  untyped_recursive_conversion_with declarations universes argument_compare
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
  (answer=true -> untyped_convertible (Σ:=Σ) Γ t u) /\
  (untyped_related (Σ:=Σ) Γ t u -> answer=true).
```

`structural_lambda_domain` (UntypedStructuralArguments.v). Old:

```coq
Lemma structural_lambda_domain Γ na A b nb A' b' :
  lazy_delta_domain (Σ := Σ) Γ (Ast.tLambda na A b) (Ast.tLambda nb A' b') ->
  lazy_delta_domain (Σ := Σ) (Ast.Env.vass na A :: Γ) b b'.
```

New:

```coq
Lemma structural_lambda_domain Γ na A b nb A' b' :
  lazy_delta_domain (Σ := Σ) (related := lazy_delta_base_types Σ)
    Γ (Ast.tLambda na A b) (Ast.tLambda nb A' b') ->
  lazy_delta_domain (Σ := Σ) (related := lazy_delta_base_types Σ)
    (Ast.Env.vass na A :: Γ) b b'.
```

Reason for the statement changes of 166.2 (the commit message states the
intent: keep the cumulative masks and arity lifts while using the generic
recursive, structural argument first engine). The soundness conclusions of the
lazy head layer become `comparable_join`, defined by cases on the
`comparable_types` evidence: `template_erased_join` in the first case, a
`Chain` in the second and `arity_body` in the arity case, so a comparison of
two arities (which the movable cases produce) is no longer forced into a
template join; `recursive_values_complete_with` concludes
`untyped_convertible` (`comparable_join` at every typing) for the same reason.
The focus context gains `arity_lift_context` so that a focus may pass under an
arity lift. The spine lemmas gain the premises `plain` and `head_unraised`, which exclude
a lifted head in a spine; the commit does not state why, and the likely reason,
that of note 99 (an arity lift inside a spine changes the type of the
application), was not checked here.
Added only: `converted_base_related`, `structural_comparable_product_base`,
`arity_not_neutral`, `quot_typed_spine_plain`, `under_iota_values_typed`,
`application_dispatch_plain`, `application_source_plain`, `decompose_app_head`,
`result_strip_lifts`, `comparison_prefix`.

#### 166.3 Pipeline tests of the cumulative blocks

`test_environments` (pipeline/Inputs.v) gains four entries run by
`checker.exe` through `make -C pipeline test`: `cumulative_list` (`list nat`
at the level of a template definition, used where `list@{Set} nat` is
expected), `cumulative_eq` (`cumulative_refl bool true : true = true`, `eq` at
two instances), `cumulative_block` (a two-constructor template block at two
unrelated levels with a common lower level), all ACCEPT, and
`cumulative_invariant` (the same comparison at a block whose level occurs in a
constructor argument, so its variance is `Invariant`), REJECT.

## 166. Opacity flag on constants

Constants carry a new field `cst_opaque : bool` (Template and PCUIC
`constant_body`, shared through `common/Environment.v`). It records that the
constant is opaque in the source: a Rocq `Qed` constant (an `OpaqueDef` whose
proof the exporter read), a Lean `theorem` or a Lean `opaque` declaration. Lean
irreducible definitions keep it false, so it is not derived from the
reducibility hints; the Lean front end gains `xc_opaque` for `opaque`
declarations, and a constant is opaque when `xc_theorem || xc_opaque`.

Decisions to review:
- The field changes neither typing nor conversion: no rule reads it. It only
  defines `sealable_constant` (opaque, no quotient constant, with a body), the
  predicate a later step may use to store checked opaque constants without
  their body. No body is dropped yet; that step (and what to do on a
  retroknowledge change) is still open.
- Export format: optional key `"opaque"`, default false. Old exports stay valid
  and mark nothing opaque.
- Round trips: `constant_equiv` (`ExportJsonEnv`, `TemplateErase`) now compares
  the field, so the Rocq (R2) read-back and (R4) erasure clauses are
  strengthened: the read-back keeps opacity. The Rocq plugin quotes an opaque
  constant entry with `definition_entry_opaque = true`, so it is read back as
  `Qed`. The Lean (R2) statement is unchanged: Lean read-back already turns
  theorems into definitions in its normal form (`xc_theorem := false`), and
  the Lean normal form has `xc_opaque = false` (new conjunct of `decl_ok`).
- `r_constant` gains an `opaque` argument; `LOpaque` passes true.

## 167. Sealed Lean verdict: opaque bodies are not kept after checking

Decision (user, 2026-11-30): in the no-OUTPUT Lean incremental mode, a
sealable constant (`sealable_constant`: `cst_opaque`, not a quotient constant,
has a body) is checked with its body in the current prefix, then stored as an
axiom (`cst_body := None`). Every later declaration, in the translator and in
the kernel, sees the axiom. Motivation: theorem bodies were most of the
per-declaration memory floor (3.2 Mw per 1k declarations with bodies, 2.2 Mw
without, measured on a 100k-declaration CSLib prefix).

- When: only once the Lean retroknowledge is complete (`sealing_enabled`:
  `Quot`, `Quot.mk` and `Eq` registered). The Lean retroknowledge only grows
  and has no other entries, so after sealing starts it never changes, and the
  re-check from scratch on a retroknowledge change is only reachable while
  raw declarations are still kept. If it were reached after sealing, the step
  fails closed (`p_ret None`). Earlier theorems (205 on CSLib, before the
  quotient package at line 26548 of the export) keep their bodies.
- Where: the checked prefix (`TemplateIncrementalSealedKernel`), the prefix's
  raw list (kept only while sealing is disabled; afterwards only a Prop
  witness), and the translator state (`st_decls` new output and
  `st_globals`, `seal_istate`). The parse tables still hold the Lean
  expressions (a small share, measured).
- Statements whose meaning changes:
  - `Driver.incremental_verdict` runs `incremental_lean_sealed_verdict` for
    Lean inputs.
  - `Driver.incremental_verdict_reference` gains the hypothesis
    `detect_dialect s <> Some DLean`; for Rocq and other inputs it is the same
    iff as before.
- New statements:
  - `Driver.incremental_verdict_lean_sound` and
    `incremental_lean_sealed_verdict_checked`: an accepted Lean verdict gives
    `raw` and `stored` with `run_template_sealed_kernel_environment sprop raw
    ↦ Some stored`, `kernel_checked stored`, and an environment
    `checked_full` with the bodies, `kernel_checked checked_full`, same
    universes, retroknowledge and declaration names as `stored`. Assumption:
    `GuardBodyStable` (adding bodies to bodiless constants preserves the
    guard), discharged for the structural guard by
    `structural_guard_body_stable`
    (`incremental_lean_sealed_verdict_structural`).
  - `run_template_sealed_kernel_environment_sound`, `_full_sound` and
    `_complete` (`TemplateSealedKernel`). Completeness is stated for
    environments already in stored form (`sealed_env`), not for the
    environment with bodies.
- Unchanged: the OUTPUT path (`incremental_main`,
  `incremental_lean_main_reference`, `incremental_lean_main_checked`), the
  streamed path, Rocq, and every round-trip theorem.
- Not proved: that `raw` is the translation of the Lean source (the previous
  verdict corollary did not relate it either), and completeness against the
  environment with bodies: a later declaration that needs a sealed body
  unfolded is rejected (none on the measured CSLib prefixes).

## 168. String literal node

A Lean string literal is a PCUIC node `tStr names payload expansion` and a
Template node `tStr names payload expansion`, replacing the elaboration into
`String.ofList` cons lists with per-character helper constants.

- `names : string_names` (`common/StringLit.v`) records the registered String,
  Char and List inductives, the List universe instance, Nat, `String.ofList`
  and `Char.ofNat`. The payload is the list of code points (`list natlit`),
  not a byte string: `PrimString` carries axioms and the node must not.
- The PCUIC node stores its annotated expansion
  `String.ofList (List.cons Char (Char.ofNat c1) ... (List.nil Char))` as a
  subterm. The annotation sorts of the applications and the lifts of the
  declared types are not computable from the names (declarations may carry
  `tUp` lifts that Template erases), so the node carries them, as the
  annotated syntax requires of every variable a premise mentions.
- `type_Str`: `e : string_type n`, `string_registered Σ n` (the List
  instance of the names is universe closed, and String, List, Char and Nat
  each name a declared inductive block), `string_shape n p e` (the expansion is
  the expansion of the payload up to annotations and lifts), conclusion
  `tStr n p e : string_type n` where `string_type n = tInd String [] []`.
  Decided: the literal's TYPE is fixed (closed, universe free), so the
  substitution congruences (`PCUICSubstCongr`, `PCUICUnivInstanceCongr`) go
  through the expansions (literal, expansion, expansion, literal) without a
  type validity lemma. The expansion itself is not required closed: its
  annotations may mention local variables, which the checker cannot see
  (Template drops them), and substitutions map it like any subterm.
  Decided: the registration asks the four blocks to be declared inductives.
  String does not occur in the expansion and Nat does not occur in the
  expansion of the empty literal, so without it a typed literal could name
  an undeclared block, and "a name fresh for the environment never occurs in
  a typed term" (`typing_fresh_absence`) would fail. A block is registered
  when its mutual declaration is an inductive declaration with a body at the
  index (`registered_inductive`); the full checker tests it through the
  inductive signatures of the environment contract.
- The checkers. The core inference `template_direct_infer` has no case for a
  literal (it has none for inductives either); the full checker
  `template_direct_infer_terms` tests that the stored expansion is the
  expansion of the payload (`eqb_template_term x (string_expansion n p)`),
  that the List instance is universe closed and that the four blocks have
  signatures, checks the expansion against `String` and answers `String`.
  Soundness goes through `trans_string_shape_inv` (a Template expansion of the
  payload reads back as a shaped PCUIC expansion, `PCUICToTemplate.v`);
  completeness is the `type_Str` case of `direct_erasure_complete_env`.
  Decided: the conversion checker compares two literals by names, payload
  AND expansion (a conservative shortcut) and otherwise weak head reduces a
  literal to its expansion, as Lean's kernel does on demand.
- `conv_str_view`: a typed literal is convertible with its expansion.
  Deep normalization steps a literal to its expansion (`dn_str_literal`,
  `es_str_literal`), so the normalization assumption covers the node.
- Erasure: `ea (tStr n p e) = tStr n p (ea e)`. The Template node carries
  its expansion too, `trans (tStr n p e) = tStr n p (trans e)`, so the
  checker infers the expansion as a subterm; `trans_string_shape` gives
  `trans e = string_expansion n p` for a shaped expansion.
- Occurrence tests (`no_ind_occ`, `all_ind_occ`) on a literal read both the
  expansion and the names of the String, List, Char and Nat blocks, in PCUIC
  and Template alike, so that renaming a block the literal does not mention
  leaves its names alone.
  The plain occurrence test `noccur_plain` is `true` on a literal: it reads
  no annotation, and the computational skeleton of a shaped expansion is
  closed.
- Universe substitution maps the expansion and leaves the names unchanged
  (the List instance is universe closed by the rule).
- Statements changed (no weakening): `annotated_typing_boundary` is now
  proved by induction (statement unchanged). New: `inversion_tStr`,
  `string_literal_conversion` (`PCUICAlphaAdmissible`), head type `head_Str`.
- Injectivity of the node (two literals convertible only at equal payloads)
  is not proved and not used.
- Variance and relevance read the expansion: `irr_free` on a literal tests
  the List instance and the expansion (the set model's parametricity case
  needs the latter), and the untyped checker's `template_relevance` of a
  literal is the relevance of its expansion.
- Export. The Lean importer emits a string literal as the node, with names
  read from `String.ofList` and `Char.ofNat` (`string_literal_names`), the
  code points of the UTF-8 payload and the Template expansion; the per
  character constants (`LeanDirectStringScalars/Chars`) and the byte list
  certificate (`LeanDirectStringByteLists`) are gone, with
  `LeanStringBridge.v`, `LeanStringConstruct.v` and their tests. The JSON
  codec has a `strLit` record (names, payload, List instance and expansion),
  so `exportable` and `pcuic_supported` hold on a literal whose expansion
  is supported, and `typing_supported` keeps its statement.
  Decided: Lean readback (`lean_of_term`) declines a literal, so the
  readback theorems do not cover declarations containing one; readback
  through `String.ofList` is possible but not done.
- Open cleanups, no soundness role: name keyed scheduling heuristics still
  mention the deleted `LeanDirectString*` constants
  (`TemplateNativeData.v`, `TemplateNativeByteProbe.v`,
  `TemplateNatWorkerBackend.v`, `TemplateNatArithmeticEvaluator.v` and their
  tests). Lean's "two distinct literals are not convertible at once" is not
  implemented: distinct payloads are compared through their expansions.
- The set model reads a literal as its expansion (`interp (tStr _ _ e) =
  interp e`), so `type_Str` and `conv_str_view` are sound by the induction
  hypothesis. The kernel view normal form (`TemplateContract.norm_term`)
  recurses into the expansion (`TemplateErase.er_str`, `norm_str`), and the
  extracted pipeline hashes a literal by its payload and expansion.
- Measurement tests in `setmodel` record the new typing constructor
  (`NestedMvpElabTests`, `NestedMvpElabDTests`, `NestedMvpReannotTests`),
  with the previous values in comments.
- Decided: a literal denotes its expansion over the environment's own `String.ofList`,
  `Char.ofNat`, `List` and `Nat`, as in Lean's kernel. A forged helper therefore changes
  what a literal means but cannot make an ill-typed literal: the import tests that
  forged `Char.ofNatAux`, `UInt8.ofNat` or `String.ofList` now expect acceptance. The
  byte-list certificate tests are replaced by tampering with a checked `strLit` record
  (a changed or shortened payload no longer matches its carried expansion and is rejected).
  The nightly decision fixtures now locate the literal's user `LiteralLE.value` instead of
  the deleted generated literal constant.

## 169. Declaration index: bounded sharing cache and shared AVL heights

Decision: the declaration index keeps the same proved interface; two changes
reduce what stays live, one in Rocq and one in trusted glue.

- The declaration index map (`TemplateDeclarationIndexKey.Map`) is now
  `FMapAVL.IntMake SharedZ_as_Int DeclarationKey` instead of
  `FMapAVL.Make DeclarationKey` (which is `IntMake Z_as_Int`).
  `SharedZ_as_Int` is `Z_as_Int` except that `add n 1` goes through
  `shared_succ`, which returns closed literals for heights 1 to 64, so the
  extracted tree stores one shared height value instead of a freshly
  allocated binary integer per node. `shared_succ_spec` proves
  `shared_succ n = Z.add n 1`, and `i2z` is the identity, so every `Int`
  law holds exactly as for `Z_as_Int`.
- Trusted glue (not Rocq): `pipeline/declaration_index_cache.ml` keeps at
  most 16 recently shared indexes, each held through an ephemeron on its
  environment and only for top-level requests, instead of an ephemeron table
  keyed by every environment tail. `template_index_witness` shares the index
  of every tail, and every tail of a live environment is itself live, so the
  ephemeron keys never died and the index of every tail (each with its own
  fresh AVL path) stayed reachable. The glue is extracted for
  `template_share_index ds compute := compute tt`; it still either computes
  or returns a previously computed result of `compute` for the same
  (physically equal) list, as before. No new Extract Constant.
- Statements whose meaning changes: none.

## 170. Translator parse tables as a three-constructor trie

Decision: the translator parse tables (`rs_names`, `rs_levels`, `rs_exprs`
of `LeanTranslate.rstate`) are now `ParseTable.t`, a positive trie with
three constructors (`Leaf`, `Hole l r`, `Entry l x r`) in place of
`PositiveMap.t` (`Node l (option x) r`): an entry is one block of four words
instead of a node plus a `Some` box.

- New statements: `ParseTable.gempty`, `gleaf`, `gss`, `gso`, the same
  facts as their `PositiveMap` namesakes.
- Statements whose meaning changes: none. Lemmas of `LeanNormProps` that
  mention `PositiveMap.find` on these fields now mention `ParseTable.find`;
  they are the same statements over the new table type.
- Not done: dropping parse entries while streaming. Export ids are
  deduplicated globally, so any later line may reference any earlier
  expression; no streaming criterion can prune `rs_exprs` soundly.

## 171. Checked constants share the translated terms

Decision: `direct_global_declaration` stores
`direct_constant_view_shared` instead of `direct_constant_view`.
`direct_cast_view` rebuilds every node it walks, although on Lean exports it
changes only unsaturated inductive and constructor heads; the stored checked
environment therefore held a fresh copy of most bodies.
`direct_cast_view_delta` computes the same view but answers `None` for an
unchanged subterm, so the stored term reuses the raw subterms.

- New statements: `direct_cast_view_shared_eq`
  (`direct_cast_view_shared raw = direct_cast_view declarations valid_instance raw`)
  and `direct_constant_view_shared_eq`, with the list, branch and
  definition helpers `view_list_delta_spec`, `view_branches_delta_spec`,
  `view_defs_delta_spec`.
- Statements whose meaning changes: none. The completeness lemmas that name
  `direct_constant_view` in their conclusion
  (`TemplateDirectEnvCheckCompleteness`, `TemplateDirectKernelCompleteness`)
  `kernel_global_declaration_inv`, `nested_kernel_global_declaration_inv` and
  the constant cases of `TemplateDirectEnvCheck` and
  `TemplateDirectInductiveCorrectness` keep their statements; their proofs
  rewrite with `direct_constant_view_shared_eq`. The executable environment
  tests of `TemplateDirectDeclarationTests` unfold the new definitions too.
- Not proved: that the stored term is physically shared; extraction makes it
  so, since an unchanged subterm is returned as the raw value itself.

## 172. Translate once per shared subterm (sharing skeletons)

Decision: the translator memoizes the translation of shared export
subterms inside one constant field (`xc_type`, `xc_body`). Lean exports
are DAGs; walking them as trees repeated about 91% of the translate steps
on a 140k-declaration CSLib prefix (a proof of 6,853 DAG nodes is 18.5M
tree nodes).

- Deviation, parallel skeletons: `xexpr` and the `x*` records are spec
  types (LeanAdmissible, LeanEquiv, LeanNorm, LeanBack, LeanReadback), so
  they carry no ids. A separate `xsk` skeleton beside each expression
  carries fresh stamps: `sk_line` issues a new stamp (a `Pos.succ` counter,
  never an export id, since export ids may be redefined) for every `LExpr`
  line, MData lines reuse the child's skeleton. Skeletons reach the
  translator as a new section variable `sks : sktable` (constant name to
  type and body skeletons) of `step`, `step_ensure`, `step_nested`,
  `step_nested_ensure`, `mutual_step` and `build_constant`.
- Where the memo is active: only the sealed incremental runtime
  (`incremental_lean_sealed_verdict`) builds skeletons, through a new
  `observe : lline -> A -> A` argument of `LeanIncrementalStream.incremental_items`
  /`incremental_lean` that sees every non-declaration line (identity for the
  other users). The batch, stream and spec paths (`import_lean`,
  `resolved_import`, `incremental_lean_main`) pass the empty table, so they
  translate exactly as before. A missing or mismatched skeleton falls back to
  the unmemoized call, so the skeleton is never trusted.
- `tmemo` (LeanTranslate) is `step_translate` case by case with a table
  stamp -> (term, term skeleton); leaves and fallbacks are `translate` calls.
- Statements whose meaning changes: none.
  - `run_post` and `step_translate_ok`, `rwp_translate_annotated(_p)` are
    unchanged; `Section Run` gains `Variable sks` and
    `Hypothesis Hsks : forall c k, In (XDConst c) ds -> KernameMap.find (name_key (xc_name c)) sks = Some k -> csk_wf c k`
    (every skeleton is coherent: some stamp map `H` sends every stamp of it
    to the expression at that position). `sks_empty_wf` discharges it for the
    empty table, used by `TemplateLeanRoundtrip`.
  - Top-level statements that named `step (symbol_table ds)`
    (`import_lean_ok`, `import_lean_ok_retro`) now name
    `step (symbol_table ds) (KernameMap.empty _)`, which is the same function
    as before on every call (the empty table makes `build_constant` use
    `csk_none`, i.e. plain `translate`).
- New statements: `rwp_tmemo` (the memoized walk gives the `run_post`
  translate facts for the field, plus the memo invariant `TMinv`: every
  entry is the `tr` of the expression its stamp names, plain, with valid
  references, and its term skeleton is well formed), and
  `rwp_translate_annotated_sk_p`, used by `build_constant_ok`.
- Not proved: that the sealed runtime's skeletons satisfy `Hsks`; the
  sealed verdict's theorems are about kernel acceptance only, and the memo's
  answers are checked by the kernel like any translator output.

## 173. Annotate once per shared subterm and context stamp

Decision: `translate_annotated_sk` annotates the memoized translation with
`amemo`, which memoizes `annotate` on the pair (term stamp, context stamp).
The term stamps come from the term skeleton returned by `tmemo` (section
172); a context stamp names a local context in a runtime table `am_ctxs`.
A binder's context stamp is interned on (parent context stamp, stamp of the
binder type, annotated binder name), so two occurrences of the same
binder under the same context share the body's memo; let bodies and
binder types without a stamp get a fresh context stamp. If the next fresh
stamp is already in use, or a skeleton does not match the term, `amemo`
falls back to the plain `annotate` call.

- "The context stamp determines the context" is proved, not assumed:
  `rwp_amemo` requires `ParseTable.find cs (am_ctxs a) = Some ctx` at every
  call, and the invariant `AMinv` (its second half) says each interned
  stamp names exactly `vass n a0 :: ctx` with `a0` the memoized annotation of
  the binder type at the parent stamp. The first half of `AMinv` says each
  memo entry is an annotation (`annR`) of the term stored at its stamp.
- Statements whose meaning changes: none. `run_post (CAnnotate _ _ _)` and
  `rwp_translate_annotated_sk_p` are unchanged; the latter's proof now goes
  through `rwp_amemo`.
- Moved, unchanged: `rwp_mmap_rel`, `rwp_pure`, `annR`, `rwp_mmap_ann`,
  `f2_annR_erd`, `f2_annR_ann`, `rshb_var` now precede `build_constant_ok`
  in `LeanTranslateRun`, since `rwp_amemo` uses them.
- New statements: `rwp_amemo`, `rwp_am_list`, `rwp_am_body`, `rwp_am_ret`,
  `am_bind_ok`, `am_fresh_ok`, `AMinv_init`, `annR_prod`, `annR_lam`,
  `annR_let`, `annR_app`, `rwp_okbind`, `tsk_ind'`.

## 174. Opt-in Lean verdict checked by the locally nameless checker (`--ln`)

Decision: the incremental Lean verdict gets an opt-in variant, selected by
`checker.exe --incremental --ln`, whose per-declaration check is the
fuel-free locally nameless one
(`TemplateLNEnvironment.check_declaration_using encoded_worker`): untagged
constants go through `TemplateLNConstantCheck.check_encoded_view` (cached
conversion, no fuel, no reference fallback), every other declaration through
the direct reference walk `direct_global_declaration`, exactly as in
`TemplateLNEnvironment`. Translation, parsing, sealing of the translator
state and of the stored prefix are those of the sealed verdict; the existing
paths (`incremental_verdict`, `incremental_main`, `streamed_main`) are
unchanged.

Why not `TemplateLNEnvironment.check_environment_encoded_sound`: it needs
`direct_environment_resources guard check_ind`, whose field
`direct_env_inductive : direct_inductive_correct check_ind` includes
termination of the inductive worker. No such resources exist for the
pipeline's `nested_inductive` worker. The new per-declaration lemma instead
replays the LN constant argument (`check_encoded_view` soundness, as in
`check_encoded_declaration_sound`) for untagged constants and uses
`nested_kernel_declaration_sound` for the rest, so the assumptions are those
of the sealed verdict (`direct_kernel_environment_certificate`,
`GuardBodyStable`): no new trust.

New statements:
- `TemplateLNSealedKernel.ln_kernel_declaration_sound`: same hypotheses and
  conclusion as `nested_kernel_declaration_sound`, for `ln_declaration`.
- `ln_nested_sealed_declarations_sound`, `ln_nested_sealed_environment_sound`,
  `run_template_ln_sealed_kernel_environment_{uniform_sound,sound,full_sound}`:
  the `TemplateSealedKernel` statements for the LN walk.
- `ln_kernel_prefix`, `ln_extend`, `ln_kernel_reference`: the
  `TemplateIncrementalSealedKernel` prefix for the LN walk.
- `TemplateIncrementalLeanLN.incremental_lean_ln_verdict_checked` (and
  `_structural`): the statement of `incremental_lean_sealed_verdict_checked`
  with `run_template_ln_sealed_kernel_environment` in place of
  `run_template_sealed_kernel_environment`.
- `Driver.incremental_ln_verdict`, `incremental_ln_verdict_reference`
  (equal to `incremental_verdict` outside Lean) and
  `incremental_ln_verdict_lean_sound` (the statement of
  `incremental_verdict_lean_sound` for the LN run).

Statements whose meaning changes: none.

Not proved: agreement of the `--ln` and default verdicts (completeness of the
LN walk relative to the reference walk is not stated here).

## 175. Nat literal shortcut in the LN kernel conversion (`--ln`)

The LN checker's cumulativity runner (`TemplateLNKernelTyping.check`, through
the `cumulative` abbreviation) now uses
`TemplateLNNatShortcut.run_short_cumul arithmetic_oracle_fuel`: at each
comparison request whose sides are relevant and match `oracle_trigger`, it
first runs the Nat oracle (literal type checks, staged context validation,
guarded checks of both sides at the Nat or Bool family with an always-false
guard, oracle registration, then `oracle_eval` of both sides) and answers
`true` when both evaluate to the same raw term. In every other case (no
plan, a failed validation, different or missing values) it runs the
unchanged `kernel_step`. The shortcut never answers `false`.

Proved:
- `run_short_sound`, `run_short_cumul_sound` (soundness of the new runner,
  from `evaluator_sound`/`nat_rule_sound`, `shortcut_sound` and
  `comparable_join_conversions`).
- `run_short_cumul_of_cached`: on transparent unfolding, every answer of
  `run_cached_cumul` is an answer of `run_short_cumul` (a fired request has
  typed preimages from the validations, so the kernel answer there is
  `true` by `run_coupled_complete_from_certificates`; then a simulation by
  induction on `orec_graph`). The existing completeness statements
  therefore carry over.

Statement changes (only intermediate statements; option (a)):
- The oracle's registration and guarded checks are proved under
  `RetroknowledgeWellformed` and the iff validator specifications
  (`valid_sort s = true <-> wf_sort Σ s`,
  `valid_instance u i = true <-> consistent_instance_ext Σ u i`).
  In `TemplateLNKernelTyping`, section `Soundness`: `check_sound` gains
  `valid_sort valid_instance` and both iff specs; the one-directional specs of
  the soundness lemmas (`infer_at_sound`, `infer_sound`,
  `check_declaration_with_casts_sound`, ...) become iff; lemmas that did not
  take validators (`infer_let_sound`, `apply_argument(s)_sound`,
  `check_elements_sound`, `check_telescope_sound`,
  `check_recursive_bodies_sound`, `infer_recursive_sound`,
  `case_branches_sound`, `check_declaration_from_inference_sound`) gain them.
- Section `DeclarationAcceptance` gains `{retro}`; `check_accepts_from_raise`
  and the lemmas that reach it (`*_accepts_from_subterms` for array, spine,
  application, let, recursive, case, casts; `original_arguments_accept`,
  `infer_at_arguments_accept`, `check_elements_accepts`,
  `apply_argument(s)_accepts_from_raise`, `check_recursive_bodies_accepts`,
  `infer_case_branches_accept`, `infer_indexed_case_accepts_from_subterms`,
  `check_declaration_with_casts_accepts_from_inference`) gain the iff specs;
  helpers that only mention `check` gain the validator arguments.
- `inference_resources` gains `inference_retro`, `inference_sorts_valid`,
  `inference_instances_valid` (the converse directions).
- Discharged in `TemplateLNConstantCheck`: `check_encoded_view_sound` already
  had `retro` and the iff specs; `check_encoded_view_complete` fills the new
  fields from `direct_complete_settings` (`direct_complete_retro`, the iff
  `direct_complete_sorts`/`direct_complete_instances`). No statement of
  `TemplateLNConstantCheck`, `TemplateLNEnvironment`, `TemplateLNSealedKernel`
  or `Driver` changes.
- `TemplateLNConversionTests`: the observation tactics learn the new runner.

Statements whose meaning changes: none at top level.

Addendum (nomination and order of the Nat shortcut). Two changes to
`TemplateLNNatShortcut.v`, no statement changes. First, besides the
literal/work trigger of the reference oracle, a comparison is nominated when
one side is a heterogeneous arithmetic operation (`HAdd.hAdd`, `HMul.hMul`,
`HPow.hPow`, `HSub.hSub`, `HDiv.hDiv`, `HMod.hMod`, names matched up to their
exported `@` suffix) whose three carriers are `Nat` and the other side is
work-shaped, such as `UInt32.size =?= 2 ^ 32`: the reference compares such
applications before unfolding them. Second, `shortcut_check_with` now
registers the operations and evaluates both sides first, and runs the
context and side validations only when the evaluations agree (otherwise it
answers `Some false`, which falls back to the kernel). The validations are
only used by the agreement with `run_cached`; running them on a side the
evaluator does not settle could take longer than the kernel itself (O1.o2
stalled in the guarded check of a `BitVec.ofNatLT` proof term). Soundness
is unaffected; the totality and inversion lemmas were adapted. With both
changes `O1.o2` is accepted under `--ln` (37.0 s; it timed out before).

Addendum (the LN shortcut's round trip is proved, not checked).
`TemplateLNNatShortcut.v` no longer reads back the closed request
(`shortcut_roundtrip`, `shortcut_roundtrip_with` and `read_close_syntax`
are removed). Reading back a closed term fails to give the term only on the
unused free name zero, which closing sends out of scope; so reading back a
closed term that is scoped in its context gives the term itself
(`map_free_cancel_scoped`, `read_close_scoped`, and for contexts
`read_close_context_scoped`). The validated closed context is well formed
and the validated sides are typed in it, hence closed (`closed_wf_local`,
`subject_closed`, `nested_trans_closed`), and `shortcut_check_typed` now
derives the round trip from these facts. Restated lemma:
`shortcut_check_with_validated` loses its first conjunct
`shortcut_roundtrip locals lhs rhs = true` (the check it inverted is gone);
its only user, `shortcut_check_typed`, keeps its statement. No top-level
statement changes. On impl3's `balance!_eq_balanceₘ@0` the round trip was
most of the shortcut layer's cost (closing and reading back a 30-77 entry
context on every yes answer).

Addendum (syntactic sort and product fast paths in the LN typing front end).
`TemplateLNKernelTyping.v`: `infer_sort` and `apply_argument` no longer run
the exposure on a type that is already a sort, respectively a product
(`expose_sort`, `expose_product`); on impl3 99.95 percent of the exposure
runs started by `apply_argument` were on a syntactic product. No statement
changes. Soundness uses `expose_sort_sound` and `expose_product_sound`,
which have the statement of `C.expose_cached_relevant_sound` for the new
functions (reflexivity of typed conversion in the fast case). To review:
the completeness lemmas `infer_sort_accepts_from_raise` and
`apply_argument_accepts_from_raise`, in the section that assumes
`C.coupled_certified_head_progress`, keep their statements and their old
argument when the type is not syntactically a sort or product, and get a
new branch for the fast case. The new branches do not use the assumption:
they read the source shape back from the translation
(`template_trans_sort_inv`, `template_trans_product_inv`) and relate the
source type to its surface core by a chain of lifts (`surface_core_chain`).

Addendum (one instantiation per application spine in the LN typing front end).
`TemplateLNKernelTyping.v`: the ordinary case of `infer_spine` and
`infer_spine_hinted` calls `apply_spine` instead of `apply_arguments`.
`apply_spine` keeps the arguments already applied as a pending
instantiation of the remaining codomain and performs it only when the
codomain is not syntactically a product, or at the end of the spine
(`apply_argument` instantiated the codomain once per argument). The old
hinted copies `apply_argument_hinted` and `apply_arguments_hinted` are
removed; `apply_arguments` stays as the reference, and `infer_casts` still
uses it. No top-level statement changes; `infer_open_exact` and
`infer_exact` are unchanged. New file `TemplateLNSpineSubstitution.v`
(`subst_cons`: a parallel substitution splits off its head when the other
values are stable under it), and in `TemplateLNKernelSubstitution.v`
`read_stable` and `instantiate_cons` (read-back PCUIC terms are stable
values). To review: (1) the two spines are not equal as partial values,
only observationally: `apply_spine_reads` states that they return the same
results when every argument is a read-back PCUIC term. Soundness
(`apply_spine_sound`) does not go through it, because an argument is known
to be a read-back term only after its check passed
(`apply_argument_sound_strong`, the old proof returning the witness as
well). (2) Restated local lemma: `infer_read_application` was the equation
`infer_read (mkApps f [a]) = apply_argument ...` for any raw `f`, `a`; it
is now the implication from `apply_argument ... ↦ Some result` to
`infer_read (mkApps (trans f) [trans a]) ↦ Some result`, with the extra
hypothesis `depth + size = length (trans_local Γ)`. Its only user,
`infer_at_application_accepts_from_subterms`, keeps its statement.

## Addendum (2026-12-05): native table of positive comparison answers in the LN runner (NEW TRUST)

Approved by the user on 2026-12-05 ("go ahead with the native table").
`TemplateLNNatShortcut.v` gets two hooks, `comparison_recall` (`false` in
Rocq) and `comparison_record` (returns its answer in Rocq), used in the
unplanned comparison case of `hinted_kernel_step`, the request step of the
runner the `--ln` checker executes. No statement changes and
`run_short_sorted_cumul_hinted_exact` is still proved by reflexivity,
because in Rocq the hooks do nothing. `pipeline/SyntaxSharingExtract.v`
extracts them to `pipeline/ln_comparison_memo.ml` (two new
`Extract Constant`), a table per declaration scope that stores a key when
a completed comparison answered `Some true` and answers `true` for a
stored key. The shipped runner therefore differs from the proved one, and
two claims are trusted, neither a Rocq theorem: (1) a completed
`Some true` may be replayed for the same request (the claim already made
by `argument_memo.ml` for the reference checker); (2) NEW: the key holds
only the local declarations the two terms can mention (the outermost
`s - 1`, with `s` the larger cached summary; the whole context when a
summary is unknown), so the claim is that a positive answer does not
depend on the other declarations, including the fresh names the kernel
derives from the context length. Reason: without it `Real.lt._proof_1`
(Mathlib) does not finish under `--ln` (the same instance paths are
compared again at every binder depth); claim (1) alone replays 15% of its
comparisons and does not suffice. Check mode `ROCQ4ALL_WHNF_MEMO_CHECK`
recomputes every request and exits with code 4 when a stored key is not
answered `Some true` again. A proof of (2) would be a context-invariance
lemma about the algorithm of `TemplateLNKernelConversion.v`.

## 176. Proved staged carrier replaces the `Staged_prefix` extraction

Commit 3185c3939 realized `template_staged_declarations`, `stage_completed`,
`staged_completed_view`, `stage_arities`, `staged_lookup`, `staged_find` and
`staged_summary_of` by hand-written OCaml (`Environment_preparation_cache.Staged_prefix`),
plus a `sed` in `pipeline/Makefile` that renamed the list type in the
extracted signatures. These substitutions are removed. The same representation
is now the Rocq definition in `TemplateStaged.v`:

- `template_staged_declarations` is an inductive carrier:
  `staged_checked raw` (a checked prefix, kept as is) or
  `staged_push kn d tail` (one stage entry). Its meaning is the list
  `staged_entries ds : template_staged_entries` (the former list type), with
  `staged_checked raw` read as `stage_completed_reference raw`.
- `stage_completed := staged_checked` (no copy); `stage_arities` pushes the
  pending signature on it.
- `staged_lookup` is a Fixpoint on the carrier that queries the shared AVL
  index (`template_lookup`) of the checked prefix; `staged_lookup_exact`
  proves it equal to the list lookup `staged_lookup_entries (staged_entries ds)`.
  `staged_find := staged_lookup` (`staged_find_exact` still holds).
- `staged_completed_view` keeps the `template_equal_completed_view` pattern
  over the list reference; its witness returns the checked prefix itself
  (physically) and memoizes each pushed node through the
  `template_share_completed_view` hook (keyed by physical identity of the
  carrier node). `staged_completed_view_shared_exact` is unchanged.
- `staged_summary_of` is a Fixpoint on the carrier (memoized
  `template_summary_of` at the prefix, `template_summary_extend` on a completed
  push, skip on a pending push); `staged_summary_exact` proves it equal to the
  record of `staged_quots_of`/`staged_masks_of`.

Remaining extraction hooks for this area: only the thunk selector
`template_equal_completed_view` and the memo `template_share_completed_view`
(both justified by `staged_completed_view_shared_exact`). The former
`template_equal_completed`/`template_share_completed`/`stage_completed_witness`/
`stage_completed_shared_exact` disappear: staging a prefix is a constructor.
The `nested_rank => indexed_positivity_rank` substitution is untouched (it is
an Extract Constant onto a proved-equal Rocq definition,
`indexed_positivity_rank_exact`, and `prototype/fast-checker/build.sh` patches it by name).

Statement changes (intermediate only, no top-level change):
- `staged_declarations_translation ds raw` is now `All2 ... ds (staged_entries raw)`.
- `staged_translation_arities` concludes on `staged_push kn (template_pending ...) raw`
  instead of the list cons; `staged_summary_pending` (DeclarationIndexExtract)
  likewise uses `staged_push`.
- `staged_quots_of`, `staged_masks_of` are the `*_entries` list functions
  applied to `staged_entries`; their `_translated` lemmas keep their statements
  (new `*_entries_translated` helpers).
- `staged_completed_view_reference` takes `template_staged_entries`.
- `staged_exportable` (TemplateKernelViewExport) checks `staged_entries ds`.
- Tests build `staged_push kn (template_pending s) (stage_completed X)`.
No statement of `Driver` or of the checker soundness/completeness theorems changes.

## CSLib optimization proof handoff

Start with pointwise refinement of the optimized lift, substitution, and
closedness workers. The
[CSLib proof handoff](tools/benchmarks/cslib-compact-full/PROOF-HANDOFF.md)
gives the existing lemmas to reuse, the annotation and sort-family
refinements, the native replay obligations, and the new map and memo
invariants for translation indices and compact memos. It links the measured
code and the validation commands.

## Addendum 2026-12-07: closed-subtree shortcut in the trusted transform memo (NEW TRUST)

`pipeline/term_hash_helpers.ml.inc` (`cached_transform`, `cached_known_same`, `cached_known_closed`) and
`pipeline/cache_term_hashes.ml` (one extra argument in the generated call). The memo wrapper that the rewriter
installs around the extracted `Ast.lift`, `Ast.subst` and `Ast.closedn` now answers, before consulting its table,
from the cached syntax summary of the node: when the summary is a known cutoff `c` (neither noncanonical nor
unknown), `lift n k t` and `subst s k t` return `t` itself when `c <= k`, and `closedn k t` returns `c <= k`.
Trusted claim: the cached summary is the exact least closedness cutoff of a term with canonical application
spines, so these are the values the extracted functions compute. The same reading of the summary was already
trusted in `cached_supported`; this uses it in three more places and at every recursive call. Rocq counterparts
of the claims exist (`syntax_closed_lift`, `syntax_supported_subst` in `template/theories/TemplateSyntaxSharing.v`,
`syntax_summary_exact` in `TemplateSyntaxSummary.v`) but are not connected to this OCaml code. Checked by
`exact_sharing_tests.exe` against the untouched extraction. Measured on the full CSLib export with
`--template-first`: translation 1,595 s to 1,130 s in a scratch build of the benchmark version. Plan to remove
the trust: route the translator and checker callers through the proved `shared_lift` / `shared_subst` /
`syntax_closed` hooks at the Rocq level.

## Addendum 2026-12-07: the native table of positive comparison answers now also serves the sorted reference leaf

`safechecker/theories/template-typechecker/TemplateLNReferenceLeaves.v`: `arithmetic_leaf` consults
`comparison_recall` before running `arithmetic_leaf_reference` (the former body) and passes its answer through
`comparison_record`. Both hooks are the transparent ones of the 2026-12-05 addendum (`false` and the identity in
Rocq), so `arithmetic_leaf_total` and everything above it are proved for the Rocq definitions; no statement
changed. The trusted claims are the same two as in that addendum (replay of a completed `Some true`, and
independence from local declarations the terms cannot mention), now applied to the leaf comparison, which closes
the context and both terms and runs the reference comparator. Entries of the leaf are kept apart from those of
the runner by the key components fuel `0` and the constant closure `leaf_unfolds`. No new extraction directive.
Check mode (`ROCQ4ALL_WHNF_MEMO_CHECK=1`) recomputes instead of replaying and reports a mismatch.

## Addendum 2026-12-08: the reference-leaves policy carries the recursion guard (RESTATEMENTS, no new trust)

Since the sorted leaf of the LN checker runs the arithmetic backend of the reference checker, that backend needs the
checker's recursion guard: Lean recursors are translated to fixpoints and the arithmetic proposals type-check their
operands with the guard. With the constant-false guard used before, every such proposal failed silently and the leaf
fell back to unary arithmetic (`ByteArray.utf8DecodeChar?.assemble₃._proof_6` did not terminate in practice).
Changes of statements, all in intermediate lemmas and definitions:
- `TemplateLNReferenceLeaves.v`: constructor `reference_leaves` now takes the guard; `arithmetic_leaf` and
  `arithmetic_leaf_reference` take it; new `policy_valid mode` (True for `custom_unfolding`, guard soundness
  `direct_recursive_guard_spec` for `reference_leaves guard`); `cumulative_sound` gains the hypothesis
  `policy_valid mode`; `cumulative_complete` and `sorted_head` are stated under guard soundness.
- `TemplateLNKernelTyping.v`: Section Soundness gains `unfolds_valid : policy_valid unfolds`; Section
  DeclarationAcceptance gains `leaf_guard` and its soundness; record `inference_resources` gains the field
  `inference_guard_sound`, filled at its two construction sites from the existing setting
  `direct_complete_guard_sound`.
- `TemplateLNInductiveArities.v`: the surface-context section gains `unfolds_valid`.
The root theorems of `TemplateLNEnvironment.v` and `TemplateLNConstantCheck.v` are textually unchanged: they already
assumed guard soundness (`guard_sound`) and the complete settings already carried `direct_complete_guard_sound`.
The native comparison table key does not include the guard; one guard is used per run.
