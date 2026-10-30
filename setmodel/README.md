# A set model of the kernel: consistency

This subproject proves that the kernel of `pcuic/` is consistent, by
interpreting well-formed environments and typed terms in every model of an
intuitionistic set theory with universes. It depends on `pcuic/` and on the
structural guard in `safechecker/theories/GuardChecker/`, not on the checker. Build it
with `make setmodel` from the repository root (which builds `safechecker`
first); `make` (`make all`) builds it too.

## What is proved

The two review-surface files state the theorems as module types; the files
proving them implement those module types for every model of the set theory.

- [`theories/ConsistencySpec.v`](theories/ConsistencySpec.v), proved in
  `Consistency.v`. `ConsistencySig` (`Consistency`): for `wf_ext Σ`,
  `only_supported Σ` and `axiom_free Σ` (no constant without a body but the
  quotient constants), there is
  no closed term of type `forall P : SProp, P` (`sprop_consistency`, with
  `sprop_checker_flags`) nor of type `forall P : Prop, P` (`prop_consistency`,
  with `prop_checker_flags`), and no closed term inhabits a declared inductive
  type without constructors (`empty_inductive`, any flags).
- [`theories/CheckerConsistencySpec.v`](theories/CheckerConsistencySpec.v),
  proved in `CheckerConsistency.v`. `CheckerConsistencySig`
  (`CheckerConsistency`): the corollary for global environments, at the
  judgement a checker establishes (`wf Σ`). In a well-formed global
  environment satisfying the same side conditions, no declared constant has
  type `forall P : s, P` for a propositional sort `s`, whatever the
  annotations of the product (`wf_env_no_forall_P_P`), nor a declared
  inductive type without constructors as its type
  (`wf_env_no_empty_constant`).

Both are stated for typing at the recursor-shaped guard
`structural_guard_checker`
(`safechecker/theories/GuardChecker/PCUICStructuralGuard.v`), whose contract
`GuardCheckerCorrect` is proved
(`PCUICStructuralGuardCorrect.structural_guard_checker_correct`). The
statements have no premise about the guard.

Each theorem has three variants with axioms, stated after the axiom shapes:
`ConsistencyAxiomsSig`/`CheckerConsistencyAxiomsSig` (`ConsistencyAxioms`,
`CheckerConsistencyAxioms`; every model of `IZFU`, `safe_axioms`),
`ConsistencyEMSig`/`CheckerConsistencyEMSig` (every model of `IZFU_EM`,
`classical_safe_axioms`, adding excluded middle) and
`ConsistencyACSig`/`CheckerConsistencyACSig` (every model of `IZFU_AC`,
`choice_safe_axioms`, adding excluded middle and the axiom of choice).

### Nested inductives: semantic mutualization

The `nested-inductive-set-model` development follows the specialization encoding
of Lamiaux, Forster, Sozeau, and Tabareau, *Nested Inductive Types: Justified and
Usable Nested Inductive Types in Lean and Rocq*, §3.1
([DOI](https://doi.org/10.1145/3808322),
[author manuscript](https://hal.science/hal-05366368v2/document)).
It provides a semantic foundation and a concrete rose-tree model; the existing
PCUIC consistency theorem's supported fragment has **not** been extended yet.

For a main constructor operator `F` and a container constructor operator `G`,
the nested interpretation is

```
Container(X) = μ Y. G(X, Y)
Nested       = μ X. F(X, Container(X))
```

Specialization makes the container a second mutual component:

```
(Main, Specialized) = μ (X, Y). (F(X, Y), G(X, Y))
```

[`NestedFixedPoint.v`](theories/NestedFixedPoint.v) proves that
`Nested = Main` and `Container(Nested) = Specialized` pointwise, together with
simultaneous induction. Both operators must be monotone; this obligation is
explicit. The proof uses SProp-valued predicates and introduces no axioms.
Indices of both components are arbitrary fixed sets, so they can represent the
nonrecursive variables captured by a nesting parameter as well as ordinary
container indices. This does not permit indices whose types depend on the new
recursive family.

[`ModelNested.v`](theories/ModelNested.v) realizes the equivalence as equality of
indexed sets under a closed, universe-small mutual bound. Such a bound is the
interface to the existing mutual W-type construction; the module does not assume
that every syntactic nested declaration supplies one.
[`ModelNestedFamilies.v`](theories/ModelNestedFamilies.v) proves that the indexed
predicate representation agrees with the existing `ModelRecursive.lfp_fam`.

[`ModelNestedRose.v`](theories/ModelNestedRose.v) proves the paper's rose-tree/list
example concretely. For any label set `A ∈ 𝕍 n`, `rose_set_model` constructs tree
and list sets in **the same** `𝕍 n`. Their memberships agree with the nested and
mutual fixed points, and the list set is the ordinary semantic list construction
applied to the resulting tree set. List copies preserve the existing local
constructor tags and encoded argument tuples. `rose_induction` provides the
nested induction rule; the empty node and a node with two leaves are checked
examples. A small bound is constructed from finite pairing stages, using the
existing countable-union lemma factored into
[`ModelCountable.v`](theories/ModelCountable.v). `ModelW` reuses that lemma.
No excluded middle, choice, or additional set-theoretic assumption is introduced.

To extend PCUIC soundness, the remaining work is to build the specialization
translation on constructor views, retain captured nonrecursive variables as
indices, prove its typing/positivity and universe preservation, and relate the
translated constructors, cases, and recursive eliminators to the original
interpretation. The repository's comparison-based positivity criterion is not
assumed equivalent to the paper's structural criterion: a bridge is still
required, particularly for reduction-mediated and higher-order nesting.
`SupportedSpec.plain_decl`, `only_supported`, and the consistency theorem keep
their current restrictions until that connection is proved.

### The side conditions

These are syntactic and decidable: [`theories/SupportedDec.v`](theories/SupportedDec.v)
gives `only_supportedb`, `axiom_freeb`, `safe_axiomsb`, `classical_safe_axiomsb`
and `choice_safe_axiomsb` with reflection lemmas.

- `only_supported` ([`theories/SupportedSpec.v`](theories/SupportedSpec.v)):
  every inductive block is a `variant_decl` (no constructor mentions the
  block), a `prop_block` (all types propositions, possibly
  recursive, `Finite` allowed, large elimination of singletons allowed) or a
  `rel_block` (all types in `Type`, in any universes, recursive arguments of
  the form `forall Δ, I pars idx` with block-free, possibly non-uniform
  parameters, no later argument depending on a recursive one), and satisfies
  `plain_decl`: direct recursive positivity without reduction or nested containers
  (`plain_positivity`) and, for a
  strict proposition with non-propositional elimination, only proofs as
  fields (`sprop_elim_proofs`). The kernel accepts more: these two features
  are not covered by the model.
- `axiom_free`: no constant without a body, but the quotient constants
  (`cst_quot = Some _`). It implies `safe_axioms`.
- Quotients: the four quotient constants (`Quot`, `Quot.mk`, `Quot.lift`,
  `Quot.ind`) are not axioms; the model interprets them genuinely, without
  choice. For `r : α -> α -> Prop`, two elements of `α` are equivalent when
  no subset of `α` saturated for `r` separates them, the least equivalence
  containing `r` (`qeqv` in `ModelSets.v`). `Quot α r` denotes the set of the
  classes (`quotSet`, in the universe of `α` by replacement),
  `Quot.mk α r a` the class of `a`, `Quot.lift α r β f h q` the union of the
  image of `q` under `f`, and `Quot.ind` a proof. Each value is an
  abstraction over the binders of the constant's schema (`quot_val` in
  `ModelSound.v`), so it inhabits the schema (`quot_mem` in
  `ModelBlocks.v`): the equality `h` proves, read through `eq_elim` (the
  schema's `Eq` has `eq_shape`, `quot_eq_shaped` in `ModelAxioms.v`), makes
  `f` constant on the classes, so the union is `f a` on the class of `a`.
  The two quotient reductions hold (`cumul_quot_lift`, `cumul_quot_ind` in
  `model_sound`). The lift reduction relies on its premise that the stored
  codomain of the node `a` of `Quot.mk r a` is not propositional: the model
  reads annotations directly and would otherwise lose `a`.
- `safe_axioms`: every constant without a body has, read in the declarations
  before it, a type of one of the shapes of `safe_axiom_type`: proof
  irrelevance, UIP, `UIP_refl`, Streicher's K, propositional extensionality,
  functional extensionality, Lean's `Quot.sound` (`quot_sound_type`:
  `forall α r a b, r a b -> Quot.mk α r a = Quot.mk α r b`, its `Quot.mk`
  the quotient constant of kind `QuotMk` and its `Eq` of `eq_shape`; valid
  since `Quot.mk` denotes the class of its argument, `quot_sound_valid` in
  `ModelAxioms.v`), and an equality between two proofs of a proposition
  under propositional hypotheses (`sprop_eq_type`: `Eq` at a type in
  `SProp`, the shape of `Quot.sound` specialised to `α : SProp`;
  `sprop_eq_valid`) (and excluded middle for
  `classical_safe_axioms` and `choice_safe_axioms`; and, for
  `choice_safe_axioms`, the forms of the axiom of choice of
  `choice_axiom_type`: `choice_type`,
  `forall (A : Sort u), Nonempty A -> A`, which is Lean's `Classical.choice`
  at a universe in `Type` or at `SProp` and Rocq's
  `forall A : Type, inhabited A -> A`; `indefinite_description_type`,
  Rocq's `constructive_indefinite_description`
  (`forall A (P : A -> Prop), (exists x, P x) -> {x : A | P x}`); and
  `epsilon_type`, Rocq's `epsilon_statement`
  (`forall A (P : A -> Prop), inhabited A -> {x : A | (exists x, P x) -> P x}`)).
  The inductive types and constants these types mention (`eq`, `and`, `iff`,
  Lean's `Iff`, `or`, `False`, `not`, Lean's `Nonempty`, Rocq's `inhabited`,
  `ex`, `sig`) are recognised by the shape of their declarations, never by
  name.
- An axiom denotes the element a choice operator picks in its type: `∅`,
  the proof of every true proposition, for the propositions, and a choice
  function for the forms of choice, which needs global choice in the set
  theory.
  The model is built over a model `Z` of `IZFU` and a `ChoiceOp Z`
  (`SetTheory.v`, not review surface), provided by `NoChoice Z` (choosing
  `∅`) for `IZFU` and `IZFU_EM`, and by `ChoiceOf Z` for `IZFU_AC`.

Fixpoints over the supported inductive types are covered, including fixpoints
into `Type` over a recursive proposition with singleton elimination (the
recursion of `Acc_rect`; the guard reads non-uniform parameters as indices).

## Trust surface

- The set theory: the module type `IZFU` of
  [`theories/SetTheory.v`](theories/SetTheory.v) (IZF with an ω-sequence of
  Grothendieck universes, closed under W-types), resp. `IZFU_EM` (adds
  excluded middle on membership), resp. `IZFU_AC` (`IZFU_EM` with a global
  choice operator `ZFchoice` and `ZFchoice_spec`: every inhabited set
  contains its chosen element; it holds in `V_θ` for ZFC, whose choice
  function on `V_θ \ {∅}` interprets it). These are module types, not
  global axioms; the theorems are functors over them.
- The axioms of Rocq's primitive types (`PrimInt63`, `PrimFloat`,
  `PrimString` and their specifications), which the PCUIC syntax mentions.
- The definition of the guard, `structural_guard_checker` in
  `safechecker/theories/GuardChecker/PCUICStructuralGuard.v` (review surface), and the
  definitions the statements use: `wf_ext`/`wf`, `typing`, and the side
  conditions `only_supported` and `plain_decl` of `SupportedSpec.v` and
  `axiom_free` and `safe_axioms` of `ConsistencySpec.v`.

There is no `Admitted`, and no global `Axiom` or `Parameter` in this
subproject outside the module types.

### Reproducing the assumptions

[`theories/Assumptions.v`](theories/Assumptions.v), part of the build,
instantiates the axiom-free and safe-axioms theorems at an arbitrary model
`Z : IZFU`, and the classical and choice variants at `ZE : IZFU_EM` and
`ZA : IZFU_AC`. Compilation does not print their assumptions.

For an interactive audit, start Rocq with the project's load paths:

```sh
cd setmodel
rocq repl $(grep -- '^-R' _RocqProject | tr '\n' ' ')
```

Then inspect the desired theorem, for example:

```coq
From MetaRocq.SetModel Require Import Assumptions.
Print Assumptions C.sprop_consistency.
Print Assumptions K.wf_env_no_forall_P_P.
```

The corresponding modules are `CX`/`KX` for safe axioms, `CE`/`KE` for
excluded middle and `CA`/`KA` for choice. The expected assumptions are
only the model parameters and axioms (`Z.*`, `ZE.*`, `ZA.*`) and Rocq's
primitive-type axioms.

To inspect the guard results in the same session:

```coq
From MetaRocq.SafeChecker.GuardChecker Require Import
  PCUICStructuralGuardCorrect PCUICFixShapeSkeletonCheck.
Print Assumptions structural_guard_checker_correct.
Print Assumptions fix_obligations_skeleton.
Print Assumptions fix_guard_premises.
```

These guard results depend only on primitive-type axioms.

## File map

| File | Content |
|---|---|
| `SetLogic.v`, `ZFLibrary.v`, `ZFNat.v`, `ZFAcc.v` | Vendored ZF library (see below), as functors over `IZFU` |
| `SetTheory.v` | The module types `IZFU`, `IZFU_EM`, `IZFU_AC` (review surface); the choice operator `ChoiceOp` of the model, `NoChoice`, `ChoiceOf` |
| `ModelSets.v` | Set-theoretic constructions: graphs, dependent and impredicative products, pairs, lists |
| `ModelPCUICLemmas.v` | PCUIC lemmas the model uses; the global guard instances |
| `ModelInterp.v` | Interpretation of raw terms |
| `ModelQuot.v` | The arities of the values of the quotient constants (the values are `quot_val` in `ModelSound.v`) |
| `ModelTelescope.v`, `ModelCase.v` | Telescopes; the contexts of a match |
| `ModelInductive.v`, `ModelRecursive.v`, `ModelW.v`, `ModelRel.v`, `ModelRelBlock.v` | Inductive types: variants, least fixed points, smallness of recursive blocks in `Type` |
| `ModelFix.v`, `ModelFixOk.v`, `ModelFixSol.v`, `ModelFixType.v` | Fixpoints: well-founded recursion, the shapes the guard accepts, their unique solutions |
| `ModelAbsSyntax.v`, `ModelAbsSem.v`, `ModelAbsTyped.v` | Replacing recursive calls by induction hypotheses |
| `ModelSound.v` | Soundness of typing and conversion in the model |
| `ModelGlobal.v`, `ModelAxioms.v`, `ModelBlocks.v` | Global environments, axioms, and the model of a well-formed environment |
| `SupportedSpec.v` | The supported inductive types `only_supported` (review surface) |
| `ConsistencySpec.v`, `Consistency.v` | The consistency theorems and the admitted axioms (review surface) and their proofs |
| `CheckerConsistencySpec.v`, `CheckerConsistency.v` | The corollary for well-formed global environments (review surface) and its proof |
| `SupportedDec.v` | Decision procedures for the side conditions |
| `AccNExample.v`, `AxiomExamples.v` | Examples: an `Acc_rect`-style environment and the admitted axiom types satisfy the side conditions (they check the spec predicates, not `wf_ext`) |
| `Assumptions.v` | Instantiations for interactive assumption audits |

## Vendored ZF library

`SetLogic.v`, `ZFLibrary.v`, `ZFNat.v`, `ZFAcc.v` and the axioms restated in
`SetTheory.v` are taken from the formalisation accompanying Felicissimo, Leray,
Pujet, Tabareau, Tanter and Winterhalter, "Definitional Proof Irrelevance Made
Accessible" (LICS 2026), distributed under CC-BY-4.0. See [`NOTICE`](NOTICE)
for the source and the changes.

## Known limits

- Not covered: recursive mutual blocks mixing propositions and types in
  `Type`; nested containers, positivity up to reduction, and large elimination of strict
  propositions with data fields determined by indices (`plain_decl`);
  cofixpoints (the structural guard rejects them); primitive values (excluded by the
  empty-retroknowledge hypothesis); axioms outside `safe_axiom_type`, in
  particular Rocq's `eq_rect_eq` and `JMeq_eq`.
- Of the choice axioms of Rocq's standard library,
  `constructive_indefinite_description` (`IndefiniteDescription`,
  `ClassicalEpsilon`) and `epsilon_statement` (`Epsilon`) are covered;
  `constructive_definite_description` (`Description`, its premise
  `exists! x, P x` goes through the constant `unique`) and the propositional
  principles `relational_choice` (`RelationalChoice`) and
  `dependent_unique_choice` (`ClassicalUniqueChoice`) are not. All are true
  in a model of `IZFU_AC` (the last two and the definite description in
  every model of `IZFU`); only their shapes are missing.
- The choice examples of `AxiomExamples.v` follow the exporters' annotation
  rules; no exported environment with `Classical.choice` or the Rocq
  statements has been checked against the shapes.
- The theorems are about PCUIC typing at `structural_guard_checker`. The
  extracted checker runs at `accept_all_guard` (no guard condition), so its
  verdicts are not covered; a corollary for the checker's runs needs a
  structural Template guard coinciding with `structural_guard_checker` and is
  a follow-up.
- `funext_type` requires the types of `f` and `g` to carry equal annotations.
- `quot_sound_type` requires the two `Quot.mk` to be the same constant at the
  same universe instance; the annotations and the type argument of `Eq` are
  not matched.
