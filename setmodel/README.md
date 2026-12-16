# A set model of the kernel: consistency

This subproject proves that the kernel of `pcuic/` is consistent, by
interpreting well-formed environments and typed terms in every model of an
intuitionistic set theory with universes. It depends on `pcuic/` and on the
structural guard in `safechecker/theories/template-typechecker/GuardChecker/`, not on the checker. Build it
with `make setmodel` from the repository root (which builds `safechecker`
first); `make` (`make all`) builds it too.

The development has three layers, each a folder of `theories/`, and the
public statements sit in the root files of `theories/`:

| Layer | Folder | Content |
|---|---|---|
| Core | `theories/Core/` (18 files) | the set theory, the interpretation of CIC terms and the soundness of typing, abstract in every inductive type and fixpoint |
| Mutual | `theories/Mutual/` (44 files) and `theories/Mutual/Instance/` (5 files) | mutual inductive types and fixpoints, generic in the guard and the positivity criterion; the concrete guard, the production criterion and deciders in `Instance/` |
| Nested | `theories/Nested/` (75 files) and `theories/Nested/Pipeline/` (218 files) | the nested-to-mutual encoding and the consistency theorems for environments with nested blocks |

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
(`safechecker/theories/template-typechecker/GuardChecker/PCUICStructuralGuard.v`), whose contract
`GuardCheckerCorrect` is proved
(`PCUICStructuralGuardCorrect.structural_guard_checker_correct`). The
statements have no premise about the guard.

Each theorem has three variants with axioms, stated after the axiom shapes:
`ConsistencyAxiomsSig`/`CheckerConsistencyAxiomsSig` (`ConsistencyAxioms`,
`CheckerConsistencyAxioms`; every model of `IZFU`, `safe_axioms`),
`ConsistencyEMSig`/`CheckerConsistencyEMSig` (every model of `IZFU_EM`,
`classical_safe_axioms`, adding excluded middle) and
`ConsistencyACSig`/`CheckerConsistencyACSig` (every model of `IZFU_AC`,
## Layer 1: Core (CIC without inductive types)

`theories/Core/` interprets the terms and contexts of PCUIC in a model `Z` of
the set theory `IZFU` ([`Core/SetTheory.v`](theories/Core/SetTheory.v)) and
proves that typing is sound for that interpretation
([`Core/ModelSound.v`](theories/Core/ModelSound.v)). The soundness theorem
is abstract in the inductive types: it is stated for an arbitrary model `g`
of the environment (`genv`) and takes what it needs of `g` as three
boundary records, all in `Section Rec` of `ModelSound.v`:

```
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv).
```

- `const_interp`: the constants (and the quotient constants) have
  interpretations in `g` (fields `ci_const`, `ci_delta`, `ci_quot`,
  `ci_quot_ty`, `ci_quot_lift`).
- `ind_fix_interp`: every inductive type, its constructors, case analysis
  and projections, and every accepted block of fixpoints, has an
  interpretation; the premises of an accepted block of cofixpoints never
  hold (`ri_cofix`).
- `decl_facts`: syntactic facts that hold of every declaration the kernel
  accepts (`df_closed`, `df_single_ctors`, `df_irr_prop`, `df_proj_rec`,
  `df_uniq`, `df_free`).

The comment above these records in the source says: "No positivity
criterion and no concrete guard occur; [gc] is the abstract guard class
[typing] is parametrised by." The theorem is

```
Theorem model_sound_rec :
  genv_ok g -> const_interp -> decl_facts -> ind_fix_interp -> sound_par Σ g.
```

a repackaging of `model_sound_par`.

### The corollary without inductive types

[`Core/ModelNoInductives.v`](theories/Core/ModelNoInductives.v) instantiates
the boundary records for environments that declare no inductive type. "No
inductive type" is expressed through the positivity criterion: typing is
parametrised by a class `PositivityCriterion`
(`common/theories/EnvironmentTyping.v`), and Core uses the criterion that
rejects every block:

```
Definition no_positivity : PositivityCriterion := {| positive_inductive _ _ _ := False |}.
```

The theorem, in `Module ModelNoInductives (Import Z : IZFU)`, at an
arbitrary guard `gc` with `GuardCheckerCorrect`:

```
Theorem consistency_no_inductives (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext no_positivity cf gc Σ -> axiom_free Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
```

`axiom_free` is restated in this file (no constant without a body but the
quotient constants). The caveat on "no inductive type": the kernel condition
`on_inductive_positive` is

```
        on_inductive_positive : (arities_decl mdecl = mdecl) +
          positive_inductive Σ mind mdecl;
```

so a block equal to its arity-only view (`arities_decl`: no constructors,
no eliminations, no projections, `common/theories/Environment.v`) is
accepted without the criterion. Such blocks may occur in `Σ`; the model
interprets each as the empty set (`triv_ind_fix_interp`). Quotient constants
need a non-empty retroknowledge, which the first hypothesis excludes.
Nothing in `Core/` depends on `Mutual/` or `Nested/` (checked by
`design/r218/coredep.py.txt`, below).

## Layer 2: Mutual (mutual inductive types and fixpoints)

`theories/Mutual/` builds a model of every environment of mutual blocks in
the supported fragment and discharges the Core boundary records with it.

**Generic in the guard.** The layer is generic in the guard checker `gc`
(with `GuardCheckerCorrect`) and asks of it the class of
[`Mutual/GuardShape.v`](theories/Mutual/GuardShape.v):

```
Class GuardShape {gc : GuardChecker} : Prop := {
  gsh_obligations : forall (Σ : global_env_ext) mfix,
    guard_obligations Σ mfix = FixShape.fix_obligation_list Σ mfix ;
  gsh_cofix : forall (Σ : global_env_ext) Γ mfix, cofix_guard Σ Γ mfix -> False }.
```

What the model needs of the guard is the record `guard_sound` of
[`Mutual/ModelGlobal.v`](theories/Mutual/ModelGlobal.v):

```
Record guard_sound {cf : checker_flags} {gc : GuardChecker} : Type := {
  gs_fix : forall (Σ : global_env_ext) (g : genv), fix_blocks Σ g;
  gs_cofix : forall (Σ : global_env_ext) Γ mfix, cofix_guard Σ Γ mfix -> False }.
```

and `shape_guard_sound` (same file) builds it from any `GuardShape`.

**The environment model.** A model of an environment is a record of fields
over a `genv`, in `ModelGlobal.v`: `genv_fields Sp Σ g` (27 fields: the
interpretation of each declaration and its properties, with `Sp` a premise
on the valuation taken by the fields `gm_sub` and `gm_rec`) and `genv_model Sp Σ g`
(`genv_fields` plus `gm_ok : genv_ok g`). Two instances:

```
Definition env_model {cf : checker_flags} (Σ : global_env) : Type :=
  genv_fields (fun _ _ _ => True) Σ (genv_of Σ.(declarations)).
```

```
Definition realized_env_model {cf : checker_flags} (Σ : global_env) (g : genv) : Type :=
  genv_model (fun Σ φ v => satisfies v (global_ext_constraints (Σ, φ))) Σ g.
```

What the model needs of positivity is the statement `positivity_sound`
of [`Mutual/ModelBlocks.v`](theories/Mutual/ModelBlocks.v), the
counterpart of `guard_sound`: a supported block that the kernel accepts
(positivity is part of `on_inductive`) over an environment that has a
model gives a model of the extended environment. It is stated for any
generic model `genv_model Sp` whose `Sp` contains the constraints and is
stable under dropping declarations, so one statement serves both chains:
the ordinary one (`Sp` trivial, `genv_of`) and the realized one (`Sp` the
satisfaction of the constraints, any `genv`).

```
Definition positivity_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {gcc : GuardCheckerCorrect} : Type :=
  forall (Sp : global_env -> universes_decl -> valuation -> Prop),
    (forall Σ φ v, satisfies v (global_ext_constraints (Σ, φ)) -> Sp Σ φ v) ->
    (forall univs d rest retro φ v,
       Sp (mk_global_env univs (d :: rest) retro) φ v -> Sp (mk_global_env univs rest retro) φ v) ->
  forall (g : genv) univs retro kn mdecl rest,
    wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
    genv_model Sp (mk_global_env univs rest retro) g ->
    on_udecl univs mdecl.(ind_universes) ->
    on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
    supported_decl kn mdecl -> GMB.shape_decl (g:=g) univs retro kn mdecl rest ->
    genv_model Sp (mk_global_env univs ((kn, InductiveDecl mdecl) :: rest) retro) (block_step g kn mdecl).
```

`GMB.shape_decl` is `plain_positivity` or the semantic `GMB.nested_shape`
(both with `sprop_elim_proofs`); `plain_decl` gives it (`GMB.shape_of_plain`).
`env_model_wf_pos` (same file) takes `positivity_sound` as a hypothesis,
with the model-indexed `shape_env` in place of `only_supported`
(`shape_env_of_supported : only_supported -> shape_env`), and
`comparison_positivity_sound` proves it for every criterion with
`PositivityShape` (below); `env_model_wf_gen` is the instance. On the realized side,
`realized_cons_block_pos` of
[`Mutual/ModelGenericBlocks.v`](theories/Mutual/ModelGenericBlocks.v)
extends a `realized_env_model` by a block under the same hypothesis, and
`realized_cons_block` (statement unchanged) is its instance at
`comparison_positivity_sound`. The environment-level induction of the
realized chain is in the Nested layer, which calls `realized_cons_block`.

**Generic in the positivity criterion.** As for the guard, the layer is
generic in the positivity criterion `pc` of `wf` and `on_inductive` (with
`PositivityStable`, which `wf` needs), and asks of it the class of
[`Mutual/PositivityShape.v`](theories/Mutual/PositivityShape.v):

```
Class PositivityShape {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} : Type := {
  psh_ctor : forall Σ kn md i body j cd,
    on_inductive (lift_typing typing) Σ kn md ->
    nth_error md.(ind_bodies) i = Some body ->
    nth_error body.(ind_ctors) j = Some cd ->
    comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type) }.
```

It is used once in each chain, where the constructors of an accepted
block are read as positive telescopes (`postel_of_ctor`, in
`GMB.block_ok_of` and `GMRel.ro_hpos`). The production criterion
`pcuic_positivity_criterion` has the shape (`pcuic_positivity_shape`, from
`comparison_positivity_constructor`), so the public statements, which are at
that criterion, are unchanged.

`env_model_wf` (same file)
builds an `env_model` of every well-formed environment with empty
retroknowledge that is `only_supported` and satisfies `safe_axioms_decls`.
`realized_consistency`
([`Mutual/ModelRealizedEnv.v`](theories/Mutual/ModelRealizedEnv.v)) derives
consistency from any realized model:

```
Theorem realized_consistency {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (Σ : global_env_ext) g
 (modeled : realized_env_model Σ.1 g) na s t :
 wf_ext Σ -> Sort.is_propositional s = true ->
 Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
```

**What is assumed of positivity.** The statements are at the kernel's
criterion `pcuic_positivity_criterion` (inside `wf_ext`), and add
`only_supported` ([`Mutual/SupportedSpec.v`](theories/Mutual/SupportedSpec.v),
review surface): every inductive block is a variant, a block of
propositions or a block in `Type` with functional recursive arguments, and
satisfies `plain_decl` (direct recursive positivity, without reduction or
nested containers, and `sprop_elim_proofs`). The side conditions are listed
in detail below.

**The concrete instance.** `theories/Mutual/Instance/` holds what is not
generic: [`GuardInst.v`](theories/Mutual/Instance/GuardInst.v) makes the
structural guard and its correctness global instances and proves
`structural_guard_shape : GuardShape.GuardShape`;
[`PositivityInst.v`](theories/Mutual/Instance/PositivityInst.v) proves
`pcuic_positivity_shape` for `pcuic_positivity_criterion` and makes its
`PositivityStable` law a global instance;
[`SupportedDec.v`](theories/Mutual/Instance/SupportedDec.v) decides the side
conditions. No other `Mutual/` file depends on `Instance/` or `Nested/`
(checked by `design/r220/mutualdep.py.txt`, the check of `design/r221`,
which must stay at 0; with `PositivityShape.v` it covers 24 files, and no
`Mutual/` file outside `Instance/` names `pcuic_positivity_criterion`). The
root files `Consistency.v` and `CheckerConsistency.v` load `GuardInst` and
`PositivityInst` (the latter through
`Consistency`) and prove the theorems of
"What is proved" from `env_model_wf`.

## Layer 3: Nested (nested inductive types)

`theories/Nested/` extends the result to environments with nested blocks by
encoding each nested block as a mutual block. The compiler `mvp_compile`
([`Nested/NestedMvpCompile.v`](theories/Nested/NestedMvpCompile.v)) turns a
nested source block into a mutual target block: every source body becomes
an original body, and every distinct nested occurrence `tInd (C,i) u args`
gets one copy of every body of the container `C`, the occurrence becoming
a reference to the copy of body `i`. It does no reduction and no typing. The target is modelled by the
Mutual layer, and the original containers are read back at the completed
target. [`Nested/ModelNestedEnv.v`](theories/Nested/ModelNestedEnv.v)
defines the decidable check `mvp_env_okb` (every inductive block is plain,
or nested and accepted by the compiler's checks) and the model
`genv_checked`, and proves

```
Theorem nested_env_model {cf : checker_flags} univs retro decls :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked decls).
```

**Public theorems.** They are in
[`Nested/NestedEnvConsistency.v`](theories/Nested/NestedEnvConsistency.v).
`Module NestedEnvConsistencyCore (Import Z : IZFU) (Import C : ChoiceOp Z)`
contains one lemma, `only_supported_mvp_env` (`only_supported Σ ->
mvp_env_okb Σ.(declarations)`, so the nested theorems subsume the plain
ones), and 15 theorems:

- at the gate `mvp_env_okb`: `checked_model`, `checked_consistency_gen`,
  `checked_empty_inductive`, and at the criterion `uniform_positivity` of
  `NestedConsistency.v`: `checked_uniform_consistency_gen`,
  `checked_uniform_empty_inductive`;
- with a universe oracle (`mvp_orc`, `mvp_up_sound`, gate `mvp_env_okb_x`):
  `checked_model_x`, `checked_consistency_gen_x`, `checked_empty_inductive_x`;
- with a certified table of universe pairs (gate `mvp_env_okb_u`):
  `checked_consistency_gen_u`, `checked_empty_inductive_u`;
- with normalisation certificates `ncs` (gate `mvp_env_okb_n`):
  `checked_model_n`, `checked_consistency_gen_n`, `checked_empty_inductive_n`;
- with both (gate `mvp_env_okb_nu`): `checked_consistency_gen_nu`,
  `checked_empty_inductive_nu`.

For example:

```
Theorem checked_consistency_gen {cf : checker_flags} (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
```

`Module NestedEnvConsistency (Z : IZFU)` instantiates them at `NoChoice Z`
as `checked_sprop_consistency`, `checked_prop_consistency`,
`checked_empty_inductive` and their `_x`, `_u`, `_n`, `_nu` variants, plus
`checked_model_n`, and contains `Module Plain : ConsistencySig`, a second
proof of the root `ConsistencySig` through the nested model.
`design/r185/PA10.v.txt` prints the assumptions of the lemma and the 15
theorems; the expected output is `design/r185/PA10.out.txt`.

**The two folders.** `theories/Nested/` holds exactly the files in the
`Require` closure of the public entry points (the root `theories/*.v`,
`Nested/NestedEnvConsistency.v` and `Core/ModelNoInductives.v`); every
other Nested file is in `theories/Nested/Pipeline/` (logical path
`MetaRocq.SetModel.Nested.Pipeline.X`). The pipeline folder holds the
"born" pipeline (`NestedMvp*`, `ModelNestedBorn*`, used by the tests and
the long tests on real environments) and older nested developments that
no public theorem uses. No file of `theories/Nested/` requires a Pipeline
file (checked by `design/r224/pipelinedep.py.txt`). The split and the
script computing it are archived in `design/r224/`.

**Acceptance of real environments (paused).** The long test
`long-test-typing` runs the gate on the environment ending in
`PCUICTyping.typing`. That environment is not accepted yet: the last
recorded native result (run 205) is
`gate {7,12,15,25} | cert {} nkeys=41`, i.e. four blocks still fail the
gate. Runs 206-210 studied routes to close them (semantic container route,
normalisation pre-pass, environment conversion) without changing the gate,
and runs 211-224 reorganised the development. No work on acceptance is in
progress; see [`NESTED_MODEL_HANDOFF.md`](NESTED_MODEL_HANDOFF.md) (the
"RESUME HERE" blocks of runs 205-210) for the state and the open decisions.

## Building and testing

From `setmodel/` (the environment needs the `template` plugin on
`OCAMLPATH`):

- `make` builds `theories/` (the files of `_RocqProject.in`).
- `make tests` builds `tests/` (the files of `_RocqTests.in`).
- `make long-test-cs` and `make long-test-typing` run the long tests of
  `tests-long/` (not part of the default build; the two together took about 34 minutes in earlier runs).
  Their rule does not track `theories/`: remove `tests-long/*.vo` to rerun
  them.
- `make check-cs-extracted` runs the extracted test of `tests-extracted/`.
- `python3 tools/check-build-coverage.py` (from the repository root) lists
  the `.v` files registered in no build file.

### Layer checks

From `setmodel/`, each prints a count that must be 0:

```sh
python3 design/r218/coredep.py.txt .     # Core files requiring Mutual/Nested
python3 design/r220/mutualdep.py.txt .   # Mutual files requiring Instance/Nested
python3 design/r224/pipelinedep.py.txt . # Nested files requiring Nested/Pipeline
```

### The side conditions

These are syntactic and decidable: [`theories/Mutual/Instance/SupportedDec.v`](theories/Mutual/Instance/SupportedDec.v)
gives `only_supportedb`, `axiom_freeb`, `safe_axiomsb`, `classical_safe_axiomsb`
and `choice_safe_axiomsb` with reflection lemmas.

- `only_supported` ([`theories/Mutual/SupportedSpec.v`](theories/Mutual/SupportedSpec.v)):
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
  The two quotient reductions hold (`conv_quot_lift`, `conv_quot_ind` in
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
  [`theories/Core/SetTheory.v`](theories/Core/SetTheory.v) (IZF with an ω-sequence of
  Grothendieck universes, closed under W-types), resp. `IZFU_EM` (adds
  excluded middle on membership), resp. `IZFU_AC` (`IZFU_EM` with a global
  choice operator `ZFchoice` and `ZFchoice_spec`: every inhabited set
  contains its chosen element; it holds in `V_θ` for ZFC, whose choice
  function on `V_θ \ {∅}` interprets it). These are module types, not
  global axioms; the theorems are functors over them.
- The axioms of Rocq's primitive types (`PrimInt63`, `PrimFloat`,
  `PrimString` and their specifications), which the PCUIC syntax mentions.
- The definition of the guard, `structural_guard_checker` in
  `safechecker/theories/template-typechecker/GuardChecker/PCUICStructuralGuard.v` (review surface), and the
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


The Core corollary and the Nested theorems are audited the same way:

```coq
From MetaRocq.SetModel Require Import SetTheory ModelNoInductives.
Declare Module Z : IZFU.
Module N := ModelNoInductives Z.
Print Assumptions N.consistency_no_inductives.
```

```coq
From MetaRocq.SetModel Require Import SetTheory NestedEnvConsistency.
Declare Module Z : IZFU.
Module ZC := NoChoice Z.
Module N := NestedEnvConsistencyCore Z ZC.
Print Assumptions N.checked_consistency_gen.
```

The expected outputs of the full lists are archived:
`design/r219/PA-no-inductives.out.txt` and `design/r185/PA10.out.txt`.

To inspect the guard results in the same session:

```coq
From MetaRocq.SafeChecker.GuardChecker Require Import
  PCUICStructuralGuardCorrect PCUICFixShapeSkeletonCheck.
Print Assumptions structural_guard_checker_correct.
Print Assumptions fix_obligations_skeleton.
Print Assumptions fix_guard_premises.
```

These guard results depend only on primitive-type axioms.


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
  executable Lean guard also checks constructor paths and list callbacks.
  Applying the model to every accepted Lean export still requires a general
  typing certificate covering those cases and the recursor rule view.
  Rocq self-checking uses a shape-only guard.
- `funext_type` requires the types of `f` and `g` to carry equal annotations.
- `quot_sound_type` requires the two `Quot.mk` to be the same constant at the
  same universe instance; the annotations and the type argument of `Eq` are
  not matched.

- These limits are those of the root theorems (`only_supported`). The
  Nested theorems cover nested containers for the blocks accepted by
  `mvp_env_okb`; acceptance of real environments with nested blocks is
  incomplete (see Layer 3).

The previous, historical version of this file (the development log of the
nested model) is in the git history, at commit `725b343d1`.
