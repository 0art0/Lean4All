# R216: the Core/Mutual boundary of ModelSound and ModelPCUICLemmas (documentation only)

Run 216, step 2, last item. Nothing here has been refactored: this file records what ties the
Core layer (`theories/Core/`) to the concrete structural guard, and what the record at the
Core/Mutual boundary would contain (R215 plan, Revision 1). Doing the refactoring is step 3 of the
plan, which has not been approved yet. Line numbers are at the run 216 tree (the files moved,
but their contents did not change).

## 1. What ties Core to the concrete guard and criterion

| Item | Where | How it ties Core to the concrete instance |
|---|---|---|
| global guard instance | `Core/ModelPCUICLemmas.v:12-13`: `#[global] Existing Instances PCUICStructuralGuard.structural_guard_checker PCUICStructuralGuardCorrect.structural_guard_checker_correct` | Every later `fix_guard`, `cofix_guard` and `guard_obligations` (PCUICGuard.v:12-19, `Class GuardChecker`) resolves to the structural guard. Every file that requires ModelPCUICLemmas (the whole of Core after it, and everything after that) is stated about this guard. It is a semantic coupling, not a cycle between files. |
| `cofix_guard_false` | `Core/ModelSound.v:197-199`, proved by `PCUICGuardCorrectProofs.structural_cofix_guard_false` | The structural guard refuses every cofixpoint. `model_sound` uses it for its `type_CoFix` case (:3381), in the conversion cases for cofixpoints (:3567), and again in Section Parametric (:4240). With a generic guard, these cases would need a hypothesis "accepted cofixpoints have an interpretation" (an `hcofix`, the counterpart of `hfix`). |
| `PabsT0` / `PabsT` / `PArgs` (G7) | `Core/ModelSound.v:689-733` (`AbsHyps`, `CallSyn`, `PabsT0` :710), carried by every case of `model_sound` (`ptyx_atom_tac`, lemmas `pabs_*` :2294-2345) | The induction hypothesis `PtyX` is strengthened by the replacement property for `FixShape.abstract` (pcuic/theories/PCUICFixObligation.v). That is the shape of the obligations the structural guard returns (`guard_obligations`). `fix_prems` (:2186) contains `TPX` for each obligation, and `hfix` is discharged in `Mutual/ModelGlobal.v:1112` with `fix_prems_obligations_real` (`Mutual/ModelFixSol.v:983`), which needs `PabsT0` of the obligation closures. So Core's induction already knows the obligation format of the concrete guard. Uses only syntax and interpretation (ModelAbsSyntax/ModelAbsSem), hence the plan's "ModelAbs* count as CORE". |
| `fix_prems` | `Core/ModelSound.v:2186-2193` | It mentions `fix_guard Σ Γ mfix`, `wf_fixpoint Σ mfix` and `guard_obligations Σ mfix`, at the global instance. |
| `ConsistencySpec` import | `Core/ModelSound.v:10-11` requires `ConsistencySpec` (root, layer T), which `Require Export`s `Mutual/Instance/SupportedSpec` | This is a Core -> T -> Mutual/Instance file dependency that the R215 plan does not list. See "Open questions" below. |

## 2. The existing section hypotheses (candidate fields of the boundary record)

`Section Sound` (`Core/ModelSound.v:635-4282`) is parametrised by `{cf} (Σ : global_env_ext) (g : genv) (hg : genv_ok g)` and:

* constants and quotients: `hconst` :639, `hdelta` :643, `hquot` :647, `hquot_ty` :650, `hquot_lift` :653;
* inductive types: `hind` :909, `hind_sub` :914, `hempty` :919, `hctor` :924, `hbranch` :928, `hclosed` :931,
  `hsmall` :933, `hsingle_ctors` :1292, `hsingle_args` :1297, `hirr_prop` :1780, `hproj_rec` :1996,
  `hfield_prop` :2001, `hvar` :3191;
* fixpoints: `hfix` :2195 (over `fix_prems` :2186): every block with the `type_Fix` premises and their soundness has a unique solution of `fix_sol`;
* environment: `huniq` :2673, `hfree` :2674 (`PrimitiveFree Σ`);
* Section Parametric (:3918-4270) adds `irr`, `own` and `hown : own_stmt Σ g irr own`.

Main results: `model_sound` :3257 (typing and conversion), and `model_sound_par`, used by
`Mutual/ModelGlobal.v:1013,2097`.

The record that already exists one layer up is `env_model` (`Mutual/ModelGlobal.v`, `Record env_model`), with fields
`em_wfm em_type em_body em_quot em_quot_ty em_quot_lift em_ind em_sub em_empty em_noctors em_ctor em_branch
em_closed em_udecl em_small em_single_ctors em_single_args em_irr em_proj_rec em_field_prop em_uniq em_prim_free
em_rec em_recarg em_idxcl em_cidx em_var`. It does **not** contain the fixpoint field: `hfix` is discharged
separately, inside ModelGlobal, from the concrete guard.

## 3. What the Core/Mutual boundary record would contain (Revision 1 reading)

"Every inductive (constructors, case, projections) and every accepted fixpoint has an interpretation":

* **inductive part**: the section hypotheses `hind, hind_sub, hempty, hctor, hbranch, hclosed, hsmall,
  hsingle_ctors, hsingle_args, hirr_prop, hproj_rec, hfield_prop, hvar` (and `huniq` if it is kept as an environment
  fact). That is `env_model` minus the constant/quotient fields, minus `em_rec`/`em_recarg`/`em_idxcl`/`em_cidx`
  (the induction principle, which only Mutual's fixpoint construction uses), and minus `em_wfm`/`em_udecl`/`em_prim_free`
  (environment invariants, which are not about inductives);
* **fixpoint part**: `hfix` as it is now, plus an `hcofix` that replaces `cofix_guard_false` once the guard is generic;
* **guard parameters**: the `GuardChecker` instance, and the obligation-shape fact that `PabsT0` encodes (G7). As long
  as `PabsT0` stays in the induction hypothesis, Core is parametric in the guard only for guards whose obligations are
  `FixShape.abstract` closures. A truly generic Core needs either `PabsT0` abstracted over an obligation-shape interface,
  or the replacement property moved into the `hfix` field (that is research; plan item G7).
* constants and quotients (`hconst … hquot_lift`) stay as they are: they are interpretations of the environment,
  not of inductives.

## 4. Checking the owner's claim: with a criterion rejecting every inductive, are accepted fixpoints and cofixpoints vacuous?

Answer: **yes for fixpoints, but not just because no inductive survives** — arity-only declarations do survive. Cofixpoints
are vacuous for a different reason. The steps:

1. `on_inductive` (common/theories/EnvironmentTyping.v:2336-2350) has the field
   `on_inductive_positive : (arities_decl mdecl = mdecl) + positive_inductive Σ mind mdecl`.
   If the criterion rejects everything (`positive_inductive _ _ _ -> False`), a well-formed environment can still contain
   any `InductiveDecl` with `arities_decl mdecl = mdecl`, that is, a block in the temporary "arities view". Such
   declarations are not excluded: the claim "no inductive is accepted" is false as stated.
2. `arities_body` (common/theories/Environment.v:1461-1470) sets `ind_kelim := None`, `ind_ctors := []` and
   `ind_projs := []`, so every body of such a block has no constructors, no projections and no eliminations.
3. `wf_fixpoint` (pcuic/theories/PCUICCumulativitySpec.v:718-732) requires
   `check_recursivity_kind lookup ind Finite` (:660-669). That needs
   `forallb (fun idecl => is_allowed_ind_elimination idecl.(ind_kelim) sSProp) mib.(ind_bodies)`, and
   `is_allowed_ind_elimination None _ = false` (common/theories/Universes.v:2183-2188). So for an arity block with at
   least one body, `wf_fixpoint` is false.
4. The remaining case is an arity block with **no bodies** (`ind_bodies = []`, which `forallb` accepts). There
   `wf_fixpoint` can be true, because `check_one_fix` (:696-716) only compares kernel names. But the recursive argument's
   type is then `tInd (mkInd mind i) u` applied to arguments, and it is typed in `fix_prems`
   (`All (on_def_type …) mfix`). Typing a `tInd` needs `declared_inductive`, i.e. `nth_error [] i = Some _`, which is
   impossible. So `fix_prems` is still empty, but the argument goes through an inversion of the typing of the
   definitions' types, not through `wf_fixpoint` alone. The trivial instance has to prove that inversion (one lemma).
5. Cofixpoints: in the current Core they are vacuous for any criterion, by `cofix_guard_false` (structural guard).
   With a generic guard, `wf_cofixpoint` (:747-759) needs `check_recursivity_kind lookup ind CoFinite`, and the same
   steps 3-4 apply.
6. For the inductive part of the record, the arity blocks still need an interpretation. It is easy: `ind_informative`
   (`Core/ModelSound.v:255`: constructors or eliminations) is false for them, so `hind`/`hind_sub` are vacuous;
   `hempty` asks for `g_ind` in its sort; and `hctor`/`hbranch` can be met with `g_ctor := ctor_sem`, since there are
   no constructors.

So the trivial instance (criterion = reject all) exists, but it is not a one-liner. It must handle the arity view
(items 4 and 6), and it inherits G7 until `PabsT0` is abstracted.

## Open questions

* `Core/ModelSound.v` requires `ConsistencySpec` (layer T), which re-exports `Mutual/Instance/SupportedSpec`. So
  Core depends on files of upper layers. Before step 3, find out which names ModelSound uses from ConsistencySpec/SupportedSpec,
  and whether they should move to Core.
* The `#[global]` guard instance in ModelPCUICLemmas: step 3 would turn it into a section/record parameter. The
  plan item D5/S9 says to do this last, because of the perf protection.

## Run 216: why S4, S5 and S6 were not done (all need more than Require/Import/section plumbing)

* **S4 (observation API -> Nested/ModelObservations)**: the API is not a contiguous block. It sits inside `Section Ind` of
  `Core/ModelInductive.v` (:240-411) and further down (:563-586, :678-749, the agreement lemmas), and
  `Mutual/ModelGlobal.v:902-931` uses it (`modeled_constructor_observation_small`, `…_lookup_small`, both over `env_model`). Its
  definitions live in the functor chain ModelInductive -> … -> ModelGlobal -> ModelRelBlock / ModelBlocks. It is used by 7 Nested
  files and 6 tests, which reach it through **two independent Include roots** (`ModelNestedTypedReduction` includes
  `ModelRelBlock`; `ModelNestedMutualRealization`/`ModelNestedChecking` includes `ModelBlocks`). A Nested module holding the API
  must include the chain (it uses `ind_sem`, `penv`, `genv`, …), so it can be inserted only as a chain link. There is no single
  link below both roots that is not a Mutual file, and a separate functor applied to `Z` would create a second, incompatible
  copy of the chain's records (`genv`, …). Doing it needs either a Mutual -> Nested layer violation, or re-rooting the Nested
  Include structure (that changes the Include lines of the roots and what is in scope for their clients), or a functor over a
  module type of the chain.
  `NestedUnaryObservations` stays in Core because `Core/ModelInductive.v` (Core) uses `unary_observation_view`.
* **S5 (ModelGlobal three-way split)**: the plan puts `Section Rec` and `env_model_cons` into Mutual/EnvModel and the guard part
  (:1003-1145, `fix_blocks`, `sound_in`, `kernel_fix_checks`, …) into Mutual/Instance/StructuralGuard. But the part after the
  guard (:1146-2332, including Section Rec :1291-1488 and `env_model_cons`) uses `fix_blocks` 3 times, `sound_in` once and
  `neq_negb` 9 times. With an Include chain, EnvModel would have to come after StructuralGuard, so env_model_cons cannot be
  instance-free without abstracting the guard part out of its proof (that is step 3 material). A contiguous cut
  (env part :27-1002 / guard :1003-1145 / rest / positivity tail :2303-2332) is possible as pure text, but it is not the
  plan's split. Moving the positivity tail also needs ModelRelBlock's Include line to change and the ModelRecursive bridges
  (`mpos_of_comparison`, `postel_of`) to move later in the chain, while files in between use them. Not done; it is for the owner to decide.
* **S6**: `Nested/ModelGenericBlocks.v` is `Include ModelNestedGenv.ModelNestedGenv Z C` (a Nested chain link), and
  `Nested/ModelRealizedEnvironment.v` includes `ModelNestedSupportedCorr` and requires 8 Nested libraries. So moving either file
  to Mutual means re-rooting it on a Mutual module, and its clients then lose the ModelNestedGenv/SupportedCorr names
  through the chain. The GR renaming module (`ModelGenericBlockRealization.v` :119-300, `Module GR` inside the functor) uses
  the functor's `genv`/`interp`. A standalone `GenvRename` functor would produce a different `genv` record type. All of these are
  structure changes, not plumbing.
