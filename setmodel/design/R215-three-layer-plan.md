# R215: plan for splitting the set model into CORE / MUTUAL / NESTED

Scope: a read-only study of `setmodel/` in wt-setmodel-m6. No repo edits, no builds.
Tags: [M] measured (grep, `.Makefile.rocq.d`, `wc -l`), [I] inferred from reading the source, [G] guess.
Line numbers refer to the current files.

## 0. Executive summary

* Root: 40 files [M]. 14 are CORE (10,141 lines), 18 are MUTUAL (17,452), 7 are top-level spec/clients (1,827),
  and 1 is nesting material (65) [M counts, I assignment].
  Five root files mix layers: ModelSound, ModelInductive, ModelRecursive, ModelGlobal, ModelPCUICLemmas [I].
* Nested: 331 files, 164,474 lines [M]. The public theorems need only 100 of them (133-file closure = 33 root + 100 Nested) [M].
  The other 230 Nested files, including the whole born pipeline (84 files, ~33k lines), are off the public path [M].
* Some Nested files are really MUTUAL material. The main ones are ModelGenericBlocks.v (2,201 lines; its header calls it
  "copied and generalised" from ModelGlobal/ModelRelBlock/ModelBlocks, and 23 of its 68 names coincide with ModelGlobal names [M])
  and ModelRealizedEnvironment.v (`realized_env_model`) [I].
* Abstract interfaces that exist today:
  * Upstream classes `PositivityCriterion`/`PositivityStable` (common/EnvironmentTyping.v:1292/:2095) and
    `GuardChecker`/`GuardCheckerCorrect` (PCUICGuard.v:12, PCUICGuardSpecification.v:107) [M].
  * Inside the model, ModelSound's Section hypotheses (`hind`… `hfix`) abstract over inductives and fixpoints [M].
  * `block_ok` (ModelGlobal:678) consumes positivity only semantically, through `bo_pos : postel …` [M/I].
* Missing today: a named MUTUAL signature that is parametric in the positivity criterion and the guard. The guard is pinned
  globally (`Existing Instances structural_guard_checker`, ModelPCUICLemmas.v), and the core induction carries a
  structural-guard-specific invariant (`PabsT0`, ModelSound:710) [M].

## A. Current state

### A.1 Root files (40)

L = proposed layer: C = CORE, M = MUTUAL, T = top-level spec/clients (stays at root, above MUTUAL), N = NESTED.

| file | lines | purpose | L | mixes? (what belongs elsewhere) |
|---|---|---|---|---|
| SetLogic | 114 | SProp logic of the model | C | - |
| SetTheory | 158 | `IZFU` module type (the only "axioms") | C | - |
| ZFLibrary | 839 | ZF library | C | - |
| ZFNat | 537 | naturals in ZF | C | - |
| ZFAcc | 261 | vendored Acc-in-SProp model (LICS'26) | C | not in public closure [M] |
| ModelSets | 789 | universes 𝕍, families, `vfam` | C | - |
| ModelCountable | 56 | countable small-set closure | C | used by ModelW and nested code |
| ModelPCUICLemmas | 72 | PCUIC lemma glue | C | **yes**: global `Existing Instances structural_guard_checker(_correct)` pins the guard (M-instance) [M] |
| ModelInterp | 1014 | interpretation of terms, `genv` record (g_ind/g_ctor/g_branch) | C | the genv fields for inductives are an interface, OK [I] |
| ModelQuot | 18 | quotient arities | C | - |
| ModelTelescope | 613 | telescope semantics `tenv` | C | - |
| ModelInductive | 756 | `tset`, `ind_sem`, `ctor_sem`, `branch_sem`, `ind_agree` (semantic shape of a declared inductive, positivity-free) | C (interface) | **yes**: `constructor_observation` :245, `unary_observation` :326, `unary_observation_case` :679 are nesting-motivated (used by NestedUnaryObservations, ModelGlobal:902-931, 5 Nested files, 12 tests) [M] |
| ModelCase | 466 | match contexts | C (interface) | - |
| ModelSound | 4448 | soundness of typing, abstract over a genv via Section hyps | C | **yes**: `cofix_guard_false` :197 uses the structural guard. `PabsT0` :710 (typed `FixShape.abstract` replacement, 64 FixShape/abstract hits) is structural-guard support. The inductive hyps :909-3191 are the M→C interface [M/I] |
| ModelAbsSyntax | 1238 | syntax of `FixShape.abstract` | M (guard) | required by ModelSound (C), so it creates an upward dependency [M] |
| ModelAbsSem | 467 | semantics of `abstract` | M (guard) | same (ModelSound requires it) [M] |
| ModelAbsTyped | 216 | typed replacement | M (guard) | - |
| ModelFix | 908 | fix = structural recursion over `block_lfp` | M | Section WfRec (generic wf recursion) is C [I] |
| ModelFixOk | 1534 | `block_facts` :302, `rec_ih` :891 | M (guard) | - |
| ModelFixSol | 1132 | `fix_prems_obligations_real` :983, `fix_ok_prop_block` :1097 | M (guard) | - |
| ModelFixType | 2654 | `fix_block_checks` (K7/K8) :2399, `fix_ok_block` :2214 | M (guard) | - |
| ModelRecursive | 934 | lfp, semantic positivity `mpos_arg`/`postel`, Section Block | M | **yes**: Section Lfp :34-69 is generic (C). `mpos_of_comparison` :144 and `postel_of` :272 bridge the *concrete* `comparison_positive` criterion (M-instance) [M] |
| ModelRel | 457 | functional recursive arguments (cur/unc) | M | - |
| ModelW | 577 | small W-bounds `WBoundGen` | M | - |
| ModelRelBlock | 2452 | smallness of Type-blocks | M | concrete `plain_positivity` Contexts :2046/:2083 [M] |
| ModelGlobal | 2332 | `block_ok`, `env_model`, `env_model_cons`, fix discharge | M | **yes**: fix-guard instance (`kernel_fix_checks` :1090 via PCUICFixShapeInst), positivity instance (`plain_tel_ctor` :2309, `postel_of_ctor` :2321), observation lemmas :902-931 [M] |
| ModelAxioms | 1070 | axioms in the model (`axiom_ok`) | M | the axiom part is C-ish, but it requires ModelRelBlock [M] |
| ModelBlocks | 860 | well-formed supported env ⇒ `env_model` | M | consumes the concrete criterion, `only_supported` [I] |
| ModelFibreSmall | 231 | fibre smallness (D118-1) | M | leaf, 1 Nested client [M] |
| SupportedSpec | 100 | `only_supported` review surface | M (instance) | - |
| SupportedPositivity | 71 | `prod_ind_shape` lemmas | M (instance) | - |
| SupportedDec | 219 | boolean side conditions | M (instance) | - |
| ConsistencySpec | 461 | `ConsistencySig` review surface | T | stated at the concrete criterion and guard |
| Consistency | 151 | proof of ConsistencySig | T | - |
| CheckerConsistencySpec / CheckerConsistency | 95 / 263 | checker-level surface | T | not in public closure [M] |
| Assumptions | 29 | Print Assumptions driver | T | - |
| AccNExample / AxiomExamples | 254 / 574 | examples | T | - |
| NestedUnaryObservations | 65 | unary container descriptor | **N-ish** | required by ModelInductive, so it must move together with the observation API [M] |

### A.2 theories/Nested (331 files, 164,474 lines [M])

| family | files | lines | in public closure | role |
|---|---|---|---|---|
| NestedMvp* (Born 63, Arg 13, Mutualize 11, Conv 10, Norm 9, Infer 7, Target/Ctor/Compile, …) | 173 | 82,990 | ~35 | MVP gate, checker, compile-to-mutual; Born = born pipeline (off path) |
| ModelNested* (Born 21, Tau 10, K 7, Env 2, Block/Container/Indexed/New/Norm/Zeta realizations, …) | 100 | 59,267 | ~25 | semantic realization of compiled blocks; ModelNestedEnv (protected) |
| ModelGenericBlocks / ModelGenericBlockRealization | 2 | 3,741 | 2 | **generic block extension over arbitrary g (MUTUAL material)** |
| ModelRealizedEnvironment | 1 | 540 | 1 | `realized_env_model` :153 (MUTUAL interface) + MvpParsFit (nested) |
| NestedGeneric*, NestedCapture*, NestedCopyCaptures | 16 | 6,202 | some | copies, capture analysis |
| NestedInductiveRenaming*, FreshNameInvariance | 4 | 1,962 | some | renaming of global inductives (generic) |
| NestedMutual* (Syntax/Declarations/Checking) | 3 | 825 | some | specialised-copy syntax (nesting) |
| NestedPositivity*, SupportedNested*, SupportedPositivityUp | 6 | 997 | some | nested positivity selection/materialisation |
| NestedFixedPoint | 1 | 520 | - | lfp justification of specialisation (requires only SetLogic) |
| NestedConsistency, NestedEnvConsistency | 2 | 517 | yes | `uniform_positivity` :30, public theorems |
| misc singletons (Compiled*, Finite*, Parameter*, Polynomial, Rigid, …) | ~23 | ~6k | some | nesting |

19 Nested files depend on no other Nested file [M]. Of these, the generic ones (not about nesting) are [I]:
FreshNameInvariance (522), NestedInductiveRenaming(+Prefix) (404), ModelNestedGuardedW (456; generalises ModelW.WBoundGen),
ModelNestedPaths (146) and ModelNestedFibres (389, not dep-free), NestedParameterLetInstantiation (43), NestedUniformInstantiation (133).
In addition, the MUTUAL interface parts of ModelGenericBlocks, ModelGenericBlockRealization (`GR` renaming of genv, :119-300) and
ModelRealizedEnvironment are generic [I]. ModelTypedOccurrences (262) is generic (typed ⇒ declared occurrences) [I].
Root files that are really nesting: NestedUnaryObservations and the observation API in ModelInductive/ModelGlobal [I].

## B. Positivity and guard today

### B.1 Interfaces present

| item | where | status |
|---|---|---|
| `Class PositivityCriterion {positive_inductive}` | common/EnvironmentTyping.v:1292 | abstract, upstream [M] |
| `Class PositivityStable` (weakening) | EnvironmentTyping.v:2095 | abstract [M] |
| `comparison_/nested_positivity_criterion` | :2089 / :2084 | concrete [M] |
| `pcuic_positivity_criterion` (production) | pcuic/PCUICPositivityDefault.v:11 | concrete; public statements use it [M] |
| `uniform_positivity` + `uniform_wf_ext_production` | Nested/NestedConsistency.v:30/:35 | concrete transfer [M] |
| `Class GuardChecker {guard; guard_obligations}` / `GuardCheckerCorrect` | PCUICGuard.v:12 / PCUICGuardSpecification.v:107 | abstract; 27 public-closure Nested files are stated over GuardCheckerCorrect [M] |
| model-side guard pin | ModelPCUICLemmas.v `Existing Instances structural_guard_checker, structural_guard_checker_correct` | **global pin** [M] |
| module types in setmodel | only `IZFU` (SetTheory), `ConsistencySig`, checker spec | no MUTUAL signature [M] |
| abstract inductive interface | ModelSound Section hyps hind :909 … hvar :3191, huniq/hfree :2673; record form `realized_env_model` (Nested/ModelRealizedEnvironment.v:153) | exists twice (Section vs record) [M] |
| abstract fixpoint interface | ModelSound `fix_prems` :2186 + `hfix` :2195 (guarded block ⇒ unique solution) | exists [M] |
| `rm_rec` (induction on `g_ind`) | ModelRealizedEnvironment.v:245 | gives an IH only for direct recursive args [M] |
| `container_model`, `block_step`, `cpa_*` | Nested only (12/23/5 files) | nesting realizations [M] |

### B.2 Properties of positivity the proofs actually use (future MUTUAL assumptions)

| # | property | where used / proved |
|---|---|---|
| P1 | each constructor telescope is semantically positive, `postel kn md i (ptel md ++ ctel c) (cstr_concl …)` | hpos Context ModelRecursive:695, `bo_pos` ModelGlobal block_ok and ModelGenericBlocks:139 [M] |
| P2 | monotonicity of positive arguments and telescopes | `pos_arg_mono` :220, `postel_mono` :339 → `blockΨ_mono` :753 [M] |
| P3 | agreement/irrelevance under equal-on-domain families | `pos_arg_sub2` :394, `postel_sub2` :421, `block_lfp_irr` :906 [M] |
| P4 | existence of the least fixed point under a size bound | Section Lfp `hmono` :43; `bbnd` :616 (bound 𝕍 lvl); `block_lfp_closed/unfold` :765/:771; `fib_lfp` :782 [M] |
| P5 | smallness of carriers (the size bound for Type-blocks) | `bo_small`, ModelRelBlock, ModelW `WBoundGen`. It comes from typing/levels and `supported_decl`, **not** from the criterion [I] |
| P6 | recursive arguments do not mention the block in their domains (no nesting) | `bo_recarg` (dom_noocc), `supported_rec` ModelGlobal:1150, `block_noocc` [M] |
| P7 | syntactic criterion ⇒ P1 | `mpos_of_comparison` :144, `postel_of` :272, `plain_tel_ctor` :2309, `postel_of_ctor` :2321, ModelRelBlock plain_positivity :2046/:2083 [M] |
| P8 | stability under environment extension | upstream `PositivityStable`; in the model, `genv_agree`/`rec_step_agree` ModelGlobal:1257 [I] |

Conclusion [I]: P2–P4 are proved once, for the semantic class `postel`. Only P7 (and P6 through `only_supported`) depends on the
concrete criterion. So the MUTUAL layer can be made parametric by abstracting P7 (and P6). It does **not** need abstract
monotonicity/lfp axioms, because they are theorems about `postel`.

### B.3 Properties of the guard the proofs use

| # | property | where |
|---|---|---|
| G1 | the cofix guard never holds | `cofix_guard_false` ModelSound:197 via `PCUICGuardCorrectProofs.structural_cofix_guard_false` [M] |
| G2 | guard + typed `guard_obligations` ⇒ the block is recursor-shaped (`FixShape.fix_obligations Σ mfix = Some obs`) | `fix_prems_obligations_real` ModelFixSol:983 via `typed_obligations_real` [M] |
| G3 | `guard_obligations = FixShape.fix_obligation_list` | `structural_obligations_spec` used at ModelFixSol:~995 [M] |
| G4 | recursor-shaped ⇒ single target block kn, shapes, def obligations | `block_facts` ModelFixOk:302, `fix_obligations_facts` [M] |
| G5 | kernel checks K7 (indices) / K8 (recursive params) | `fix_block_checks` ModelFixType:2399, `kernel_fix_checks(_ok)` ModelGlobal:1090/1099 via `PCUICFixShapeInst.fix_obligations_kernel_checks` [M] |
| G6 | well-founded recursion on block values (IH at direct recursive args) | ModelFix WfRec, `rec_ih` ModelFixOk:891, `rm_rec` [M] |
| G7 | typed replacement of calls by IH (`FixShape.abstract`) | `PabsT0` ModelSound:710, threaded through the core induction; ModelAbs* [M] |

Semantic summary [I]: the model needs "every guarded block denotes a unique solution" (= `hfix`). The structural guard gives it
by G2–G7 together with an induction principle on `g_ind` (G6, `rm_rec`). G7 is the problematic one: it lives inside the CORE induction.

### B.4 Where MUTUAL depends on concrete or nesting-specific definitions

* Concrete positivity: ModelRecursive:144/272, ModelGlobal:2309-2324, ModelRelBlock:2046/2083, SupportedSpec/Dec, `prod_ind_shape` (6 files) [M].
* Concrete guard: ModelPCUICLemmas (global instance), ModelFixOk/Sol/Type (PCUICStructuralGuard, PCUICFixShape), ModelGlobal:1090-1108, ModelSound:197 [M].
* Nesting-specific in a MUTUAL/CORE file: observation API (ModelInductive :245-749, ModelGlobal :902-931, NestedUnaryObservations) [M].
* The reverse direction (Nested reaching into MUTUAL internals instead of an interface) [M]:
  * ModelGenericBlocks uses blockΨ, block_lfp, env_model_cons, gAr_source, postel, fix_blocks, arities_rec_sound_source and block_ok.
  * `env_model` is used by 12 public-closure Nested files, `realized_env_model` by 15, `rm_rec` by 8 and `block_step` by 8.

## C. Dependency facts

* Root → Nested imports: **0** [M].
* CORE-candidate → MUTUAL-candidate imports [M]:
  * ModelSound requires ModelAbsSem and ModelAbsSyntax (guard machinery, G7). Fix: classify ModelAbs{Syntax,Sem} as CORE
    "fix support" (they use only `FixShape` syntax and the interpretation), or abstract G7 (research).
  * ModelSound requires ModelInductive and ModelCase. Fix: keep both as CORE "inductive interface semantics" (positivity-free).
  * ModelInductive requires NestedUnaryObservations. Fix: move the observation API out.
  * ModelFix requires ModelRel → ModelW → ModelRecursive. This is consistent: fix is structural recursion over the mutual lfp (MUTUAL).
* Cycles to break: none at file level (the graph is a DAG [M]). The conceptual cycle CORE soundness ↔ guard support (G7)
  only goes away if ModelAbs* count as CORE [I].
* ModelPCUICLemmas (CORE) fixes the guard instance for everything after it. This is a semantic coupling, not a file cycle [M].
* Public theorems (NestedEnvConsistency) transitive closure [M]: 133 files.
  * Root: 33, all except ZFAcc, ModelFibreSmall, AccNExample, AxiomExamples, CheckerConsistency(Spec), Assumptions.
    That is 14 CORE + 17 MUTUAL + 2 T (ConsistencySpec, Consistency) [M/I].
  * Nested: 100, of which ~5 would move to MUTUAL after splits (ModelGenericBlocks, the GR part of ModelGenericBlockRealization,
    ModelRealizedEnvironment core, FreshNameInvariance, NestedInductiveRenaming*) [I].

## D. Target layout

```
theories/Core/      MetaRocq.SetModel.Core.*     SetLogic SetTheory ZFLibrary ZFNat ZFAcc ModelSets ModelCountable
                                                 ModelLfp(new, from ModelRecursive §Lfp) ModelWfRec(new, from ModelFix §WfRec)
                                                 ModelInterp ModelQuot ModelTelescope ModelInductive(-obs) ModelCase
                                                 ModelAbsSyntax ModelAbsSem ModelSound ModelPCUICLemmas(-instance)
                                                 IndInterface(new: record = realized_env_model fields minus rm_rec/rm_recarg)
theories/Mutual/    MetaRocq.SetModel.Mutual.*   ModelAbsTyped ModelFix ModelFixOk ModelFixSol ModelFixType ModelRecursive(-Lfp)
                                                 ModelRel ModelW ModelRelBlock ModelGlobal(split) ModelAxioms ModelBlocks ModelFibreSmall
                                                 MutualSig(new) GenericBlocks(from Nested/ModelGenericBlocks)
                                                 RealizedEnv(from Nested/ModelRealizedEnvironment) GenvRename FreshNameInvariance
                                                 InductiveRenaming* GuardedW
           Mutual/Instance/                      StructuralGuard(new: G1-G5 proofs), ComparisonPositivity(new: P7 proofs),
                                                 SupportedSpec SupportedPositivity SupportedDec
theories/ (root)    MetaRocq.SetModel.*          ConsistencySpec Consistency CheckerConsistency(Spec) Assumptions AccNExample AxiomExamples
theories/Nested/    MetaRocq.SetModel.Nested.*   everything else + NestedUnaryObservations + ModelObservations(new, from ModelInductive/ModelGlobal)
```

`-R theories MetaRocq.SetModel` stays, so short `From MetaRocq.SetModel Require Import X` keeps resolving [M, R211].
Fully qualified Requires (e.g. ModelRealizedEnvironment.v:3-13 `MetaRocq.SetModel.Nested.…`) must be rewritten [M].

### D.1 MUTUAL interface (sketch; records/classes, no Parameter/Axiom)

```coq
(* Mutual/MutualSig.v *)
(* P7 (+P6): a syntactic criterion is model-sound if it yields semantic positivity
   for the supported blocks it accepts. *)
Class PositivityModelSound {cf} (PC : PositivityCriterion) (supp : kername -> mutual_inductive_body -> Prop) := {
  pms_postel : forall Σ φ kn md i idecl k cdecl,
      positive_inductive (Σ, φ) kn md -> supp kn md ->
      nth_error md.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
      postel kn md i (ptel md ++ ctel cdecl) (cstr_concl kn md i cdecl);
  pms_noocc : forall kn md, supp kn md -> block_noocc kn md = false ;     (* P6 *)
  pms_stable :> PositivityStable                                            (* P8 *) }.

(* G1-G5: what the model needs from a guard. *)
Class GuardModelSound {cf} (GC : GuardChecker) := {
  gms_correct :> GuardCheckerCorrect;
  gms_cofix  : forall Σ Γ mfix, cofix_guard Σ Γ mfix -> False;                       (* G1 *)
  gms_shape  : forall Σ Γ mfix, fix_guard Σ Γ mfix ->
                 All (typed_obligation Σ Γ) (guard_obligations Σ mfix) ->
                 ∑ obs, FixShape.fix_obligations Σ mfix = Some obs ×
                        guard_obligations Σ mfix = FixShape.fix_obligation_list … ;  (* G2,G3 *)
  gms_checks : forall Σ, kernel_fix_checks Σ }.                                      (* G5 *)
(* Option D2-b: semantic variant, independent of FixShape:
   gms_sem : forall Σ g, realized_env_model Σ g -> fix_blocks Σ g   (= hfix discharge) *)

(* Main MUTUAL theorem, stated once, used by root Consistency and by Nested *)
Theorem env_model_of_wf {cf} PC GC supp `{PositivityModelSound PC supp} `{GuardModelSound GC} Σ :
  @wf PC cf GC Σ -> Forall_decls supp Σ -> axioms_ok Σ -> env_model Σ.
```

G4 and G6 are theorems about `FixShape` and `rm_rec`. They need no assumption.
P2–P5 are theorems about `postel`/`bo_small`, so they need no assumption either.
The abstraction is deliberately at P7/G2-G5, which is what the proofs use. Making monotonicity or the lfp abstract
would invent obligations that no proof consumes [I].

### D.2 How NESTED instantiates it

* The instances `PositivityModelSound comparison_positivity_criterion supported_decl` and `GuardModelSound structural_guard_checker`
  live in Mutual/Instance. They are built from today's lemmas (`postel_of`, `mpos_of_comparison`, `kernel_fix_checks_ok`,
  `fix_prems_obligations_real`, `structural_cofix_guard_false`) [I].
* NESTED does **not** provide a new guard instance: nested environments use the same structural guard [M: public statements].
  It also does not provide a positivity instance for `pcuic_positivity_criterion` directly. Instead it:
  1. accepts `wf_ext pcuic_positivity_criterion` + gate `mvp_env_okb`;
  2. compiles each nested block to a mutual target block;
  3. proves the target satisfies `supported` + the comparison criterion, hence `pms_postel` by the MUTUAL instance;
  4. extends `realized_env_model` with the MUTUAL `GenericBlocks.env_model_cons` over `block_step`.
  So layer 3 "instantiates" layer 2 by producing (target block, PositivityModelSound evidence) pairs. A literal
  `PositivityModelSound pcuic_positivity_criterion` instance would require semantic nested positivity (R206 track) —
  decision D3.
* Public theorems: their statements stay **unchanged** (they are at concrete `pcuic_positivity_criterion`/`structural_guard_checker`).
  Their proofs end with the concrete instances. Print Assumptions: still only the `IZFU` functor parameters/ChoiceOp,
  byte-identical to design/r185/PA10.out.txt. Classes are Definitions/Records and instances are closed terms, so they
  add nothing to PA [I].
  Kernames change (MetaRocq.SetModel.Core.ModelSound…), but PA10 prints only axioms, which was already the R212 experience [M R212].

## E. Migration plan

Per-commit check, the R211 recipe ("V"):
* `make -q real-all` = 0.
* check-build-coverage shows only the RelevanceSketch line.
* PA10 byte-identical.
* globcmp2 (moves: identical up to path prefix).
* textcheck.
* Perf: ModelNestedEnv.v and tests/Nested/ModelNestedEnvTests.v, 3 interleaved rounds, within 3%.
* Long tests on S3, S6 and S9.

| step | kind | content | files | size | risk | check |
|---|---|---|---|---|---|---|
| S0 | baseline | record PA10, glob streams, perf baseline, `coqdep` closure (133) | - | - | none | baseline files |
| S1 | (i) move | create `Core/`, `Mutual/`, `Mutual/Instance/`; `git mv` root files per D (no splits yet; ModelSound stays CORE with its ModelAbs* deps; ModelInductive stays CORE with NestedUnaryObservations temporarily under Core) | 33 moves, `_RocqProject`/Makefile, fully-qualified Requires, refs in tests-long/tools/design r185,r205 (refs found: SetTheory 28, ConsistencySpec 7, SupportedSpec 5, SetLogic 5, Assumptions 5, ModelGlobal/Inductive/Interp/PCUICLemmas/Sets/Sound/Telescope 4 each, SupportedDec 1 [M]) | ~0 proof lines, ~150 path lines [G] | low | V; glob identical modulo prefix; delete stale .vo |
| S2 | (i) move | move dep-free generic Nested files to Mutual: FreshNameInvariance, NestedInductiveRenaming(+Prefix), ModelNestedGuardedW→Mutual/GuardedW (keep old name if referenced externally) | 4 files + importers' Requires (only short-name importers keep working) | ~0 proof | low | V |
| S3 | (ii) split | ModelRecursive → Core/ModelLfp (Section Lfp) + Mutual/ModelRecursive; ModelFix → Core/ModelWfRec (Section WfRec) + rest; Include chain keeps names (`Include ModelLfp.ModelLfp Z`) | 2 → 4 files | ~100 moved lines | low-med (Include order / kernames) | V + PA10 |
| S4 | (ii) split | observation API out of CORE: ModelInductive :245-749 + ModelGlobal :902-931 + NestedUnaryObservations → Nested/ModelObservations.v (or Mutual if D4 says so) | 3 → 4 files, 5 Nested + 12 tests importers | ~600 lines moved | med: tests import ModelInductive for these names; ModelInductive's `ind_agree` users | V + tests |
| S5 | (ii) split | ModelGlobal → Mutual/EnvModel (block_ok, env_model, Section Rec, env_model_cons, arities) + Mutual/Instance/StructuralGuard (fix_blocks… :1003-1135) + Mutual/Instance/ComparisonPositivity (:2303-2332, plus ModelRecursive :98-160/:256-300 bridges, ModelRelBlock plain_positivity contexts if separable) | 3 → ~6 files | ~2.5k lines moved | med: ModelNestedEnv perf (protected) depends on Include structure | V, perf strict |
| S6 | (ii) split | Nested/ModelRealizedEnvironment → Mutual/RealizedEnv (record, `rm_*`) + Nested/ModelNestedMvpParsFit; ModelGenericBlockRealization GR renaming (:119-300) → Mutual/GenvRename; ModelGenericBlocks → Mutual/GenericBlocks after removing its `ModelNestedGenv` Include and the `PCUICNestedPositivity` Requires (check what it uses from them first) | 3 → 6 files | ~3k lines moved | med-high: ModelGenericBlocks `Include ModelNestedGenv` may carry nested defs it uses | V |
| S7 | (iii) refactor | dedupe: derive ModelGlobal `env_model_cons`/`block_ok`/Section Rec from Mutual/GenericBlocks at `g := genv_of rest` (its header says the instantiation gives back the originals) | EnvModel, GenericBlocks, ModelBlocks, ModelRelBlock | −1.5k to −2k lines [G] | med-high: statement of `env_model_cons` must stay; perf | V, Print of the 17 + `env_model_cons` unchanged |
| S8 | (iii) refactor | introduce `MutualSig` (D.1); make ModelBlocks' `block_ok_of`/`env_model_of_wf` parametric in `PositivityModelSound`; instance from P7 lemmas; root Consistency + Nested call the instance | ModelBlocks, ModelRelBlock (plain_positivity contexts become class fields), Instance files | ~400-800 lines edited [G] | med: `plain_positivity` Contexts in ModelRelBlock may hide more uses than P7 | V |
| S9 | (iii) refactor | guard: drop global `Existing Instances` from ModelPCUICLemmas; CORE/MUTUAL Sections take `{GC : GuardChecker} {GuardModelSound GC}`; `cofix_guard_false` → `gms_cofix`; FixSol/FixType use `gms_shape`/`gms_checks` | ModelPCUICLemmas, ModelSound, ModelFix*, ModelGlobal, every file relying on the implicit instance (Nested: 31 mention structural_guard_checker, 133 GuardCheckerCorrect) | large: 1-3k lines touched [G] | **high**: instance resolution changes elaboration everywhere; perf of protected files; G7/`PabsT0` remains FixShape-specific | V, perf strict, long tests |
| S10 | (iii) optional | generalise G7 (`PabsT0`) out of the core induction (an abstract "auxiliary invariant" parameter of model_sound) | ModelSound, ModelAbs* | research | **research risk** | V |

Ordering rationale: S1–S6 are behaviour-preserving moves/splits; S7–S9 change proofs; S10 is optional.
Each step stands alone and can be reverted alone.

Decision flags:
* S7 removes a "copied and generalised" twin. Statements stay the same; this is deduplication, not a new twin.
* S8 adds new *theorems* (the generic `env_model_of_wf`) but no new hypotheses on the public theorems.
* S9 changes the statements of internal lemmas (new implicit class arguments). Internal only; the 17 public statements are concrete.
* S10 is research.
* Nothing here needs Admitted/Axiom/Parameter.

## F. Open questions for the owner

| # | question | recommendation |
|---|---|---|
| D1 | CORE "without inductive types": PCUIC typing has the ind/case/fix rules in one judgement, so a CORE soundness theorem can only be *relative to an abstract inductive interface* (ModelSound's hyps / `realized_env_model`), or it needs a new inductive-free typing predicate (statement change) | Relative CORE. Keep `ind_sem`/`ctor_sem`/`branch_sem` and ModelCase in CORE as the positivity-free *interface semantics*. An inductive-free environment discharges the hyps vacuously; prove that as a CORE corollary |
| D2 | guard abstraction level: syntactic (G1–G5 via FixShape) or semantic (`hfix` only) | Syntactic G1–G5 in MutualSig now (matches the proofs). Keep `hfix` as the CORE-level interface. Defer semantic generality (S10) |
| D3 | should NESTED instantiate MUTUAL with a literal `PositivityModelSound pcuic_positivity_criterion` (semantic nested positivity), or by compile-to-mutual evidence | Compile-to-mutual evidence (today's architecture). The literal instance is the R206 research track |
| D4 | where the observation API (ModelInductive :245-749) goes: Nested or Mutual | Nested/ModelObservations (it is nesting-motivated). Move it to Mutual only if non-nested clients appear |
| D5 | do S9 (remove the global guard instance) at all, given the perf protection and its size | Yes, but last and in its own run. S1–S8 give the 3-layer layout with the guard instance confined to Mutual/Instance + ModelPCUICLemmas |
| D6 | off-path Nested code (230 files incl. born pipeline): reorganise it in this effort? | No. Move it only as needed to keep the build; mark it "off public path" in the README |
| D7 | file renames vs keeping names (external refs in tests-long/tools/design r185/r205) | Keep basenames; change only folders. Rename only new split files |

## Revision 1 (owner's design, 2026-12-09)
- CORE theorem: soundness of the set model for any environment, PARAMETRISED by one record of hypotheses "every inductive type (with its constructors, case, projections) and every accepted fixpoint has an interpretation". No positivity or guard notion appears in the core.
- MUTUAL layer: proves that record for the concrete positivity criterion and concrete guard checker (every accepted mutual block and guarded fixpoint is interpreted).
- TRIVIAL instance (new deliverable): for a positivity criterion rejecting every inductive, the record holds vacuously, giving a set model of CIC without inductives with nothing to prove. To check: accepted fixpoints are also vacuous then (wf_fixpoint needs an inductive recursive argument) and cofix is refused.
- Consequences: decisions D1/D2 are settled (relative core; guard not abstracted separately, it lives inside the "accepted fixpoints are interpreted" hypothesis). Step S8 becomes "state the record at the Core/Mutual boundary + the two instances"; S9 becomes "core must not mention the structural guard instance" (move `PabsT0`/`cofix_guard_false` behind the record); S10 folds into S9.
