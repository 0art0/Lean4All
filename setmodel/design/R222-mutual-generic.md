# Run 222: env_model as an instance of the generic record (T1); generic Mutual layer (T2) sized, not built

Base 76295e717 (run 221 docs).  Brief: T1 make `env_model` an instance of `genv_model`;
T2 make the Mutual layer generic in the guard checker, the "supported" predicate and the
positivity facts so that generic Mutual files no longer Require `Mutual/Instance/`.

## Outcome

| item | status |
|---|---|
| T1 | landed (c513cef03). `env_model` is a Definition (instance at the trivial premise). **No edit at all in protected `Nested/ModelNestedEnv.v`** (the approved one-line edit was not needed, see below) |
| T2 blocker (1), guard | one free piece landed (b4575a89d): `ModelFibreSmall.v` no longer Requires `GuardInst` (mutualdep 17 -> 16). The rest of (1) is prototyped (scratch) but not built: it gains nothing on the layer count without (2)+(3) |
| T2 blockers (2) supported, (3) positivity | NO-GO by the brief's criteria; sizing and options below. Archive: `design/r222/prototype.txt` |

## T1

### Why not the approved edit
The approved edit (`constructor` -> explicit constructor application at ModelNestedEnv.v ~1292)
is not sufficient: the same tactic line
`{ apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso; first [exact hc|exact (proj1 hc)]. }`
occurs **five** times in the protected file (lines 1292, 1489, 2052, 5023, 8506).  A
first version (env_model := genv_model ... , whose constructor has the extra `gm_ok` goal)
needed all five changed, which is outside the approved scope.  The landed design keeps
`constructor` working, so the protected file is byte-identical.

### Design (exact Rocq, `theories/Mutual/ModelGlobal.v`)
The run-221 record `genv_model` is split in two:

```coq
Record genv_fields {cf : checker_flags} (Sp : global_env -> universes_decl -> valuation -> Prop)
    (Σ : global_env) (g : genv) : Type := {
  gm_wfm : ... ;  (* the same 27 fields gm_wfm ... gm_var as in run 221, minus gm_ok *)
  ...
  gm_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    forall φ, ind_informative idecl -> Sp Σ φ v ->
    x ∈ g.(g_ind) ind u v args ->
    Box (pars_fit g mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem g mdecl idecl u v args ∧ projs_ok idecl x);
  ...
  gm_rec : forall kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl -> forall φ, Sp Σ φ v ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step g kn mdecl u v P ->
    forall j a x,
      x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
      Box (P j a x);
  ... }.

Record genv_model {cf : checker_flags} (Sp : global_env -> universes_decl -> valuation -> Prop)
    (Σ : global_env) (g : genv) : Type := {
  gm_ok : genv_ok g;
  gm_fields :> genv_fields Sp Σ g
}.

Definition env_model {cf : checker_flags} (Σ : global_env) : Type :=
  genv_fields (fun _ _ _ => True) Σ (genv_of Σ.(declarations)).

Definition env_gm {cf : checker_flags} (Σ : global_env) (m : env_model Σ) :
  genv_model (fun _ _ _ => True) Σ (genv_of Σ.(declarations)) :=
  @Build_genv_model cf _ Σ _ (genv_of_ok _) m.
```

- `env_model` is the generic fields record at `genv_of` with the trivial premise; its
  `genv_ok` is the theorem `genv_of_ok`, supplied by `env_gm` (now a one-line Definition).
- `gm_env` (run 221 glue, 30 lines) is removed: the coercion `gm_fields` replaces it.
- The old `Record env_model` (27 fields, ~125 lines) is removed.  Client names kept:
  `em_X {cf} Σ (m : env_model Σ) := gm_X _ _ _ m` for the 25 plain fields; `em_sub` and
  `em_rec` keep their exact old statements (no φ, no premise) and pass `Monomorphic_ctx`, `I`.
- φ is moved after the declaration hypothesis in `gm_sub`/`gm_rec` (internal statements
  of the generic record): with `Sp := fun _ _ _ => True`, `intros *` in the protected
  file's tactic stops at a non-dependent leading `φ`, so the protected script would fail.
  `rm_sub`/`rm_rec` (ModelRealizedEnv, client-facing) keep their old statements (φ first)
  through a reordering wrapper.

### Changed internal statements
`genv_model` (split as above), `gm_sub`, `gm_rec` (φ position), `gm_weaken` (body),
`env_gm` (body), `em_*` (now projections; types unchanged), GM `env_model_cons` (proof:
`constructor; [exact hg1|]. constructor.`).  No public statement changed.

### Client edits (non-protected)
- `Nested/ModelNestedEnvCons.v`: 3 lines (bullet for `gm_ok`; intros order for sub/rec).
- `Nested/ModelNestedBornFold.v`: 3 lines (same).
- `Mutual/ModelRealizedEnv.v`: `rm_sub`/`rm_rec` bodies (+4 -2).
- Protected files: none changed (ModelNestedEnv.v, NestedEnvConsistency.v, ModelNestedEnvTests.v
  byte-identical).

### Perf (3 interleaved rounds, base 76295e717, load 0.87-1.33; `design/r222/perf-t1.txt`)

| file | base | new | delta |
|---|---|---|---|
| Core/ModelSound.v | 11.69 | 11.76 | +0.6% |
| Mutual/ModelGlobal.v | 7.22 | 7.18 | -0.5% |
| Mutual/ModelRecursive.v | 4.20 | 4.14 | -1.3% |
| Nested/ModelNestedEnv.v | 19.50 | 19.55 | +0.3% |
| tests/Nested/ModelNestedEnvTests.v | 102.38 | 102.14 | -0.2% |

### Perf of the FibreSmall commit (3 interleaved rounds, load 0.79-1.12; `design/r222/perf-fibre.txt`)
ModelFibreSmall.v 3.04 -> 2.86 s (-5.7%, one Require fewer); ModelNestedEnv.v 19.68 -> 19.57 s (-0.5%).

## T2

### Phase 0 prototype (scratch copies), guard blocker (1)
Details in `design/r222/prototype.txt`.  Down the Include chain:
ModelRecursive needs 2 `{gc : GuardChecker}` binders once GuardInst is gone; ModelW,
ModelRel, ModelFix, ModelFixOk, ModelAbsTyped compile unchanged; the tails of ModelFixSol
(after `End AbsLoc.`) and ModelFixType (after `End FixType.`, ~600 lines: `block_facts`,
`fix_ok_block`, `block_hyps_of`) are statements about the structural guard (prototype: a
`#[local] Existing Instance structural_guard_checker`); ModelGlobal needs 5 `{gc}` binders
and `{gcc : GuardCheckerCorrect}` on `instance_valuation_satisfies` (`wf` needs a
`PositivityStable`, i.e. `comparison_positivity_stable`, which needs gcc), and then stops at
`fix_blocks`, whose statement is structural.  The real generic interface would be

```coq
Record guard_sound {cf} {gc : GuardChecker} {gcc : GuardCheckerCorrect} := {
  gs_fix : forall Σ g, genv_ok g -> <semantic block hypotheses of fix_ok_block/block_hyps_of> ->
           forall Γ mfix, fix_prems Σ g Γ mfix -> Box (<unique fixpoint solution>);
  gs_cofix : forall Σ Γ mfix, cofix_guard Σ Γ mfix -> False }.
```
with `structural_guard_sound` proving it (it uses only SafeChecker files, so it can stay in
ModelGlobal), and changes to the 6 `fix_blocks (...) ->` statements of ModelGlobal, 7 uses
in RelBlock/Blocks/GenericBlocks and 7 Nested call sites (`fix_blocks_of_checks ...`).
Estimate 300-600 lines.  Prototype compile times show no change (ModelRecursive 3.95 s,
ModelFixOk 7.26, ModelFixSol 7.27, ModelFixType 14.64; load 0.7-2.9).
**Layer gain of (1) alone: 17 -> 16** (only ModelFibreSmall): every other chain file still
reaches SupportedSpec/SupportedPositivity through ModelRecursive, the head of the chain.

### Supported (2) and positivity (3): sizing
- SupportedSpec is 11 concrete syntactic definitions (two Fixpoints).  Generic Mutual files
  use them 67 times (Recursive, Global, RelBlock, Blocks, GenericBlocks; 1 each in Axioms,
  FixSol, FixType) by unfolding (`rel_block`, `plain_tel`, `variant_ctor`), Forall
  reasoning, case analysis on `supported_decl`'s disjunction, `inversion` of
  `only_supported`, and term induction through `prod_ind_shape`.  An opaque interface
  would have to restate these uses as properties: estimated 40-60 properties.
- SupportedPositivity lemmas used: `prod_ind_shape_mkApps_fix`, `prod_ind_shape_subst`,
  `prod_ind_shape_zeta`, `plain_tel_subst_values`; all about `prod_ind_shape`/`plain_tel`,
  so (3) cannot be separated from (2).
- Threading: the Mutual files are functors linked by `Include`; 107 Nested files Include
  Mutual/Nested functors (entry points ModelRecursive x3, ModelW x2, ModelRelBlock x4,
  ModelGenvRename, ModelNestedGuardedW, ...).  A section parameter (like `Sp` in GM) helps
  only GM/GMRel/GMB; the concrete wrappers (`decl_ok`, `block_ok_of`, env_model_cons,
  block lemmas) live in the same files and are used by Nested under the Include chain, so
  they must move to an Instance module after the whole chain, and every Nested file that
  Includes an intermediate Mutual module must Include that end module instead (heavier
  Includes) or get per-entry-point instance wrappers (one more Include layer each).
- Estimate: 1500-3000 changed lines in Mutual plus Include-line edits in up to ~100
  Nested files; compile-time risk on the Nested Include chain not bounded.

### Verdict against "looks fine"
Public statements/hypotheses unchanged: yes.  Protected files unchanged: yes.  <= ~3000
lines: at the limit, not reliably under.  Nested client edits mechanical and <= ~150 files:
borderline (~100 Include edits).  No compile regression >3%: not expected for the
Include-chain options.  And (1) alone yields only 17 -> 16.  => **NO-GO**; landed T1 and
the free FibreSmall piece.

### Options for the owner
- O1. Move `SupportedSpec.v` (and `SupportedPositivity.v`) out of `Mutual/Instance/` into
  the generic layer: it Requires only utils/config/PCUICAst/PCUICTyping, is pure syntax,
  and is the review surface of the theorem statements anyway.  Then (1) is the only real
  blocker: ~300-600 lines (design above) for 17 -> 0 (GuardInst is the only remaining
  Instance dependency).  Cheapest by far; needs the owner's agreement that "supported" is
  part of the generic fragment definition rather than an instance.
- O2. Full abstraction as briefed (40-60 property interface, end-of-chain Instance module,
  ~100 Nested Include edits), 1500-3000 lines, perf risk; one run for sizing in a full
  scratch build first.
- O3. Leave the Mutual layer as the "supported-fragment" layer and record mutualdep 16/20
  as accepted.

### Trivial instance
`Core/ModelNoInductives.v` is unaffected (PA of `consistency_no_inductives` identical; it
loads no Mutual file).  The guard interface sketched above would be instantiated trivially
by the no-inductives criterion (no fixpoint blocks); a supported-predicate interface could
be instantiated by `fun _ _ => False` only if every property is stated as an implication
from the predicate, which O2 would have to respect.

## Line counts (.v files / lines)

| layer | before (R221) | after |
|---|---|---|
| Core | 19 / 12493 | 19 / 12493 |
| Mutual (outside Instance) | 20 / 17708 | 20 / 17578 |
| Mutual/Instance | 4 / 397 | 4 / 397 |
| Nested | 328 / 160786 | 328 / 160784 |
| tests/Nested | 46 / 17884 | 46 / 17884 |
| root | 7 / 1827 | 7 / 1827 |

## Verification (each commit)
`make -j8` 0, `make -f Makefile.rocq -q real-all` 0, `make -j8 tests` 0, coverage prints only
the upstream RelevanceSketch line, PA10 byte-identical to `design/r185/PA10.out.txt`, PA of
`consistency_no_inductives` identical to `design/r219/PA-no-inductives.out.txt`; coredep
`core files checked: 19  with Mutual/Nested deps: 0`; mutualdep 17/20 after T1, 16/20 after
the FibreSmall commit (`design/r222/verify-*.txt`, `design/r222/mutualdep.out.txt`).

Long tests on the final tree: exit 0 (`rm -f tests-long/*.vo; make -j8 long-test-typing long-test-cs`, 2010 s wall, load 0.89 -> 1.00).
