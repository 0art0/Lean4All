# R241 — the direct route for nested inductives: step 1 landed, what remains

Run 241, 2026-12-11. Base c0bc409f2. The user switched the `typing` acceptance work from the
nested-to-mutual encoding (runs 2xx, stopped at run 238 NO-GO, `design/r238/T3-RESULT.txt`) to the
DIRECT route: a nested field is read with the container's own least fixed point, and size is bounded
by accessibility (prototypes R239/R240, `design/R239-R240-direct-nested.md`).

Labels: [M] measured (compiled / run), [I] inferred from reading the code, [G] guess.

## What landed (run 241)

- `theories/Core/ModelAccess.v` (Core, plain IZFU, Includes `ModelWfRec`) [M]. Tuples are
  `ZFSet -> ZFSet` indexed by SETS; an occurrence is a code `⟨i;y⟩` (`InT X o`). Main statements:
  - `AccR n F A B g`, `AccC n Φ A B g := ∀ j, AccR n (λX. Φ X j) A (B j) (g j)` (canonical support);
  - `mu n Φ`, `closed_of_accC`/`mu_small_C : A ∈ 𝕍 n -> Maps n Φ -> AccC n Φ A B g -> TSp n (mu n Φ)`;
  - nested: `lfpP_acc : AccC n Nest (Paths n AX AY) Bmu gmu` for `Nest X := mu n (Θ X)`, `nested_small`;
  - closure: `acc_const`, `acc_hole`, `acc_pi` (dependent Π over a hole-free domain, the model's `setPi`),
    `acc_arr`, `acc_sigma` (general Σ, hole in both components), `acc_sig_free`, `acc_prod`,
    `acc_comp`, `acc_tagsum` (tagged sum over a constructor list, `⟨tag k; e⟩`, the shape of
    `ind_carrier`/`ctor_val`), `accE_union`;
  - `AllC`, `T_ind`, `subC_wf`, `recC_eq`/`recC_unique`/`recC_exists_unique` (on `rval` of `ModelWfRec`);
  - bridge to `lfp_fam`: `fcode j a := ⟨tag j; enc a⟩`, `fcode_inj`, `T_ind_fam`, `lfp_fam_T`.
- `tests/Core/ModelAccessTests.v`: rose trees (`Rose_small`, `Rose_fix`, `Rose_ind`, `Rose_rec`) [M].
- `theories/Mutual/ModelFixNested.v` (Includes `ModelFixOk`, library as `AC := ModelAccess Z`) [M]:
  `nest_occ n` (record: reading `na_F E`, bound `na_A`, support `na_B E`, codes `na_g E`, `na_small`,
  `na_acc : ∀ E, AC.AccR n (na_F E) na_A (na_B E) (na_g E)`), `nest_ann n := nat -> nat -> nat -> option (nest_occ n)`,
  `nest_ih`, `rec_ih_nested := rec_ih ∧ nest_ih`, `rec_step_nested`,
  `hrec_of_nested` (b), `hrec_nested_of_lfp` (a, under `block_is_lfp` and `lfp_decodes`),
  `hrec_of_lfp`, `nest_ih_of_cover`. No existing statement changed.

## What remains

### (i) Accessibility data from the positivity check

Source predicate [I]: the Mutual layer reads constructors through `PositivityShape.psh_ctor`, i.e.
`comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type)`
(common/theories/EnvironmentTyping.v ~2047). Its nested rule is `cpa_nested` (~1985): container
`ind` with ONE body, non-recursive indices (`nested_indices_nonrecursive`), `nrec` parameters
instantiated by the block, closed, capture-free, and for a fresh `marker` every container
constructor, abstracted at the marker, satisfies `comparison_positive_container` with heads
`(marker,u) :: heads`; occurrences of the marker are `cpa_head`. Today `postel_of`
(Mutual/ModelRecursive.v) only covers the plain case (`plain_tel`), and `supported_decl`/`plain_decl`
(Mutual/SupportedSpec.v) exclude nesting.

Statement to prove (sketch):

```coq
(* reading of an argument type as an operator on the block's tuple *)
Definition arg_reading g w Γvals (t : term) : (ZFSet -> ZFSet) -> ZFSet := …  (* interp with g_ind of kn := X *)

Lemma acc_of_cpa {cf gc} Σ kn md heads Γ t :
  comparison_positive_argument Σ kn md heads Γ t ->
  (* heads interpreted as holes of an enlarged tuple *)
  forall g w E, ∑ A B gs, AC.AccR n (arg_reading g w E t) A B gs × A ∈ 𝕍 n.
```

by induction on `comparison_positive_argument`: `cpa_closed` -> `acc_const`; `cpa_recursive` and
`cpa_head` -> `acc_hole` at `fcode`; `cpa_product` -> `acc_pi`; `cpa_let`/`cpa_reduction`/`cpa_up`/
`cpa_upA` -> `AccR_ext` (needs the interpretation invariance of `positivity_red`, `tUp`, `tUpA`,
which the Mutual soundness already has for the plain case [I]); `cpa_nested` -> `lfpP_acc` with
`Θ X Y` := the container's constructor operator (`acc_tagsum` of `acc_sig_free`/`acc_sigma` of the
container fields, the marker read as the hole `Y`), then `acc_comp`. The container's interpretation
must equal `mu n (Θ X)` at the block's tuple: this is the container's own `block_lfp`, i.e. a
uniformity lemma "the container's g_ind at a parameter list that mentions X is the least fixed point
of its constructor operator at that parameter" — new, needed because the container was interpreted
before the block, at parameter values that do not exist yet [I]. Mutual containers (more than one
body) and indexed containers are excluded by `cpa_nested` today (`ind_bodies = [body]`, non-recursive
indices), so the single-container case suffices for the production criterion [I].

Estimate [G]: reading + `acc_of_cpa` 1,500–2,500 lines; container uniformity 800–1,500.

### (ii) Guard / `FixShape` obligations under a container

[I] `PCUICFixShape` (safechecker/theories/template-typechecker/GuardChecker/PCUICFixShape.v) admits
a call `f_k' Δ_fixed ī (y b̄) ā` only on a recursive argument `y` whose type ends in `tInd` of the
block (`ih_entries_at` matches `decompose_prods dd.(decl_type)` against `tInd ind' …` with
`kn == ind'.(inductive_mind)`). A nested argument (`list (rose A)`) has head `list`, so it gets no
ih entry and any call on its elements (inside a local `fix` over the list, or `map f l`) makes
`def_shape`/`fix_obligations` fail (`annotation_mismatch`). So the structural guard checker in its
`FixShape` form does NOT emit obligations for recursion under a container; through `GuardShape`
(`gsh_obligations`) the Mutual layer only sees recursor-shaped blocks [I].

Needed for nested recursion (not needed for consistency of the block itself): a new obligation
form, e.g. an ih entry of type `AllC`-shaped `∀ o ∈ supp(y), B[o]`, or nested fixpoints read as
one recursion on the `subC` relation (`AC.recC`), plus a guard-side extension and its
`GuardCheckerCorrect` proof. `consistency` (no nested recursion in the environment's fixpoints)
does not need it: `hrec_of_nested` already gives the existing `hrec` [M].

Estimate [G]: model side 1,000–2,000 lines; guard-checker side outside setmodel/, unknown.

### (iii) Entry into `block_ok` / `env_model_cons` / `positivity_sound`

[I] `block_ok` (Mutual/ModelGlobal.v 1437) has `bo_pos : … postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl …)`,
and `postel` uses `mpos_arg` (plain strict positivity), so a nested block has no `block_ok` today.
`positivity_sound` (Mutual/ModelBlocks.v 864) takes `supported_decl kn mdecl -> plain_decl kn mdecl`,
and `plain_decl` requires `plain_tel` (assumptions block-free or a product ending in the block):
nesting is forbidden there, not in `supported_decl` itself (`rel_block`'s `rec_args_ok` only reads
the arguments that end in the block).

Minimal plan (additive, no existing statement changed):
1. `postel_n` = `postel` with an extra constructor `pt_nest` carrying `nest_occ` data for an
   argument (from (i));
2. `block_ok_n` = `block_ok` with `bo_pos` replaced by a `postel_n` field; `block_ok_of_n` for the
   plain case (`postel -> postel_n`);
3. the block's interpretation `ind_of` as `AC.mu` of the operator built by `acc_tagsum` over the
   constructors (instead of `block_lfp`), with `block_lfp ≡ mu` in the plain case via `lfp_fam_T`
   [M lemma available] — this discharges `block_is_lfp`, and `lfp_decodes` from `ind_sem`'s
   `is_ctor_val` decoding;
4. `env_model_cons_n`, `positivity_sound_n` with `plain_decl` weakened to "plain or nested-accessible".
Since `GM.block_ok` is a Record consumed by `GM.env_model_cons`, step 2 needs either a parallel
record or one edit of `bo_pos`; the brief forbids the edit without approval -> STOP point to report
when this is reached.

Estimate [G]: 2,000–4,000 lines (most in re-proving the `bo_*` consumers that use `bo_pos`:
`fib_lfp_params`, smallness `bo_small` via `mu_small_C` instead of the plain size bound).

### (iv) Effect on `theories/Nested/`

[M] closure computation (Require graph of `_RocqProject.in`, run 241):
- `NestedEnvConsistency.v` reaches 72 of the 75 top-level `theories/Nested/` files (73,376 lines)
  and NONE of the 218 `theories/Nested/Pipeline/` files.
- Top-level files outside that closure: `ModelNestedSupportedCorr`, `NestedCapturePruning`,
  `NestedMvpInferP`.

[I] The Pipeline files (the born/copy/τ machinery of runs ~150–238 aimed at the `typing` gate) are
what the direct route replaces: with (i)+(iii) a nested block enters `env_model` directly, so the
encoding of `typing` into a mutual block, its copy tables, the born fold and the joint recursor
(BornJoint, BornGroupBwd, KbxNp, BornSelf, BornFold, BornFoldK, BornEnv, …) become unnecessary for
acceptance. The public theorems of `NestedEnvConsistency.v` (`checked_model`, `checked_consistency_gen`,
`checked_empty_inductive` and their `_x`, `_u`, `_n`, `_nu` variants) are stated over `mvp_env_okb`
and `realized_env_model … (genv_checked …)` and still need their 72-file closure (the MVP encoding,
`ModelNestedEnv`, `ModelNestedGenv`, `ModelGenericBlockRealization`, `ModelNestedNewInd`,
`ModelTypedOccurrences`, …) unless they are re-proved from a direct `env_model` and the old ones
kept as corollaries [I]. Deleting files is not proposed before a direct-route theorem covering
`mvp_env_okb` environments exists.

### (v) Estimates [G]

| item | lines | risk |
|---|---|---|
| (i) `acc_of_cpa` + container uniformity | 2,300–4,000 | container interpreted before the block (uniformity in parameters) |
| (ii) model side of nested recursion | 1,000–2,000 | guard-checker change outside setmodel/ |
| (iii) `block_ok_n` / `env_model_cons_n` / `positivity_sound_n` | 2,000–4,000 | parallel record vs. edit of `bo_pos` (needs approval) |
| re-proving the public theorems directly | 1,000–2,000 | statement shape of `genv_checked` |
