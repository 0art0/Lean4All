# Run 242: a nested block in the environment model (direct route, step 2)

Base 40a8525c6. The user approved a parallel-record design (2026-12-11): new
nested-aware definitions placed next to the existing ones, with no existing
statement changed.

Status:
- T0, T1, T2 (partly) and T4 (partly) landed.
- T3 STOPPED, as the brief instructs when the generic model record would have to change. See section 4.
- Item (ii), guard obligations under a container, was out of scope.

## 0. Layer-check counts (T0)

Run 241 printed 25 files for the mutual layer check, both before and after
`ModelFixNested.v` was committed. The cause is that its verify script ran the
check (`design/r220/mutualdep.py.txt`, an `os.walk` over `theories/`) before the
commit, while the new file was already on disk and untracked.

Fix: the three layer checks (`r218/coredep`, `r220/mutualdep`, `r224/pipelinedep`)
now count only `.v` files listed in `_RocqProject.in`. A stray untracked file is
ignored; this was tested.

## 1. Positive argument types are accessible (T1, `theories/Mutual/ModelAccPos.v`)

The file sits in Section `AccPos`, with Context `n g0 kn bnd`.

- `opT v γ t X := interp (gfam g0 kn bnd (AC.famT X)) v γ t`. This is the
  argument type read as an operator in the block's holes.
- `accd F` packages the explicit support data `(A, B, g, AC.AccR n F A B g)`.
  `apos t := ∀ v γ, accd (opT v γ t)`.
- `acc_of_mpos mdecl Γ t : mpos_arg kn mdecl Γ t -> apos t`. This covers every
  structural positive argument (closed, conclusion, let, product, lift).
- `nest_sem F` is a jointly accessible container operator `Θ` (fields `JMaps`
  and `JAcc`) together with `ns_eq : ∀X, AC.Nest n Θ X j ≡ F X`.
  `acc_of_nest_sem : nest_sem F -> accd F` is proved via `AC.lfpP_acc`.
- `red_sem Σ` (SProp) states that `positivity_reduction` preserves `opT`.
- `acc_of_cpa Σ mdecl (hred : red_sem Σ) (hnest : ∀ Γ ind u args, inductive_mind ind <> kn ->
  comparison_positive_argument (convSpec0 typing) Σ kn mdecl [] Γ (tInd ind u args) ->
  ∀ v γ, nest_sem n (opT v γ (tInd ind u args))) :
  ∀ Γ t, comparison_positive_argument (convSpec0 typing) Σ kn mdecl [] Γ t -> apos t`.
  The proof is by induction on the derivation:
  - `cpa_head` cannot occur, because the heads list is empty;
  - `cpa_recursive` goes through `mpos_concl`;
  - `cpa_reduction` uses `hred`;
  - `cpa_nested` uses `hnest`.
- Where the predicate reduces: `cpa_reduction` (`positivity_red`) and, inside
  `cpa_nested`, the reduction and typed-conversion rules of
  `comparison_abstract_nested_constructor`/`comparison_positive_container`.
  - The interpretation follows the reduction only through the premise
    `red_sem`. Core has no lemma saying that `interp` is invariant under
    `positivity_red`. Its proof would come from the soundness of the
    reduction in Core, which is not done here.
- Container invariant (`container_inv ind u v`): the container's
  `g_ind ind u v (P :: idx)` is `AC.Nest n Θ (λ_.P) (code idx)` for a jointly
  accessible `Θ`. In words, an already-modelled block is the least tuple of an
  accessible operator in its first parameter. Given this invariant:
  - `acc_nested1 ind u v γ p idx (ci : container_inv ind u v) (hkn : inductive_mind ind <> kn)
    (hp : accd (opT v γ p)) (hsmall : ∀X, AC.TSp n X -> opT v γ p X ∈ 𝕍 n)
    (hidx : All no_ind_occ idx) : accd (opT v γ (tInd ind u (p :: idx)))`.
    This is the `list (rose A)` case, proved by `AC.acc_comp` and `lfpP_acc`.
  - What is not done: deriving `container_inv` from the container's own
    `block_ok`/`env_model` (B1), and deriving `nest_sem` at a `cpa_nested`
    derivation from the soundness of the abstraction and instantiation (B2:
    typed conversion and universe instances).

## 2. Parallel records (T2, `ModelBlockN.v`, `ModelBlockLfp.v`)

### `ModelBlockN.v` (Includes `ModelGlobal`, then `ModelAccPosF`)

- `postel_n kn mdecl i n g0` has the constructors of `postel` (`ptn_nil`,
  `ptn_ass`, `ptn_def`) plus
  `ptn_nest d T t : decl_body d = None -> (∀ bnd, (∀ j, bnd j ∈ 𝕍 n) -> apos n g0 kn bnd (decl_type d)) -> postel_n .. T t -> postel_n .. (d :: T) t`.
- `postel_n_of_postel : postel .. T t -> postel_n .. T t`.
- `nested_tel`: constructor telescopes whose `let` bodies are block-free.
  - `nested_tel_of_plain : plain_tel kn Δ -> nested_tel kn Δ`.
  - `postel_n_of_cpc`, under the two premises of `acc_of_cpa`:
    `#|Δ| = m -> nested_tel kn Δ -> comparison_positive_constructor (convSpec0 typing) Σ kn mdecl i Γ (it_mkProd_or_LetIn Δ s t) -> postel_n kn mdecl i n g0 (rev Δ) t`.
    It reads `postel_n` off the default criterion, with nested fields allowed.
- `block_ok_n n Σr g kn mdecl` is a field-for-field copy of `GM.block_ok`
  (fields `bon_*`). The positivity field `bon_pos` ranges over
  `postel_n kn mdecl i n g`.
- `block_ok_n_of_plain n Σr g kn mdecl : GM.block_ok Σr g kn mdecl -> block_ok_n n Σr g kn mdecl`.

### `ModelBlockLfp.v`

- `lfp_factors g0 kn mdecl Ψ` (SProp record) has three fields:
  - every `Ψ w` is monotone;
  - `Ψ` is invariant under `vagree`;
  - `blockΨ R w ↔ Ψ w (R w)` for every invariant `R`.
- `block_lfp_at : block_lfp g0 kn mdecl w j a x ↔ lfp_fam (Ψ w) j a x`.
- `block_lfp_T`: with `Φ` accessible (`A ∈ 𝕍 n`, `Maps`, `AccC`) and agreeing with
  `Ψ w` on coded tuples (`Ψ w (famT X) j a x ↔ x ∈ Φ X (fcode j a)` for small X),
  `block_lfp .. w j a x ↔ x ∈ AC.T n Φ (AC.fcode j a)`.
  - Smallness: `block_lfp_small : AC.TSp n (AC.T n Φ)`, from `mu_small_C`.
- `block_is_lfp_of_step g kn mdecl u v Ψ hf n Φ A B gs hA hmaps hacc hag
  (hocc : block_noocc kn mdecl = false) (hbnd : T ⊂ bbnd) :
  block_is_lfp (block_step g kn mdecl) kn u v n Φ`.
  This discharges the first premise of `hrec_nested_of_lfp` for the
  interpretation that `env_model` fixes.

### Not done in T2

- Building `Ψ` and `Φ` from the constructor telescopes, i.e. `acc_tagsum` of
  `acc_sigma` over the `postel_n` fields together with the parameter/`projs_ok`
  separation. This would give `lfp_factors` and `hag` from `block_ok_n`.
- Discharging `lfp_decodes`.

As a result, `block_lfp ≡ mu` is proved only relative to a given factorisation,
and the plain case is not yet shown to be an instance of it.

## 3. Structure: the run-241/242 bodies as functors over `FixOkT`

`ModelFixNested` (run 241) and `ModelGlobal` were sibling functors over `ModelFixOk`, so a
`genv` of one is a different type from a `genv` of the other. As a result, `block_is_lfp`
could not be stated about `block_step`, and `apos` could not be used inside `postel_n`.

- First attempt, measured and reverted before the final commits: putting `ModelAccPos`
  into the main Include chain (`ModelAbsTyped`). Every downstream file got slower, by
  up to +16% (`NestedEnvConsistency`) and +8% to +13% (`BornKbxNp`, `BornFold`,
  `BornFoldK`, `BornEnv`). The cause is a second full `ModelAccess` instance in every
  downstream functor.
- Final structure:
  - `ModelFixNested.v` defines `Module Type FixOkT (Z) := Include ModelFixOk Z`.
  - The run-241 body becomes the functor `ModelFixNestedF (Z) (M : FixOkT Z)`.
  - The module `ModelFixNested` is still provided, as `ModelFixOk` plus `Include ModelFixNestedF Z`.
  - The same holds for `ModelAccPosF`/`ModelAccPos`.
  - `ModelBlockN` does `Include ModelGlobal Z C. Include ModelAccPosF Z.`, which
    applies the functor to the module under construction. The subtyping check
    costs about 0.1 s.
  - Statements and names are unchanged, and the main chain is the same as at base.

## 4. T3 stop: `env_model_cons_n` / `positivity_sound_n`

`GM.env_model_cons` takes `decl_ok`. For an inductive declaration, `decl_ok` is
`supported_decl × GM.block_ok`, and `bo_pos` is a `postel` field. `postel` (via
`mpos_arg`) has no rule for a field such as `list (rose A)`, so no nested block
has a `block_ok`.

`genv_fields`/`genv_model` themselves do not mention `block_ok`. However,
proving `env_model_cons_n` from `block_ok_n` would repeat the proof of
`GM.env_model_cons` and its Section `Rec` lemmas with `postel_n`. That is a
generated proof twin, which the rules forbid.

Positivity is used semantically only for monotonicity. The uses are:
- `ModelRecursive.v` Section `Block`: `Context hpos` is used for
  `ctor_fits_vmono` and `blockΨ_mono` through `postel_sub2`.
- `ModelGlobal.v` 1621–1764: `fib_lfp_params`, `fib_lfp`, `block_lfp_closed`.

It is also used syntactically:
- `ModelRelBlock.v`: `postel_args`, `rec_args_of_positive`, `Context hpos`, `ro_hpos`.
- `ModelFix.v`: `Context hpos` at lines 49 and 76–82.
- `ModelBlocks.v`: `recarg_pos_shape` and `block_ok_of`.

Minimal change needed (needs approval):
- (a) Generalise `ModelRecursive` Section `Block`'s `hpos` to a semantic
  monotonicity hypothesis (`∀ R R', vfam_le R R' -> ctor_fits` monotone). This
  follows from `postel_n` via `AC.AccR_mono` once the `opT` bridge is stated for
  `gV`.
- (b) Change `bo_pos` to `postel_n`. `postel_n_of_postel` keeps `block_ok_of`
  working.
- (c) Make the `ModelRelBlock`/`ModelFix` uses (`rec_args_of_positive`,
  `postel_args`) either take the nested IH (`ModelFixNested.rec_ih_nested`) or
  be restricted to `ptn_ass` fields.

Consumers of `bo_pos`/`hpos`:
- `ModelGlobal.v` 1621–1764 and 2558;
- `ModelFix.v` 49 and 76–82;
- `ModelRelBlock.v` 196, 240, 1762, 2094, 2210, 2350, 2416;
- `ModelBlocks.v` 61–85 and 206–639.

## 5. Test (T4, `tests/Mutual/ModelBlockNTests.v`, opt-in)

A hand-built rose block, `node : A -> list (rose A) -> rose A`, with `list`
another kernel name given by `container_inv`:
- `rose_field_apos : (∀ j, bnd j ∈ 𝕍 n) -> apos n g0 kn bnd (tInd ind_list ul [rose_self])`;
- `rose_postel_n s : postel_n kn mdecl 0 n g0 (rose_ctor_tel s) rose_self`. The
  nested field is accepted without the nested-to-mutual encoding.
- `plain_is_n` instantiates `block_ok_n_of_plain`.

Missing: an `env_model` of an environment that contains `rose`. This needs §4.

## 6. Towards `NestedEnvConsistency` and `typing` acceptance

The public theorems of `NestedEnvConsistency.v` reach nested blocks through the
encoding (`mvp_*` gates). Two steps would replace the gates with a direct
notion of an accepted nested block:
- the checker accepts a block when `comparison_positive_constructor` holds with
  `cpa_nested` (already the PCUIC criterion), plus `nested_tel`;
- the model side needs `env_model_cons_n` (§4), plus B1 and B2 (§1) to
  discharge `container_inv`/`nest_sem` and `red_sem`, plus the `Ψ`/`Φ`
  construction (§2).

With those in place, `positivity_sound_n` would take "plain or
nested-accessible" in place of `plain_decl`, and `env_model_wf_pos` would follow
for environments with nested blocks without encoding them.
