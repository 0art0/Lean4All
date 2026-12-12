# R248: generic container invariant and generic nested `ctor_mono`

Run 248, 2026-12-12. Base a9e4ead16 (run 247). Branch setmodel-m6.
Tags: [m] measured, [i] inferred, [g] guess.

## What landed

| Commit | Content |
|---|---|
| d47b5ba9d (T1) | `ModelContainerInv` generalised in place; new `theories/Mutual/ModelContainerGen.v` |
| 0c0b142dc (T2) | new `theories/Mutual/ModelNestedMono.v`: `nested_ctor_mono`, `nested_lfp_small` |
| b22998e0a (T3, partial) | `nested_bo_small` |
| T4 commit | two-container / two-parameter test and indexed-container test (in `tests/Mutual/ModelBlockNTests.v`); `hfs` of the generic container theorem now sees the environment smallness |
| this commit (T5) | this note and the handoff block |

Both new theory files are outside the hot Include chain. Only `tests/Mutual/ModelBlockNTests.v`
includes them, through `ModelNestedMono` ⊃ `ModelContainerGen` ⊃ `ModelContainerInv` [m].

### T1: `container_inv` from the constructor telescopes

`ModelContainerGen.container_inv_gen`:

```
Theorem container_inv_gen (g : genv) ind j0 u v
  (heq : forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v))
         (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args) :
  container_inv (nw (subst_instance_valuation u v)) g ind u v.
```

Section arguments, in order: `gb kn mdecl pk ptQ hg nw dP hnp hpt hdP hPkn hQ hQl hbodies
hPin hPout hlvl hfs hqs hnpars hpar hmono hΨ hinv_n hwa_n`.

The theorem builds `Θ` once, generically: a tagged sum over bodies, then constructors, then a dependent
sequence of fields, under an index guard and a parameter guard. It then proves the agreement facts
`hshape`/`hag_in`/`hag_out` by induction on the telescope, using `interp_noccur` for the
recursive parameter slot and `interp_genv_noocc` for the block genv. It also proves
`hinv_Θ`/`hwa_Θ` (valuation invariance) from `t@[ai] == t`.

The same section also proves `fib_lfp_small_gen w j P idx : P ∈ 𝕍 (nw w) -> fib (bbnd mdecl w)
(block_lfp gb kn mdecl w) j (P :: idx) ∈ 𝕍 (nw w)`.

**Generality reached [m by statement; tested instances listed below]:**
- several parameters. The recursive parameter `P` must be the **first** one, with type the
  universe `𝕍 (nw w)` (`hPin`/`hPout`). The other `pk` parameters are free of `P` and of the
  block (`free_tel`) and small under their own guard (`hqs`).
- several bodies (mutual containers): `j0` picks the body. A recursive field may target any
  body `j'` (`rview`). [i] There is no mutual container test.
- indices: any number of them. Constructor index terms must be free of `P` and of the
  block (`ctor_ok`). The index count is checked against `ind_indices`.
- universe polymorphism: the level `nw` is a function of the valuation (`hinv_n`, `hwa_n`),
  and every field type must be stable under the abstract instance (`free_t`: `t@[ai] == t`).
  [i] There is no polymorphic container test.
- field kinds (decidable, `ctel_ok`, no lets):
  - `tRel P`;
  - `tInd (kn,j') ai (tRel P :: l)` with `l` free;
  - free (no `P`, no block, stable), small whenever the environment is small (`hfs`).
- containers must be non-propositional, have no projections, and have all bodies at one
  level `nw` (`hlvl`).

The list instance (`list_container_inv_gen`) is now this theorem. The hand-written operator `lΦ`/`lΘ`
and the hand proofs `list_hshape`/`list_hag_in`/`list_hag_out`/`list_hoff`/`list_hbnd`/
`list_fib_Nest` are deleted [m].

### T2: generic `ctor_mono` for nested blocks

`ModelNestedMono.nested_ctor_mono : ctor_mono g0 kn mdecl` and
`nested_lfp_small w j : fib (bbnd mdecl (wa w)) (block_lfp g0 kn mdecl (wa w)) j [] ∈ 𝕍 (nc w)`.

Section arguments, in order: `g0 kn mdecl cs dflt nc ci hfs hbodies hg0 hinv_n hwa_n hnp hparams`.
- `cs : list (inductive × Instance.t)` lists the containers.
- `ci : forall w k, container_inv (nc w) g0 (ick k) (uck k) w`.

The bound is the accessible least tuple `NT w := AC.mu (nc w) (NΦ w)`. `NΦ` is built from the
syntax: a field is the block itself (`self_view`), a container applied to the block
(`nest_view`: `tInd ic uc (tInd (kn,j') ai [] :: l)`, `ic` in `cs`, `l` free), or free.

The `rose_hmono` instance and `rose_lfp_small` are now these theorems. RoseSL (`rs_*`, `rose_B*`,
`rose_ctor_mono_same`, `rs_wa_mono_*`, …) and the test's `container_mono` are deleted. The latter
moved to `ModelNestedMono.container_mono`, generalised to `P :: idx` [m].

**Generality:** a block with no parameters and no indices, several bodies, any number of
containers, each from `cs`, and several nested fields per constructor. Not covered:
- the block as a non-first container argument;
- the block under another container (`list (list T)`), which needs the block itself to be
  the first argument;
- nesting under Π;
- a block with parameters.

### T3 (partial): `bo_small` from container smallness plus the bound

`nested_bo_small i idecl k cdecl v pv : nth_error … = Some idecl -> nth_error … = Some cdecl ->
Box (tsmall (block_step g kn mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
(penv (block_step g kn mdecl) v mdecl pv))`. Extra section arguments are
`g (hg0b : g0 = block_base g kn mdecl) (hnoocc : block_noocc kn mdecl = false) hlvl`.
`rose_bo_small` is re-derived through it [m].

**Not done (stop rule):**
- a generic nested-aware `block_ok_of`;
- the `env_model_cons`/`positivity_sound`-style statement;
- re-deriving `list_rose_env_model` through either.

`GMB.block_ok_of` (ModelBlocks.v:176) reaches `bo_small`, `bo_field_prop`, `bo_recarg`,
`bo_irr` and `bo_proj_rec` through the realized chain in ModelRelBlock: Section RelOk with
`hpp : plain_positivity kn mdecl`, and `ro_hpos`, `ro_hX`, `rel_small_le`, `rel_small`,
`rel_field_prop`, `ro_sndL`, `recarg_pos_shape`, `rec_args_of_positive`. That chain
classifies every field as kn-free or `prod_ind_shape` (`plain_tel`). A nested field is
neither. The brief forbids changing this chain.

**Minimal change:**
- add a third field kind "container applied to the block" to `plain_tel`/`rec_args_strong`
  (as a new predicate, say `nested_tel`, carrying the `cs`/`container_inv` data);
- thread it through `rel_small` (this run's `nested_bo_small` supplies the missing
  smallness), `ro_hX`, `rel_field_prop`, `ro_sndL` and `recarg_pos_shape`;
- replace `hpp` by `plain_positivity ∨ nested_positivity`.
[g] About 1,500-2,500 lines, mostly in ModelRelBlock.

Until then, the nested `block_ok` stays field by field (`rose_block_ok`).

### T4: tests (all in `tests/Mutual/ModelBlockNTests.v`)

- `alist A B := anil | acons : A -> B -> alist A B -> alist A B` (two parameters; the field
  `b : B` reads the second parameter): `al_container_inv_gen`.
- `pt := pnode : alist pt Type₀ -> list pt -> pt`, nested through two containers, one of
  them with two parameters: `pt_hmono`, `pt_lfp_small`, `pt_bo_small`.
- the indexed container `ix (A : Type₁) : Type₁ -> Type₁ := ixc : A -> ix A Type₀ |
  ixs : ix A Type₀ -> ix A Type₀`: `ix_container_inv_gen`, `ix_container_inv`.
- `it := inode : ix it Type₀ -> it`, nested through the indexed container: `it_hmono`,
  `it_bo_small`.

`list (list T)` is not tested because it is outside the T2 class. `prod` is not tested: it is
non-recursive, so `block_noocc = true` and the environment reads `ind_sem`, not the lfp
fibre, and `heq` fails. A non-recursive variant of `container_inv_of_block` is needed
([g] about 200 lines).

The T4 tests went into the registered test file instead of a new file. The coverage tool's
EXTERNAL list is outside setmodel/, so a new opt-in test file would be reported [m].

## Premises still to discharge per instance

**Container (`container_inv_gen`):**
- decidable by computation: `hnp hpt hdP hPkn hQ hQl hbodies`.
- discharged by the plain-block machinery: `hnpars hpar hmono hΨ` (`ctor_mono_of_postel`,
  `blockΨ_mono_all`).
- semantic, per instance:
  - `hg`;
  - `hPin`/`hPout` (P's type is the universe);
  - `hlvl`;
  - `hfs` (free-field smallness; trivial when the only free fields are parameters);
  - `hqs`;
  - `hinv_n`/`hwa_n` (trivial for a constant level);
  - `heq` (by reflexivity for `block_base` environments).

**Nested block:**
- `ci` (from `container_inv_gen`);
- `hfs`;
- `hbodies` (computation);
- `hg0`;
- `hinv_n`/`hwa_n`;
- `hnp`/`hparams`;
- for `bo_small`: `hg0b`/`hnoocc`/`hlvl`.

**From typing** (unchanged from run 247): the link from `comparison_positive_argument`
(`acc_of_cpa` with `hred`/`hnest`, `red_sem`) is still an explicit hypothesis. No statement here
derives the nested data from a typing derivation.

## Gap to `typing`

The containers of `typing` are `All_local_env`, `All`, `prod`, `sigT` and others.
- `prod`/`sigT` are non-recursive (see T4). [g] Small work.
- `All`/`All_local_env` take a predicate parameter `P : A -> Type`, and their fields apply it
  (`P x`). The recursive parameter is then not of universe type, and `tApp (tRel P) x` is not
  a field kind here. The class needs function-typed recursive parameters (Θ over families
  `A -> 𝕍`). [g] 1,000-2,000 lines.
- The block appears under Π and inside applications, and `typing` has parameters and indices.
  T2 needs a block with no parameters and no indices. [g] 1,500 lines.
- The nested `block_ok_of` (T3 minimal change above).
- Overall [g]: 4,000-7,000 lines before `typing` itself can enter through generic machinery.
