# Run 254: deriving `shape_env` generically, design and first discharges

Base cb045454e, branch setmodel-m6. Tags: [m] measured, [i] inferred, [g] guess.

Landed: T0 (this note) and part of T2, in a NEW file
`theories/Mutual/ModelContOk.v`. It includes ModelContainerFam, sits off the
hot Include chain and is registered after ModelFamExt in `_RocqProject.in`.
Not landed: T1, the rest of T2 (`hPokF`, `hG1/hG2`, `Ds`), T3 and T4.
The reasons are in section 4.

## 1. T0: the induction and its invariant

### 1.1 The loaded statement

`env_model_wf_pos` asks for `shape_env univs retro decls`, and so does its
nested branch. At a block `(kn, mdecl) :: rest`, `shape_env` asks for
`GMB.nested_shape (g := genv_of rest) …`. Its two semantic fields are
`ctor_mono (block_base (genv_of rest) kn mdecl)` and the `ro_hX` smallness.
Both come from `qnested_ctor_mono` / `qnested_lfp_small` once every
container field has an `AccR` witness (`hacc`) and is small (`hfs`). A
container field `tInd ind' u' (… tRel …)` with `ind'` in `rest` gets these
from a `ccomp` of `g_ind (genv_of rest) ind'`, which is `qacc_cont` /
`qacc_fam` / `qacc_famN`. That `ccomp` is `container_inv_gen` /
`ccomp_fam_gen`, instantiated at the earlier block. Its premises in turn
mention `block_base (genv_of rest') kn' mdecl'` and need `genv_ok`, plus the
smallness of the containers used by *that* block.

So the induction along the env has to carry, besides `shape_env`, the
container data of every block already modelled:

```
Record cont_data := { cd_p1 : nat; cd_nq : nat; cd_m : nat;   (* positions, family arity *)
                      cd_nw : valuation -> nat }.             (* level of the sort *)
cont_env (g : genv) (cd : inductive -> option cont_data) : Type :=
  forall ind c, cd ind = Some c -> forall u v,
    ccomp (cd_nw c (subst_instance_valuation u v)) (g.(g_ind) ind u v)
          (mkfamN c.(cd_p1) (Ds_of c …) pc_of_m)            (* m = 1: mk1 / mkpos *)
  × (forall u v args, #|args| = arity -> small args -> g_ind ind u v args ∈ 𝕍 (cd_nw …)).
```

The second component is exactly the oracle `hok` of `fsmallb_sound` (§2.3).
The loaded statement is:

```
Theorem shape_cont_env : on_global_decls … decls -> nested_env_okb decls = true ->
  shape_env univs retro decls × cont_env (genv_of decls) (cd_of decls).
```

`cd_of` is computed by the same boolean that accepts the decls. The
corollary is `env_model_wf_pos (pc := pcuic_positivity_criterion)
comparison_positivity_sound`, with the `shape_env` hypothesis replaced by
`nested_env_okb decls = true`.

### 1.2 Establishing `cont_env` for a new block

These are the premises of `ccomp_fam_gen` (and of `container_inv_gen`).

| premise | source | status |
|---|---|---|
| `hnpars`, `hpar`, `hmono`, `hΨ` | syntactic: `cont_posb` (decidable let-free `postel`) | **landed** [m] |
| `hfs` | syntactic `fields_smallb ok skip`, plus the oracle `ok` from `cont_env` of `rest` | **landed** [m] |
| `hqs` | syntactic `qsortsb s0 Q` (prefix params are `tSort s0`, `s0` the block sort) + `lvl w s0 = nw w` | **landed** [m] |
| `hlvl`, `hPin/hPout` | `ind_sort` of each body = `s0`; the domain of the family param is `tSort s0` / a Pi to it | syntactic, trivial [i] |
| `hg : genv_ok gb` | `block_base_ok … (genv_of_ok _)` | free [m] |
| `hpt`, `hdP`, `hPkn`, `hQ*l`, `hbodies` | already decidable (`eq_refl` / `body_okF`) | free [m] |
| `hPokF` | the family domain is a Pi of `m` small sorts (`pi_app_small`, `pi_app2_small`) | needs a generic lemma over `m`, see §4 [i] |
| `Ds`, `hDs`, `Gidx`, `hG1`, `hG2` | the family domain, read from `dP.type` | needs `Ds` computed from the Pi telescope of `dP`, see §4 [i] |
| `heq` (block's `g_ind` is the fib of its lfp) | definitional in `genv_of` (`list_g_ind` is `reflexivity`) | free, as a lemma over `genv_of` [i] |

`on_inductive` is *not* needed for any of these. All of them are syntactic
checks on `mdecl` plus `genv_of_ok`. `on_inductive` is only used by
`GMB.block_ok_of` (onParams, onInductives, onNpars, arities), which already
takes it [i].

### 1.3 Preservation by later decls

`g_ind (genv_of ((kn', d) :: decls)) ind = g_ind (genv_of decls) ind` for
`ind` not in block `kn'`. This is `genv_agree` with `fun c => negb (kn' ==
c)`, used as in `tagree_noocc` / `gV_agree`. `ccomp` is a statement about
`g_ind … ind u v` only, so it transports along this pointwise equality
(rewrite `heq` before calling `ccomp_fam_gen`). Freshness `fresh_global kn'
decls` gives the side condition `inductive_mind ind <> kn'` [i].

### 1.4 `nested_okb`

Per block, it is the conjunction of:
- `cont_posb kn mdecl` (landed) when the block is itself declared a
  container, and `qsortsb`, `fields_smallb` for its container data;
- for its *own* `nested_shape`: every ctor field of every body is one of
  - a block-free term (`qacc_free`, small by `fields_smallb`),
  - `tRel`/`tInd kn` self (`qacc_self`),
  - `tInd ind' u' args` with `cd ind' = Some c` and the self occurrence at
    `cd_p1 c` (`qacc_cont` / `qacc_fam`, `qacc_famN` for `m >= 2`),
  - a family lambda (`qacc_fam2N`), `tConst` delta (`qacc_delta`), or a
    case on a variable (`qacc_case_var`), as in ModelFamExt;
- `ctor_kfree` (already decidable), `recarg_ok`, `rel_block`.

Soundness gives `GMB.nested_shape` through `qnested_ctor_mono` (field `hacc`
from the combinators) and `qnested_lfp_small` (the smallness of `ro_hX`).
The `hfs` of `QN` is `fields_smallb` with the oracle from `cont_env` [i].

## 2. T2 (landed part): `theories/Mutual/ModelContOk.v`, 289 lines [m]

### 2.1 Positivity by computation
```
Fixpoint mposb kn mdecl t : bool
Lemma mposb_sound kn mdecl t : forall Γ, mposb kn mdecl t -> mpos_arg kn mdecl Γ t.
Fixpoint postelb kn mdecl (n : nat) (T : list context_decl) (t : term) : bool
Lemma postelb_sound kn mdecl i n T t : postelb kn mdecl n T t -> postel kn mdecl i T t.
Definition cont_posb kn mdecl : bool :=
  (ind_npars =? context_assumptions ind_params) && params_nooccb kn mdecl && block_postelb kn mdecl.
Section ContPos. Context gb kn mdecl (hok : cont_posb kn mdecl).
Lemma cont_hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params).
Lemma cont_hpar R R' w : tagree (gV gb kn mdecl R) w (gV gb kn mdecl R') w (ptel mdecl).
Lemma cont_hmono : ctor_mono gb kn mdecl.
Lemma cont_hΨ R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
  vfam_le (blockΨ gb kn mdecl R) (blockΨ gb kn mdecl S).
```
This covers the let-free fragment of `postel`. `pt_def` (let in a ctor
telescope) is not covered [m].

### 2.2 Free-field smallness
```
Fixpoint fsmallb (ok : inductive -> nat -> bool) (t : term) : bool   (* tRel | tInd ok-arity small-args *)
Fixpoint fsmallb_sound … (hok : forall ind u args, ok ind #|args| ->
   (forall i, nth i args ∅ ∈ 𝕍 n) -> g_ind gb ind u w args ∈ 𝕍 n) t :
   forall γ, fsmallb ok t -> (forall m, γ m ∈ 𝕍 n) -> interp gb w γ t ∈ 𝕍 n.
Definition fields_smallb ok (skip : nat -> term -> bool) nq mdecl : bool
Lemma fields_hfsF gb nw ok kn mdecl p1 nq hok (hb : fields_smallb ok (skipF kn mdecl p1) nq mdecl) : <hfs of GenF>
Lemma fields_hfsG gb nw ok kn mdecl pk hok (hb : fields_smallb ok (skipG kn mdecl) pk mdecl) : <hfs of Gen>
```

### 2.3 Parameter-prefix smallness
```
Definition qsortsb (s0 : sort) (Q : list context_decl) : bool
Lemma qsorts_hqsF gb Q1 Q2 s0 nw (hl : forall w, lvl w s0 = nw w) (hp : is_propositional s0 = false)
  (h1 : qsortsb s0 Q1) (h2 : qsortsb s0 Q2) :
  forall w q1 q2, #|q1| = #|Q1| -> #|q2| = #|Q2| -> GqF gb Q1 Q2 w q1 q2 -> forall i, γF q1 q2 i ∈ 𝕍 (nw w).
Lemma qsorts_hqsG … : forall w qs, #|qs| = #|Q| -> Gq gb Q w qs -> forall i, γq qs i ∈ 𝕍 (nw w).
```

### 2.4 Test: the hand proofs became instances
In `tests/Mutual/ModelFamTests.v`, for list, All and the ALE copy:
- `X_hpos`/`X_hnpars`/`X_hpar`/`X_hmono`/`X_hΨ` became
  `X_posb : cont_posb X_kn X_mdecl` (`vm_compute`) plus four one-line
  definitions;
- `X_hfs` became `X_fsb` (`vm_compute`) plus `fields_hfsG`/`fields_hfsF`.
  The oracle is `list_ok ind n := (ind == list_ind) && (n =? 1)`, and
  `al_hok`/`ale_hok` come from `list_fib_small`;
- `X_hqs` became `qsorts_hq{s}G/F … eq_refl`.

The file shrank by 99 lines (45 added, 144 deleted) [m]. `list_container_inv_gen`,
`al_cc`, `ale_cc` and the knot tests are unchanged and still check [m].

## 3. Correction of R252

R252 said the nested branch of `shape_decl` is reachable only vacuously at
the production criterion. That is wrong. `pcuic_positivity_criterion :=
comparison_positivity_criterion (convSpec0 typing)` has `cpa_nested`, and
R253 compiled `list_rose_env_model_prod` at that criterion [m, R253].

## 4. Where it stopped and why

- **`hPokF`, `Ds`, `hG1`, `hG2`** (the rest of T2): these depend on the
  shape of the family-parameter domain. Today it is a Pi of `m` sorts
  (`m = 1`: All; `m = 2`: ALE copy with a *dependent* second domain
  `list A`). A generic version needs `Ds` computed from `dP.type` (Pi
  telescope interpretation) and a `pi_appN_small` over `m`. Estimate
  [g] 250-400 lines. Not started.
- **T1** (`case_side_conditions` ccomp with a container field): needs a
  GenF field kind "container applied to the family". Its `hacc` is
  `ccomp_comp` with `acc_pick`, and its smallness comes from the inner
  `cont_env` entry. [g] 300-600 lines (R253's estimate stands). Not started.
- **T3/T4**: they need §1.4's `nested_okb` soundness (a field classifier
  plus `qnested_*` instantiation per block) and the env induction of §1.1
  with the `genv_agree` transport of §1.3. [g] 1,500-2,500 lines. Not
  started. The milestone (env_model at `pcuic_positivity_criterion` from
  `on_global_decls` alone) is therefore NOT reached.
- **Remaining list for `typing`**: not measured. Measuring it needs
  `nested_okb` (T3) to exist; quoting the tests-long env alone does not
  answer the question.
