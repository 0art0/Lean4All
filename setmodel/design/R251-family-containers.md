# R251: `ccomp` for recursive containers with a family parameter

Run 251, 2026-12-12. Base d795540ea (run 250). Branch setmodel-m6.
Tags: [m] measured, [i] inferred, [g] guess.

## Summary

`container_inv_gen` (run 248) gives a `container_inv`, and so a `ccomp` through `ccomp_of_inv`, for a
container whose recursion goes through a *set* parameter (`list A`). This run proves the family
version. The container has one family parameter `P : forall (x1 .. xm), Type` that the fields use
as `P a1 .. am` (with the `ai` free of the block), plus recursive self fields, other parameters
before and after `P`, and indices. The result is a `ccomp` for `mkfamN`, the several-binder
`mkfam`, derived from the constructor telescopes alone. Every result is new: no existing statement
changed [m]. The new code is in two new files outside the hot Include chain:

- `theories/Mutual/ModelContainerFam.v` (1254 lines; includes `ModelNestedGen`);
- `tests/Mutual/ModelFamTests.v` (844 lines; registered in `_RocqTests.in` and in the EXTERNAL
  table of `tools/check-build-coverage.py`).

T3 is a GO [m] for the knot shape. `Tk Γ t` has a field `ALE (fun Γ' j => Tk Γ' j) Γ`, with a
two-argument family on an All_local_env-style container, plus a direct self field. It gets
`ctor_mono` through `qnested_ctor_mono`. What is still missing for the real `typing` block is
listed below.

## What landed (ModelContainerFam.v)

Set level:
- `lamN Ds f` (curried `lam`), `appN F l`, `inDs Ds l`. Lemmas `appN_lamN`,
  `in_appN_lamN : #|l| = #|Ds| -> z ∈ appN (lamN Ds f) l -> inDs Ds l ∧ z ∈ f l`.
- `Fof unpk Pv c := appN Pv (unpk c)`. `Fof_lamN` reads `Fof (lamN Ds (F ∘ pk)) c` as a guarded
  `F (pk (unpk c))`.
- `mkfamN p Ds pk F idx := firstn p idx ++ lamN (Ds idx) (fun l => F (pk l)) :: skipn p idx`.
  `mkfam_N : mkfam p q = mkfamN p (fun idx => [nth q idx ∅]) (hd ∅)` holds by `reflexivity`. So a
  `ccomp … (mkfamN p1 (fun _ idx => [nth 0 idx ∅]) (hd ∅))` feeds the existing `qacc_fam`
  unchanged (see `al_cc`).
- `insF p1 Pv idx`, `rmF p1 args` and their list lemmas.

`Section ContInvF` is the family version of ModelContainerInv's `ContInv`. It takes an abstract
joint operator `Θ w X Y`, where X is the family read through `Fof unpk Pv` and Y is the recursion.
The premises are abstract (`Pok`, `hshape`, `hag_in`, `hag_out`, …).
- `fib_lfp_NestF w Pv j idx : fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ≡
  { x ϵ NwF w Pv (AC.fcode j idx) ∣ leS p1 #|idx| ∧ Pok w (firstn p1 idx) Pv }`.
- `ccomp_famN … g ind j0 u v heq : let w := subst_instance_valuation u v in
  ccomp (nw w) (g.(g_ind) ind u v) (mkfamN p1 (Ds w) pk)`. Its premises:
  - `Ds w idx` has length m;
  - `Gidx w idx` is the typing of the other arguments, with
    `hG1/hG2 : TSp F -> (Gidx w idx <-> leS p1 #|idx| ∧ Pok w (firstn p1 idx) (lamN (Ds w idx) (F ∘ pk)))`.

`Section GenF` builds the operator from the constructor telescopes (the family `container_inv_gen`):
- `ptel mdecl = Q1 ++ dP :: Q2`, `#Q1 = p1`, `#Q2 = nq`, `ind_npars = p1 + S nq`. Q1 and Q2 are
  assumption-only and free of kn. `dP` is an assumption with `no_ind_occ kn` and is
  instance-invariant, but may mention Q1.
- Field views, at field depth k (the family is `tRel k`):
  - `fview k t = Some l`: `t` is a chain of `tApp` (non-propositional `sB`) over `tRel k`, with
    the free arguments `l`, `#l = m`. It reads `X (cX (pc (map interp l)))`.
  - `rviewF k t = Some (j', lc)`: `t = tInd (kn, j') ai l`, where the first p1 arguments are
    exactly the Q1 variables (`qv k p1`), argument p1 is `tRel k`, and the rest are free (so a
    non-uniform Q2 is allowed). It reads `{a ∈ bbnd (wa w) j' ∣ a ∈ Y (cY (fcode j' (map interp lc)))}`.
  - Any other field must be `free_t`.
- `body_okF`: non-propositional, no projections, constructors `ctor_okF` (decidable; closed by
  `vm_compute` in the tests).
- `PokF w q1 Pv := tsat gb w Q1 junk q1 ∧ Pv ∈ interp gb w (pushl (padF q1) junk) dP.type`.
- `ΘF_in`, `ΘF_out`, `ΘF_shape`, `ΘF_vagree`, `ΘF_wa`, `PokF_inv`, `PokF_wa`, `ΘF_bnd`, `ΦF_maps`,
  `ΦF_acc`.
- **`fib_lfp_famF w Pv j idx`** (the ≡ above with `NwF … ΘF`) and **`fib_lfp_small_famF w Pv j idx :
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ∈ 𝕍 (nw w)`**.
- **`ccomp_fam_gen gb kn mdecl p1 nq m pc Q1 Q2 upc hpc dP hnp hpt hdP hPkn hQ1 hQ1l hQ2 hQ2l
  hbodies hg hPu nw hlvl hfs hqs hnpars hpar hmono hΨ hinv_n hwa_n hunpc hPokF Ds hDs Gidx hG1 hG2
  g ind j0 u v heq : let w := subst_instance_valuation u v in ccomp (nw w) (g.(g_ind) ind u v)
  (mkfamN p1 (Ds w) pc)`**. The remaining premises are the semantic ones:
  - `hfs`: the free fields are small;
  - `hqs`: the parameter env is small;
  - `hPokF`: a typed family is small pointwise. This is the only premise that needs a domain
    argument, e.g. `pi_app_small` in the tests;
  - `hpc`/`hunpc`: `upc (pc vs) ≡ vs` for `#vs = m`, and `#(upc c) = m`. Use `hd ∅`/`[·]` for
    m = 1 and `enc`/`dec m` for m ≥ 2;
  - `hg`: `genv_ok gb`;
  - `hPu`: dP is instance-invariant;
  - `hmono`/`hΨ`/`hpar`: about the container block itself, discharged as for `list`;
  - `hG1`/`hG2`.

`Section QAcc2`: **`qacc_fam2`**. This is `qacc_fam` for a two-binder lambda
`tInd ic uc (l1 ++ tLambda D1 (tLambda D2 b) :: l2)` over a `ccomp … (mkfamN #|l1| Ds enc)` with
`Ds idx = [E1; E2]`, `interp γ D1 ≡ E1` and `∀ a, interp (scons a γ) D2 ≡ E2` (a non-dependent
second domain). Same conclusion shape as `qacc_fam`.

## Tests (ModelFamTests.v) [m]

- `al_cc w : ccomp 1 (g_ind al_g al_ind [] w) (mkfam 1 0)`: a real `All (A : Type1) (P : A -> Type1) :
  list A -> Type1` block (p1 = 1, m = 1, index `list A`). `al_small_any` covers any arguments.
- `t_hmono : ctor_mono t_g0 t_kn t_mdecl`: `T := c : forall l : list Type0, All Type0 (fun _ => T) l -> T`.
  It goes through `qacc_fam` with `cc := al_cc w` and then `qnested_ctor_mono`.
- `ti_hmono`: the indexed variant `Ti : list Type0 -> Type1 := c l (a : All Type0 (fun _ => Ti l) l)
  (r : Ti l) : Ti l`. Its family body is applied to a block index (close to O8) and it adds a
  direct self field.
- `ale_cc w : ccomp 1 (g_ind ale_g ale_ind [] w) (mkfamN 1 (ale_Ds _) enc)`. The block is a
  faithful small copy of All_local_env: `ALE (A) (P : list A -> A -> Type1) : list A -> Type1 := nil
  | cons Γ a : ALE Γ -> P Γ a -> ALE (a :: Γ)`, with m = 2 and P applied to the container's own
  index. `ale_small_any`.
- `tk_hmono : ctor_mono tk_g0 tk_kn tk_mdecl`. This is the T3 knot:
  `Tk : list Type0 -> Type0 -> Type1 := c Γ t (a : ALE Type0 (fun Γ' j => Tk Γ' j) Γ) (r : Tk Γ t) : Tk Γ t`,
  through `qacc_fam2` and `qnested_ctor_mono`.

## T2: coverage of the arity-2/3 containers

| container | shape | status |
|---|---|---|
| `All` | p1 = 1, m = 1 | covered [m] (`al_cc`) |
| `All2 (A B) (R : A -> B -> Type) : list A -> list B -> Type` | p1 = 2, m = 2, two indices | covered by the statement [i]; instance not written; the consumer needs `qacc_fam2` (exists) |
| `All2i (A B) (R : nat -> A -> B -> Type) (n : nat) : list A -> list B -> Type` (non-uniform n) | p1 = 2, nq = 1, m = 3, recursive arg `S n` free | statement covers it [i] (`rviewF` allows free non-uniform Q2 args); missing: `qacc_fam3` (or a generic `qacc_famN`) [i] |
| `All_local_env (P : context -> judgment -> Type) : context -> Type` | p1 = 0, m = 2, P applied to terms built from the index (`Γ ,, vass na t`, `j_vass na t`) | the small copy is covered [m] (`ale_cc`, p1 = 1). Side features not in the copy: (a) the record types `context_decl`/`judgment` and their constructors in the index and the family arguments (free terms, so `free_t` should accept them [i]); (b) the two constructors `cons_abs`/`cons_def` (several ctors are supported [i]); (c) p1 = 0 (supported by the statement, untested [i]); (d) `aname`/`term` as Q-free domains (`hfs` needs their smallness, which holds for any inductive data with a `fib_lfp_small` [i]). No lets in the telescopes. |
| `ctx_inst (typing : context -> term -> term -> Type) (Γ) : list term -> context -> Type` | p1 = 0, nq = 1 (Γ), m = 3, recursive index `subst_telescope [i] 0 Δ` (free) | statement covers it [i]; missing `qacc_fam3` [i]; the `def` constructor has no family field (fine) |

What the T1 statement does **not** cover:
- several family parameters at once (`case_side_conditions` has `wf_local_fun` and `typing`);
- a family instantiated by something other than a lambda, e.g. the unapplied block (O9). That needs
  an eta step, i.e. a `qacc_fam` variant for `tInd kn ai []` as the argument [g, about 100 lines];
- dependent domains between binders (`Ds` may depend on `idx`, but `qacc_fam2` assumes `D2`
  independent of the first bound variable). None of the PCUIC containers listed need it [i].

## T3 go/no-go for O2: GO for the knot shape [m]

`tk_hmono` shows that a block whose field is a family container over an All_local_env-style
container, with a two-argument lambda reaching back into the block, plus a direct self field, gets
`ctor_mono` from `qnested_ctor_mono` with no new machinery beyond `qacc_fam2`.

What still separates this from the real `typing` block (each item [i] unless marked):
1. The family argument in `typing` is `lift_typing typing Σ` (a `tConst` applied to the unapplied
   block), not a lambda. This needs either `qacc` through delta-unfolding of `tConst` (the QN
   operator reads `tConst` by `g_const`, which does not see the block) or a pre-unfolded copy, plus
   an eta step for the unapplied `tInd` [g, 200-400 lines].
2. `lift_typing` itself (O3): prod, sigT, and `option_default` = `tCase` on `j_term`. `qacc` for
   `tCase` is missing [g, 300-600 lines].
3. `qacc_fam3` / a generic `qacc_famN` for ctx_inst/All2i (O4/O6) [g, 100-200 lines; mechanical
   from `qacc_fam2`].
4. Several family params (O5 `case_side_conditions`) [g, 400-800 lines: ContInvF with a list of
   `Fof`s].
5. O9 eta (item 1) and O10's `All3`-like containers (`All2`-like statement, m = 3) [g].
6. `typing`'s own parameters: checker_flags and `Σ` are uniform; `Γ` is non-uniform. Recursive
   occurrences under binders change Γ, which is fine for `qacc_self` [i].
Overall to `ctor_mono typing` [g]: 1,500-2,500 lines.

## O1–O10 (update of the R249 table)

| # | shape | status |
|---|---|---|
| O1 | direct self | covered [m] (`qacc_self`, e.g. `ti_hmono`, `tk_hmono`) |
| O2 | `wf_local` = All_local_env with `lift_typing typing Σ` | covered in principle for a lambda family [m: `tk_hmono` on the copy]; not covered: `lift_typing` as `tConst` + eta (items 1, 2) |
| O3 | `lift_typing` (prod, sigT, option_default match) | partly: prod/sigT covered (R249); `tCase` not covered |
| O4 | `ctx_inst` | covered in principle by `ccomp_fam_gen` (p1 = 0, m = 3); needs `qacc_fam3` |
| O5 | `case_side_conditions` | not covered: several family params, non-recursive record |
| O6 | `All2i` 3-ary | covered in principle; needs `qacc_fam3` |
| O7 | `All_def_type_c`/`All_def_body_c` (All over a mfixpoint with a lambda family) | covered in principle as `All` instances [i] |
| O8 | `All (fun ob => on_obligation …)` with prod of two self fields | covered in principle: `ti_hmono` [m] covers All with an index-dependent self body; prod inside a family body needs `qacc_cont` within `qacc_fam`'s premise (both exist) [i] |
| O9 | `primitive_typing_hyps` (unapplied block as a parameter) | not covered: eta (item 1) |
| O10 | `convSpec0` | partly: All/All2 covered in principle; All3 needs m = 3 `qacc` |

## What else `nested_shape` needs for `typing` (R250 items)

- `ctor_kfree`: computable and likely holds [i] (R250).
- `recarg_ok`: computable [i].
- `rel_block`: probably holds [i] (R250).
- The `ro_hX` statement (smallness of the fib of `block_lfp` at `lvl`): `qnested_lfp_small` gives it
  once the `qacc` data exist, and `fib_lfp_small_famF` gives it for the family containers
  themselves [i].
- `env_model` of the rest and an `on_inductive` derivation (R250 (e)) [g, unchanged].

## Verification [m]

At 9a114ff60:
- make -j8 0, `make -f Makefile.rocq -q real-all` 0, make tests 0.
- Coverage lists no setmodel file.
- PA10/PANI identical.
- coredep 18/0, mutualdep 33/0, pipelinedep 75/218/0.
- Statement script: 0 edited, 0 changed, 0 missing.
- The root Consistency module/signature prints are identical to the r248 base tree.
- New files (o=120, user time, 3 rounds): ModelContainerFam 6.3 s, ModelFamTests 4.8 s.
- Existing files are not edited, so their perf is unchanged [i].
- Long tests exit 0 (1979 s).
- Native: not rerun, because the extraction closure is unchanged [i].

## Changed existing statements

None [m] (scripted comparison against d795540ea: 0 changed, 0 missing; no existing `.v` edited).
