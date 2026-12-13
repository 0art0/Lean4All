# R255: nested shapes and container data from booleans (run 255)

Base 54ce93305 (run 254 docs). Commits: 1a1292fe8 (T2), d44e34a41 (T3+T4, milestone),
ca22cdcab (hand proofs deleted), then T5 and these docs.

## T2: the generic family container (`theories/Mutual/ModelContAuto.v`, new, outside the hot chain)

- Pi telescope of the family domain: `lowr`, `prod_okb s0 s1 s2` (product sort of a family domain is
  `super s0`, the binder sort is `s0` or `super s0`), `pi_okb ok s0 i t`, `pidoms i t`, Section PiTel
  (`pi_dom_eq`, `pi_dom_small`, `pi_tel_small`, `pi_tel_typ`, `pi_tel_lam`).
- `famc_okb kn mdecl p1 nq ok s0` (15 conjuncts: npars and ptel length, let-free `dP`, `dP` free of
  `kn`, `free_tel` of `Q1`/`Q2`, `body_okF` and `ind_sort == s0` on all bodies, `dP@[ai] == dP`,
  `subst_instance_sort ai s0 == s0`, non-Prop `s0`, `cont_posb`, `fields_smallb ok (skipF ..)`,
  `qsortsb s0` on `Q1`/`Q2`, `pi_okb ok s0 0 dP.type`). From it every premise of `ccomp_fam_gen`
  is derived: `famc_hpt`, `famc_hQ1l/hQ2l`, `famc_hlvl`, `famc_hinv`, `famc_hwa`, `famc_hpc`,
  `famc_hqs`, and (given `hok`) `famc_hPokF`, `famc_hDs`, `famc_hG1`, `famc_hG2` with
  `famDs w idx := map (interp gb w (pushl (padF p1 (firstn p1 idx)) junk)) (pidoms 0 dP.type)`,
  `famGidx w idx := leS p1 #|idx| ∧ tsat gb w Q1 junk (firstn p1 idx)`, `pc = enc`, `upc = dec m`.
- One theorem per generator:
  - `fam_ccomp gb kn mdecl p1 nq ok s0 hb hok hg g ind j0 u v heq :
     ccomp (lvl (sub u v) s0) (g.(g_ind) ind u v) (mkfamN p1 (famDs (sub u v)) enc)`;
    `fam_small w Pv j idx : fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ∈ 𝕍 (lvl w s0)`.
  - `genc_okb kn mdecl pk ok s0` (single sort parameter) and
    `gen_container_inv gb kn mdecl pk ok s0 hb hok hg g ind j0 u v heq : container_inv (lvl (sub u v) s0) g ind u v`,
    `gen_small`.
  - heq packaged: `block_heq` (`ind_of` is the fibre when `block_noocc = false`), and the env forms
    `fam_ccomp_env`, `gen_container_env`, `gen_small_env`, `fam_small_env` over
    `genv_of ((kn, InductiveDecl mdecl) :: rest)` where `hok` is stated over `genv_of rest`.
- Instances in tests/Mutual/ModelFamTests.v Section AutoTests: `list_ci_auto`, `list_hok_auto`,
  `al_cc_auto`, `ale_cc_auto`, `ale_small_auto` (each a single application + `vm_compute` of the boolean).

## T3+T4: `nested_okb`, `cont_env`, `shape_env_auto`, `env_model_wf_nested`

`theories/Mutual/ModelNestedAuto.v` (new, Mutual layer, outside the hot chain):
- `centry {ce_kn; ce_md; ce_p1; ce_nq; ce_s0}`, `ce_lookup`, `ce_okb cs s0 ind n` (arity oracle:
  registered, `p1 < n`, same closed sort).
- `cont_ok g c : Type := {co_g; co_cc : ∀ j u v, ccomp (lvl (sub u v) ce_s0) (g_ind g (mkInd ce_kn j) u v)
  (mkfamN ce_p1 (famDs co_g ce_md ce_p1 ce_s0 (sub u v)) enc); co_small; co_doms}`;
  `cont_env g cs` (product over `cs`), `ce_get`, `ce_ok_small`.
- Preservation: `ccomp_transp`, `ce_freshb kn c` (fresh name and the domains are `wfm` without `kn`),
  `cont_ok_transp`, `cont_env_transp`, `step_agree_ne`, `base_agree_ne`, `genv_of_step`.
- Field classes (Section Block `g0 kn mdecl cs hcs s0`): `selfb` (self occurrence at the abstract
  instance with `kn`-free args), `contb` (`tInd ic uc (l1 ++ lams bs b :: l2)` with `ic` registered,
  `b` self, binder domains equal to the lifted registered domains, `domsb`), `freeb` (`kn`-free and
  `fsmall2b`: tRel, tSort of sort `super s0`, tInd through the oracle). Generic `Qop_famP`,
  `qacc_famP`, `qsmall_famP`, `cfb_acc`, `cfb_small`, `field_acc`, `field_small`.
- `block_okb kn mdecl cs s0`, `block_ctor_mono : ctor_mono g0 kn mdecl`, `block_small`.
- Establishment: `reg_okb`, `reg_find`, `reg_of` (first `p1` that passes `famc_okb`), `cs_of decls`,
  `cont_okb decls` (freshness of later names), `reg_cont`, `cs_env : cont_okb decls -> cont_env (genv_of decls) (cs_of decls)`.

`theories/Mutual/Instance/ModelNestedShape.v` (new, Instance layer, after SupportedDec):
- `recarg_okb` / `recarg_okb_spec`, `kfree_from(_spec)`, `mono_univsb`,
  `nested_okb cs kn mdecl := rel_blockb && block_okb kn mdecl cs (blk_sort mdecl) && all sorts equal &&
  mono_univsb && kfree_from kn mdecl 0 bodies && recarg_okb`.
- `Theorem nested_shape_auto univs retro rest kn mdecl : cont_okb ((kn, InductiveDecl mdecl) :: rest) ->
   nested_okb (cs_of rest) kn mdecl -> GMB.nested_shape (g:=genv_of rest) univs retro kn mdecl rest.`
- `nested_env_okb decls` (per inductive: `supported_declb && sprop_elim_proofsb && (plain_positivityb || nested_okb (cs_of rest) kn mdecl)`).
- `Theorem shape_env_auto univs retro decls : cont_okb decls -> nested_env_okb decls -> shape_env univs retro decls.`
- `Theorem env_model_wf_nested {cf gc pc pst gcc gsh psh} P univs retro decls : retro = Retroknowledge.empty -> hval ->
   on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
   cont_okb decls -> nested_env_okb decls -> axioms_ok P decls -> env_model (mk_global_env univs decls retro).`

The shape data is the pair of booleans `cont_okb`/`nested_env_okb`, closed by `vm_compute`; the
loaded induction `shape_cont_env` of the R254 design is realised as `cs_env` (cont_env) plus
`shape_env_auto` (shape_env), both by structural recursion on `decls`.

MILESTONE (tests/Mutual/ModelNestedShapeTests.v, new): `rose_shape_auto`, `tk_shape_auto`,
`list_rose_env_model_auto`, `list_ale_tk_env_model_auto` (any criterion with the shape classes),
and `list_rose_env_model_pcuic`, `list_ale_tk_env_model_pcuic` at `pcuic_positivity_criterion`:
premise `on_global_decls (lift_typing typing) r_univs Retroknowledge.empty env` only.
`Print Assumptions list_ale_tk_env_model_pcuic`: the ZF functor parameters and the primitive
Int63/Float/String axioms only.

Restrictions (decisions): blocks checked by `nested_okb` must be monomorphic (`mono_univsb`), all
bodies share one closed sort `s0`, registered containers need closed sorts and are used at any
instance whose sort is closed; parameters of a nested block are small (`qsortsb s0 (ptel)`).

## T5: the typing environment (measured; archive `design/r255/`)

`design/r255/TyMeas.v.txt` (compiled with `-Q tests-long ""` after `long-test-typing` prerequisites)
classifies every inductive of `tyenv := (kn, InductiveDecl md) :: rest` of TypingAcceptanceDefs.
- 992 declarations, 112 inductive blocks: 109 PLAIN, 0 NESTED-OK, 3 NESTED-FAIL:
  `term`, `convSpec0`, `typing` (`TyMeas-summary.txt`, `TyMeas-blocks.out.txt`).
- `cs_of tyenv = []`: no container is registered. Per container (`TyMeas-containers.out.txt`):
  `list` fails only `pi_okb`; `option`, `prod` also are not recursive (`block_noocc`); `All`,
  `All2`, `All2i`, `ctx_inst`, `All_local_env` fail `fields_smallb`/`Q-sorts`/`pi_okb` (and for
  some `p1` also `body_okF`, `Q-free_tel`).
- Cause (`TyMeas-list-All.out.txt`): the elaborated containers are universe polymorphic
  (`list` : `Polymorphic_ctx [u]`, param `Type@{u}`, sort `max(Set,u)`), or carry several global
  levels (`All` : param `Type@{All_Forall.77}`, family `Type@{.77} -> Type@{.78}`, sort
  `max(Set,.77,.78)`). The single-sort discipline (`ind_sort == s0`, `qsortsb s0`,
  `prod_okb`) and `subst_instance_sort ai s0 == s0` reject them before any field class is reached.
- Field classes failing in the three nested blocks: `cont-unregistered` (3: follows from the above),
  `occ:app` (3: the block applied under `tApp`, e.g. through a constant or a family variable),
  `free-notsmall:const/ind/app` (3), `free-notsmall:prod` (convSpec0), `qbody` and `param-sorts`
  (typing, convSpec0).

Next step [g]: replace the single sort `s0` by a level function: sort of `dP` and `Q*` at most the
block sort under `lvl`, `lvl` monotone in the valuation, `ind_sort` compared by `leq_sort`; then
polymorphic containers (`u = ai` with `lvl (sub u v)`), then `occ:app` (delta via `qacc_delta`,
families via `qacc_fam2N`) and `case_side_conditions` (T1).

## T1

Not landed (see the run-255 handoff block).
