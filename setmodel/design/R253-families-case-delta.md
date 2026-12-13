# Run 253: several families, variable-scrutinee case, delta, and the positivity question

Base 7a8b6b094, branch setmodel-m6. Tags: [m] measured, [i] inferred, [g] guess.

All Part A content is in a NEW file, `theories/Mutual/ModelFamExt.v`
(359 lines). It does `Include ModelContainerFam`, sits outside the hot
Include chain and is registered after ModelContainerFam in
`_RocqProject.in`. The tests are in a NEW file,
`tests/Mutual/ModelFamExtTests.v` (155 lines). That file is registered in
`_RocqTests.in` and as EXTERNAL in `tools/check-build-coverage.py`.
No existing statement changed: the statement script reports 0 edited,
0 changed, 0 missing [m]. A1-A3 share one commit, 0d5faf73a; see Deviations.

## A1 (item 5): two family parameters

This is the use side: a container whose family parameters sit at positions
p1 < p2 and both receive the block, through tagged codes.

```
Definition pk1 pk l := ⟨∅; pk l⟩.   Definition pk2 pk l := ⟨oneS; pk l⟩.
Definition mkfam2 p1 p2 Ds1 Ds2 (k1 k2 : list ZFSet -> ZFSet) F idx :=
  (* lamN (Ds1 idx) (F ∘ k1) inserted at p1, lamN (Ds2 idx) (F ∘ k2) at p2 *)
Lemma acc_pick n t F1 F2 A B1 B2 g1 g2 :   (* AccR of AC.pick t (F1 X) (F2 X) *)
Lemma pick_small n t a b : a ∈ 𝕍 n -> b ∈ 𝕍 n -> AC.pick t a b ∈ 𝕍 n.
Lemma Qop_ind X γ ic uc args : (inductive_mind ic == kn) = false ->
  Qop … γ (tInd ic uc args) ≡ g_ind ic uc w (map (Qop … γ) args).
Lemma qacc_fam2N (cc : ccomp n (g0.(g_ind) ic uc w) (mkfam2 #|l1| (#|l1| + S #|l2|) Ds1 Ds2 k1 k2))
    bs1 b1 bs2 b2 A2 B1 G1 B2 G2 :
  Forall (lbind_ok kn) bs1 -> doms_eq g0 w γ bs1 Es1 -> Forall (lbind_ok kn) bs2 -> doms_eq g0 w γ bs2 Es2 ->
  (forall c, AC.AccR n (fun X => Qop g0 kn mdecl w X (pushs (unpk1 c) γ) b1) A2 (B1 c) (G1 c)) ->
  (forall c, AC.AccR n (fun X => Qop g0 kn mdecl w X (pushs (unpk2 c) γ) b2) A2 (B2 c) (G2 c)) ->
  (forall c X, AC.TSp n X -> Qop … (pushs (unpk1 c) γ) b1 ∈ 𝕍 n) ->
  (forall c X, AC.TSp n X -> Qop … (pushs (unpk2 c) γ) b2 ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs1 b1 :: l2 ++ lams bs2 b2 :: l3)))
    (cc_A cc ⨯ A2)
    (cc_compB cc idx (fun c x => AC.pick (tg c) (B1 c x) (B2 c x)) (fun c x b => AC.pick (tg c) (G1 c x b) (G2 c x b)))
    (cc_compG cc idx (…same…) (…same…)).
```

The section premises are: l1, l2 and l3 block-free; `hDs1 : Ds1 idx = Es1` and
`hDs2`; `tg (k1 l) ≡ ∅` and `tg (k2 l) ≡ oneS`; and `unpk1 (k1 l) ≡ l` and
`unpk2 (k2 l) ≡ l` at the right lengths. The arities can differ. The test
`qacc_two_fams m1 m2` instantiates it with `pk1 enc`/`pk2 enc`, `pfst`,
`dec m1 ∘ psnd` and `dec m2 ∘ psnd` [m].

**Production side, not done.** A `ccomp` for `case_side_conditions` at
`mkfam2` cannot come from `ccomp_fam_gen`. GenF has exactly one family
parameter, and `kind_okF` rejects a field that is a nested container
applied to the (partially applied) family. The probe shows
`case_side_conditions` has 12 params, with family 1 (`wf_local_fun`) at
index 1 and family 2 (`typing`) at index 2. Its one constructor has the
field `wf_local_fun Σ (Γ,,,predctx)` and the field
`ctx_inst (typing Σ) Γ (pparams++indices) (rev …)` [m, probe]. It is
non-recursive, so its `ccomp` can be built by composition instead:
`ccomp_comp` of the `ctx_inst` ccomp inside a Σ-type over the free fields,
with the two families joined through `acc_pick`. That needs a GenF
variant whose "family field" may be a `ccomp` application. [g] 300-600 lines.

## A2 (item 4): `tCase` on a variable scrutinee

```
Lemma ctor_guard_uniq j k cv : ctor_guard j cv -> ctor_guard k cv -> j ≡ k.
Lemma case_sel_guard k cv vals : ctor_guard k cv -> k < #|vals| -> case_sel cv vals ≡ nth k vals ∅.
Lemma case_sel_elim (Q : SProp) cv vals x : x ∈ case_sel cv vals ->
  (forall k, ctor_guard k cv -> k < #|vals| -> Q) -> Q.
Definition br_env ci p c k br := ctx_env #|br.(bcontext)| (g0.(g_branch) ci.(ci_ind) k p.(puinst) w
  (map (interp g0 w γ) p.(pparams)) (interp g0 w γ c)) γ.
Lemma qacc_case_var ci p c brs A2 (B2 : nat -> ZFSet -> ZFSet) (g2 : nat -> ZFSet -> ZFSet -> ZFSet) :
  Sort.is_propositional p.(psort) = false -> no_ind_occ kn c = true ->
  forallb (no_ind_occ kn) p.(pparams) = true ->
  (forall k br, nth_error brs k = Some br -> ctor_guard k (interp g0 w γ c) ->
     AC.AccR n (fun X => Qop g0 kn mdecl w X (br_env ci p c k br) br.(bbody)) A2 (B2 k) (g2 k)) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tCase ci p c brs)) A2
    (fun x => case_sel (interp g0 w γ c) (mapi (fun k _ => B2 k x) brs))
    (fun x b => case_sel (interp g0 w γ c) (mapi (fun k _ => g2 k x b) brs)).
```

The scrutinee may be a variable. It only has to be block-free. The branch
premise is asked only for the branch whose guard holds of the scrutinee's
value, so it does not need to be uniform across branches. The test is
`qacc_option_default` [m]: `tCase` on `tRel 0` with `[None ↦ block-free;
Some x ↦ the block]` (the shape of `option_default` after delta), with
A = oneS via `acc_widen`/`qacc_self`.

## A3 (item 3): constants

```
Lemma qacc_delta c u na sA sB A B arg body Dc A2 B2 g2 :
  Sort.is_propositional sB = false -> no_ind_occ kn body = true ->
  (forall a, a ∈ Dc -> app (g0.(g_const) c u w) a ≡ interp g0 w (scons a γ) body) ->
  (forall X, AC.TSp n X -> Qop g0 kn mdecl w X γ arg ∈ Dc) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (body {0 := arg})) A2 B2 g2 ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tApp na sA sB A B (tConst c u) arg)) A2 B2 g2.
Lemma g_const_genv_of_lam c cb rest u v na sA sB D Bt body a :
  cb.(cst_body) = Some (tLambda na sA sB D Bt body) -> Sort.is_propositional sB = false ->
  a ∈ interp (genv_of rest) (subst_instance_valuation u v) (fun _ => ∅) D ->
  app ((genv_of ((c, ConstantDecl cb) :: rest)).(g_const) c u v) a ≡
  interp (genv_of rest) (subst_instance_valuation u v) (scons a (fun _ => ∅)) body.
Lemma g_const_genv_of_lam_fresh univs retro c cb rest u v na sA sB D Bt body a γ' :
  fresh_global c rest -> wfm (declared_name (mk_global_env univs rest retro)) 1 body ->
  cb.(cst_body) = Some (tLambda na sA sB D Bt body) -> Sort.is_propositional sB = false ->
  a ∈ interp (genv_of rest) (subst_instance_valuation u v) (fun _ => ∅) D ->
  app ((genv_of ((c, ConstantDecl cb) :: rest)).(g_const) c u v) a ≡
  interp (genv_of ((c, ConstantDecl cb) :: rest)) (subst_instance_valuation u v) (scons a γ') body.
Definition mkfamC2 p Hc Ds1 Ds2 pk F idx :=
  firstn p idx ++ lamN (Ds1 idx) (fun l1 => Hc (lamN (Ds2 idx) (fun l2 => F (pk (l1 ++ l2))))) :: skipn p idx.
Lemma qacc_famC2 Dc Hc (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamC2 #|l1| Hc Ds1 Ds2 pk)) c u na sA sB A B bs1 bs2 b A2 B2 g2 :
  Sort.is_propositional sB = false -> g0.(g_const) c u w ≡ lam Dc Hc ->
  (forall X, AC.TSp n X -> forall m1, #|m1| = #|Es1| ->
     lamN Es2 (fun m2 => Qop g0 kn mdecl w X (pushs (unpk (pk (m1 ++ m2))) γ) b) ∈ Dc) ->
  Forall (lbind_ok kn) bs1 -> doms_eq g0 w γ bs1 Es1 ->
  Forall (lbind_ok kn) bs2 -> (forall m1, #|m1| = #|Es1| -> doms_eq g0 w (pushs m1 γ) bs2 Es2) ->
  (forall c, AC.AccR n (fun X => ΨN g0 kn mdecl w γ unpk b X c) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> ΨN g0 kn mdecl w γ unpk b X c ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ
      (tInd ic uc (l1 ++ lams bs1 (tApp na sA sB A B (tConst c u) (lams bs2 b)) :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
```

`qacc_famC2` is the real `wf_local` shape. The probe shows that the
`convSpec0`/`typing` field is
`All_local_env (fun Γ => lift_typing0 (typing Σ Γ)) Γ`: the constant sits
under the outer binder and is eta-reduced over the judgment [m, probe].
R252's `qacc_famC` has the constant at the top, so it does not fit.
Tests [m]:
- `qacc_wf_local_shape`: 1 outer binder, the constant, 2 inner binders,
  codes `enc`/`dec 3`;
- `idc_value`/`qacc_idc`: an identity constant declared through
  `genv_of`, then `qacc_delta`.

**What the real constants need.** The probe gives these bodies:
- `lift_typing0` = `fun T => lift_sorting T (fun t s => T t (tSort s))`;
- `lift_sorting` = 3 lambdas, then `prod (option_default … (j_term j) unit) (sigT …)`, plus `option_default`s on `j_univ`/`j_rel` and a Box;
- `option_default` is a separate constant applied to a variable scrutinee [m, probe].

`lam Dc Hc` for `lift_typing0` is `g_const_genv_of_lam(_fresh)`, given
two hypotheses on the environment:
- (H1) `fresh_global c rest` and `wfm (declared_name …) 1 body`. These are
  syntactic and decidable [i].
- (H2) the universe valuation. `qacc_delta`/`qacc_famC2` read `g_const c u w`
  at the block's valuation `w`, while `genv_of` gives the body at
  `subst_instance_valuation u w`. The two agree when the constant is
  monomorphic, or when `u` maps its levels to themselves under `w`
  (`interp_agree`/`vagree`) [i]. `lift_typing0`/`lift_sorting`/`option_default`
  are polymorphic in the cache [m, probe: `prod`/`sigT`/`option` have
  2-3 levels]. The needed statement is
  `vagree (subst_instance_valuation u w) w body`, where `u` is the
  instance at the use site (the levels of `typing`'s own declaration).
  Not proved.

Then `lift_sorting`'s body goes through `qacc_delta` (twice, for
`lift_typing0` and then `lift_sorting`). Then `AC.acc_prod`/`acc_sigma`
handle prod/sigT, and `qacc_case_var` handles `option_default` after one
more `qacc_delta`. The `Box` field is a block-free proposition, handled by
`qacc_free` [i]. A direct instance on the elaborated typing env was not
attempted.

## A4 (item 6): real container `ccomp`s

| container | params (p1, nq, m) [m, probe] | status |
|---|---|---|
| `All` | p1=1, m=1, monomorphic | done on a faithful copy (`al_cc`, R251) [m]; real instance not done |
| `All2` | p1=2, m=2 | fits GenF syntactically [i]; no instance |
| `All2i` | p1=2, nq=1 (`S n` in the recursive call, free), m=3 | fits GenF [i]; no instance |
| `ctx_inst` | p1=0, nq=1, m=3, 2 ctors | fits GenF [i]; no instance |
| `conv_ctx_inst` | p1=0, nq=1, m=4 | fits GenF [i]; no instance |
| `All_local_env` | p1=0, m=2, nil/cons_abs/cons_def; field `P Γ (judgment_ …)` | copy done (`ale_cc`, R251) [m]; the real one fits GenF [i]: the family arguments are block-free constructor applications of `judgment_` |
| `All3` | not in the cache | n/a |

**Common obstacle.** `ccomp_fam_gen`'s semantic premises (`hnpars`,
`hpar`, `hmono`, `hΨ`, `hPokF`, `hfs`, `hqs`, `Gidx`/`hG1`/`hG2`, about 160
lines for `ale_cc`) must be stated over `g := genv_of rest` of an
environment that contains the container and its dependencies (`context_decl`,
`judgment`, `term`, …). The only such environment is the elaborated one
(`el_rest_b`, tests/Nested/NestedMvpElabTests.v: about 20 s and 1.1 GB to
build), and no test has its `genv` model or the facts above about its
`g_ind`. Smallness (`hfs`/`hqs`) for `term`/`aname`-valued domains needs
universe levels in that model. [g] 150-250 lines per container once the
env model is available, plus [g] 300-500 lines to expose that model.

## Part B: which positivity criterion

Prototype (not in the tree): `design/r253/B1.v.txt` (35 lines),
`design/r253/build.sh.txt`. It compiled [m].

**Finding (corrects R252 §A2).** The production criterion is
`pcuic_positivity_criterion := comparison_positivity_criterion (convSpec0 typing)`
(PCUICPositivityDefault.v; `prod_is_comparison` is `reflexivity` [m]).
Its argument relation has a nesting rule, `cpa_nested`. So at the
production criterion, `on_inductive` is NOT false for a nested block, and
the nested branch of `GMB.shape_decl` is reachable as it is:
`comparison_positivity_sound` is proved there with the existing instance
`pcuic_positivity_shape`. The prototype proves

```
Theorem list_rose_env_model_prod {cf} {gc} {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  on_global_decls (pc := pcuic_positivity_criterion) (lift_typing typing) r_univs Retroknowledge.empty
    [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)] ->
  env_model (mk_global_env r_univs [(rose_kn, …); (list_kn, …)] Retroknowledge.empty).
```

as `list_rose_env_model_wf (pc := pcuic_positivity_criterion)
comparison_positivity_sound`. Its Print Assumptions (inside the functor)
lists the primitive-type axioms and the `Z`/`C` functor fields (`ZF…`, choice)
only [m]. The `positivity_sound` premise is therefore
discharged for rose-through-list. What remains is the `on_global_decls`
derivation (item 2).

Both uses of `psh_ctor` already have `plain_positivity` in scope
(`GMB.block_ok_of` plain branch, ModelBlocks.v l.297;
`ro_hpos` in `Section Plain` of ModelRelBlock.v l.2174) [m, read].

**(b) psh_ctor restricted to plain blocks: NO-GO (not needed).** It would
change:
- the `PositivityShape` class: `psh_ctor` gains `plain_positivity kn md ->`, and PositivityShape.v imports SupportedSpec;
- the instance `pcuic_positivity_shape` (proof: ignore the premise);
- the two use sites (pass `hpp`).

These statements would not change: `positivity_sound`,
`comparison_positivity_sound` (same type, weaker class), the public
theorems, and PA10/PANI/root PA [i]. Size [g] 10 lines. It only helps a
criterion other than the production one, such as
`nested_positivity_criterion`. That criterion would additionally need an
npa→cpa conversion under `plain_positivity`: `abstract_nested_constructor Σ`
versus `comparison_abstract_nested_constructor (Σ.1, univs)`, and
`npa_reduction` followed by `npa_nested` cannot be refuted from
`prod_ind_shape` alone. [g] 150-400 lines.

**(a) induction on the positivity derivation gives `nested_shape`.** This
is the remaining step if `shape_env` is to be derived rather than
supplied. Its premises, per `cpa_nested` node:
1. an env-level container invariant: every declared single-body container
   `ind` with `nested_indices_nonrecursive` has a `ccomp` at its recursive
   parameters (`ccomp_of_inv`/`ccomp_fam_gen` per declaration of `genv_of rest`);
2. `red_sem`: `positivity_red Σ Γ t t'` preserves `interp` (R244);
3. the marker abstraction: the semantics of
   `comparison_abstract_nested_constructor` (container constructors with the
   recursive head replaced by a fresh marker) agrees with the container's
   `ind_sem`;
4. `ctor_kfree` and `recarg_ok`, which are computed and decidable [i].

Not attempted [g 800-1,500 lines]. Hypotheses that stay:
- the `on_global_decls` derivation at the production criterion for each nested block;
- `shape_env` (`GMB.nested_shape` per nested block), unless (a) is done.

## O1-O10 (update of R252)

| | occurrence | status after R253 |
|---|---|---|
| O1 | direct self | covered [m] |
| O2 | `wf_local` = `All_local_env (fun Γ => lift_typing0 (typing Σ Γ))` | shape covered by `qacc_famC2` [m on the shape]; needs `g_const lift_typing0 ≡ lam Dc Hc` (H1, H2) and the real `ale` ccomp |
| O3 | `lift_typing` body | prod/sigT [m]; `option_default` via `qacc_delta` + `qacc_case_var` [m on a copy]; real constants need H2 |
| O4 | `ctx_inst` | in principle [m on abstract ccomp]; real ccomp blocked on the env model |
| O5 | `case_side_conditions` | use side `qacc_fam2N` [m]; production ccomp needs a ccomp-in-field GenF variant |
| O6 | `All2i` | as O4 |
| O7 | `All_def_type_c`/`All_def_body_c` | in principle as All [i] |
| O8 | `All on_obligation` | in principle [i] |
| O9 | `primitive_typing_hyps` eta | `lams`/`qacc_famC`/`qacc_famC2` [i]; no instance |
| O10 | `convSpec0` | All/All2 in principle; `All_local_env` part as O2 [i] |

## Remaining for accepting `typing` (exact list)

1. `on_global_decls` derivations at the production criterion for
   nested blocks (`cpa_nested` witnesses), or a checker producing them.
   [g] large.
2. The (a) bridge, positivity derivation ⇒ `nested_shape`, with premises
   1-3 above, or else `nested_shape` supplied per block. [g] 800-1,500.
3. H2 (the universe valuation of the polymorphic `lift_typing0`/`lift_sorting`/`option_default`
   at the block's instance) and H1 on the elaborated env. [g] 100-300.
4. A `genv` model of the elaborated typing env prefix, with `g_ind` facts
   for the containers. [g] 300-500.
5. Real `ccomp`s for `All`/`All2`/`All2i`/`ctx_inst`/`conv_ctx_inst`/`All_local_env`
   on that model. [g] 150-250 each.
6. `case_side_conditions`/`case_branch_typing` production `ccomp`: a GenF
   variant with a container application as a field. [g] 300-600.
7. (Not started, by the brief.) `nested_shape` for `typing`. It needs
   items 3-6 (the `qacc_*` field lemmas then cover every field [i]) and,
   per field, the smallness premises. [g] 1,500-3,000.

## Deviations

- A1-A3 landed as ONE commit (0d5faf73a), not one per task: they share
  one new file built and verified together. Full verification ran on that
  commit.
- A4 has no new code: it is a table of obstacles.
- `qacc_case_var` (theory) has the same name as a test lemma in
  ModelFamTests.v. There is no clash, because ModelFamTests does not include
  ModelFamExt [m: tests build].

## Verification

Commit 0d5faf73a [m]:
- `make -j8` exits 0;
- `make -f Makefile.rocq -q real-all` exits 0;
- `make -j8 tests` exits 0;
- coverage lists no setmodel file;
- PA10 and PANI are identical to their references;
- root Consistency Check+PA is identical (1878 lines);
- coredep 18/0, mutualdep 34/0, pipelinedep 75/218/0;
- the statement script reports 0 edited, 0 changed, 0 missing.

Perf: no existing .v was edited, so existing files are unchanged [i]. New
files at o=120 [m]: ModelFamExt 5.45 s real, ModelFamExtTests 5.04 s
real. Native: not rerun, because the extraction closure is unchanged
(the new files are outside it) [i].
