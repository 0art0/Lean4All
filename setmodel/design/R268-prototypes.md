# Set-model run 268: prototypes for the three remaining obstacles (out of tree)

Base 91b6bf5ea. No change to `theories/` or `tests/`. The scratch files are compiled against the
built tree with the Makefile flags (`design/r268/c.sh.txt`) and archived as `design/r268/*.v.txt`
with their compile logs. None contains Admitted/admit/Axiom/Parameter/fuel [m]. Counts are
unchanged [m]: typing 221/229, convSpec0 655/661, term 63/63.
Tags: [m] measured or compiled, [i] inferred, [g] guess.

## Q1 multi-position: GO (abstract), with the extra hypothesis identified

File `r268/Q1a.v.txt` (Section Diag, `G : (ZFSet->ZFSet) -> (ZFSet->ZFSet) -> ZFSet`).

* GO [m], Qed:
```
Lemma acc_diag A1 B1 g1 A2 B2 g2 :
  (forall Y, TSp n Y -> AccR n (fun X => G X Y) A1 B1 g1) ->
  (forall X, TSp n X -> AccR n (fun Y => G X Y) A2 B2 g2) ->
  AccR n (fun X => G X X) (tsumS A1 A2) (fun x => tinj (B1 x) (B2 x))
    (fun x p => pick (pfst p) (g1 x (psnd p)) (g2 x (psnd p))).
Lemma maps_diag : (forall X Y, TSp n X -> TSp n Y -> G X Y ∈ 𝕍 n) ->
  forall X, TSp n X -> G X X ∈ 𝕍 n.
```
  Proof: the closure first goes through position 1 with the other position at the old `X`
  (`x ∈ G X' X`), then through position 2 at `X'`. The (monotone + accessible + small)
  statement the block check consumes is `AccR` on the diagonal plus `Maps`. `field_acc` and
  `fkind_ok.ko_acc` use `AccR`, `field_small` and `ko_small` use `Maps`, and monotonicity is
  `AccR_mono`.
* **The extra hypothesis is UNIFORMITY**: each single-position entry's `B`/`g` must not depend on
  the value at the other position. Run 267's GenF entries do not satisfy it syntactically.
  `cg_B idx` reads the other position's value through the code `fcode j idx = ⟨tag j; enc idx⟩`
  (`famN_B`, `Bmu` at that code).
* Without uniformity, attempt 1 is the NO-GO for "a joint entry from two GenF entries with nothing
  else" [m]. This is `acc_diag_nonuniform` (Abort), and its verbatim open goal is
```
  hB1 : B1 X x ⊂ A1
  hg1 : forall b : ZFSet, b ∈ B1 X x -> InT X (g1 X x b)
  hc1 : forall X', TSp n X' -> (forall b, b ∈ B1 X x -> InT X' (g1 X x b)) -> x ∈ G X' X
  ============================
  B1 Y0 x ⊂ A1
```
  Counter-argument [i]: `AccR` data must be fixed before `X`. The entry at `Y0` constrains only
  elements of `G · Y0`, and `x ∈ G X X` need not lie in `G X Y0`, so nothing relates
  `B1 Y0 x` to `x`.
* Attempt 2 [i], not compiled: route the diagonal through `acc_comp`/`ccomp_comp` with
  `Ψ X = (X,X)` tagged. It needs `AccC` of the container jointly in the tagged pair of families,
  which is exactly the 2-position GenF of option (b). This is circular, so it is no shortcut.
* Attempt 3 GO [m], Qed: non-recursive containers read semantically. Their uniform data come
  from the image of a product:
```
Lemma acc_img F A B g (e d : ZFSet -> ZFSet) :
  (forall x, d (e x) ≡ x) -> (forall x y, x ≡ y -> d x ≡ d y) ->
  AccR n F A B g -> AccR n (fun X => repl (F X) e) A (fun y => B (d y)) (fun y => g (d y)).
Lemma acc_diag_prod_img F1 A1 B1 g1 F2 A2 B2 g2 (e d : ZFSet -> ZFSet) :
  (forall x, d (e x) ≡ x) -> (forall x y, x ≡ y -> d x ≡ d y) ->
  AccR n F1 A1 B1 g1 -> AccR n F2 A2 B2 g2 ->
  AccR n (fun X => repl (F1 X ⨯ F2 X) e) (tsumS A1 A2)
    (fun y => tinj (B1 (pfst (d y))) (B2 (psnd (d y))))
    (fun y p => pick (pfst p) (g1 (pfst (d y)) (psnd p)) (g2 (psnd (d y)) (psnd p))).
```
  For `sigT` the same holds with `acc_sigma` (dependent second component) in place of `acc_prod` [i].
  The equation from the real `prod` interpretation to this image is not proved here.
  `in_ind_sem_v` (Mutual/ModelRecursive.v:519) characterizes membership in `ind_sem_v` as
  `is_ctor_val`, i.e. `x ≡ ⟨tag 0; enc [a;b]⟩` with `tsat` of the constructor telescope. For
  `prod` that is `a ∈ A ∧ b ∈ B`, so the image equation should follow (`acc_transfer` suffices;
  an equation is not needed) [i].
* **Recommendation [i]: "variant entries" for the non-recursive containers** (prod, sigT, and
  the others listed in R267), proved by `acc_img` + `acc_prod`/`acc_sigma`/`acc_tagsum`.
  Do NOT build a list-of-positions GenF. In every one of the 14 measured shapes the family occurs
  at two positions only inside `prod`/`sigT` (see the table). The recursive containers (`All2`,
  `All`, `All3`, `All2i`) are only ever reached at a single position, with their inner body
  carrying the multi-position `prod`.

## Q2 unfolding under a container binder: GO (β, ζ kinds; ι equation)

File `r268/Q2b.v.txt` (`Include ModelContKind`; Section Spine over a generic inner kind
`hi : fkind_ok gb kn mdecl upc H nw ib iF iA iB ig`).

* Semantics [m]. `app` of a `lam` outside its domain is empty, so a redex is the body restricted
  by a family-independent guard. This is an equation; the inclusion `app_lam_sub` is not needed:
```
Lemma q_app_guard F (Q : SProp) a : app ({ z ϵ F ∣ Q }) a ≡ { y ϵ app F a ∣ Q }.
Lemma q_app_lam_eq A f a : app (lam A f) a ≡ { y ϵ f a ∣ a ∈ A }.
Lemma lamsI_apps w bs : forall γ f avs, #|bs| = #|avs| ->
  q_appsS (lamsI g0 kn mdecl w γ bs f) avs ≡ { y ϵ f (pushs avs γ) ∣ q_dguard w γ bs avs }.
Lemma interp_mkst g w γ h stk : forallb q_snp stk ->
  interp g w γ (mkst h stk) ≡ q_appsS (interp g w γ h) (map (fun n => interp g w γ (q_sarg n)) stk).
```
* The β-spine kind [m]: `t = Up?(mkst (lams bs b) stk)` with `#|bs| = #|stk|`, args and domains
  `free_t`, and `ib (k+#|bs|) b`.
  `βF w Z γ k t = q_appsS (lamsI … (fun γ1 => iF w Z γ1 (k+#|bs|) b)) (βavs w γ stk)`, with
  `βA/βB/βg` = inner data at `pushs avs γ`.
```
Lemma β_ok : fkind_ok gb kn mdecl upc H nw βb βF βA βB βg.
```
  All six fields are closed.
  * `ko_acc`: `AccR_ext_T` + `acc_guard`, because the guard is independent of `X`.
  * `ko_small`: `comp_small`.
  * `ko_A`: inner.
  * `ko_ag`: `lamsI_gV` + `IR_gV` on the args.
  * `ko_v` / `ko_wa`: `lamsI_IR` + `IR_vagree` / `IR_wa`.

  This answers G1's goal `interp g w γ a ∈ interp g w γ A'`: it never needs to be proved,
  because it becomes the guard.
* ζ [m]. `interp (tLetIn …) = interp (scons (interp b) γ) t` holds by `reflexivity`
  (`zeta_eq`). Kind:
```
Lemma ζ_ok : fkind_ok gb kn mdecl upc H nw ζb ζF ζA ζB ζg.
```
  with `ζb k t := strip_up t = tLetIn _ _ b _ t' _ ∧ free_t k b ∧ ib (S k) t'`.
* ι [m], an equation with no guard when the scrutinee's value carries tag `k`:
```
Lemma iota_eq g v γ ci (p : predicate term) ind k u args brs br e :
  Sort.is_propositional p.(psort) = false ->
  g.(g_ctor) ind k u v (map (interp g v γ) args) ≡ ⟨ tag k ; e ⟩ ->
  nth_error brs k = Some br ->
  interp g v γ (tCase ci p (tConstruct ind k u args) brs) ≡
  interp g v (ctx_env #|br.(bcontext)| (g.(g_branch) ci.(ci_ind) k p.(puinst) v
      (map (interp g v γ) p.(pparams)) ⟨ tag k ; e ⟩) γ) br.(bbody).
```
  The hypothesis on `g_ctor` holds for `ctor_sem` (`ctor_val idecl k bs = ⟨tag k; enc bs⟩`
  for non-propositional `idecl`) [i]. A kind wrapper `ιb` is the same pattern as `ζ_ok` [i]. It
  is not written; the branch environment is a `ctx_env` of `g_branch` values, which `IR_*` must
  cover.
* Consumers [i]. The β/ζ kinds plug in as `ib` arguments of `lk_ok`/`ok_ok`, i.e. under a
  container binder, because they are generic in the inner kind.

## Q3 earlier nested block as a container: GO (abstract)

File `r268/Q3.v.txt`.
```
Lemma jacc_of_sep :
  (forall Y, TSp n Y -> AccC n (fun X => Θ X Y) AX BX gX) ->
  (forall X, TSp n X -> AccC n (Θ X) AY BY gY) ->
  JAcc n Θ AX AY BX BY gX gY.
Theorem nest_param_acc :
  JMaps n Θ -> JAcc n Θ AX AY BX BY gX gY ->
  AccC n (Nest n Θ) (Paths n AX AY) (Bmu n Θ BX BY gX gY) (gmu n Θ BX BY gX gY)
  ∧ Mono n (Nest n Θ) ∧ Maps n (Nest n Θ) ∧ Paths n AX AY ∈ 𝕍 n
  ∧ TSp n (mu n (Nest n Θ)).
```
These are `lfpP_acc` + `AccC_mono` + `Nest_maps` + `Paths_small` + `mu_small_C`; the content was
already in Core [m].

The joint hypothesis for a block accepted by `nested_okcb` [i]:
* `JAcc` follows from two separate statements with uniform data (`jacc_of_sep`, the same
  uniformity as Q1).
* The self statement is what `block_ctor_mono` gives.
* The parameter statement needs the block check re-run with P read as a FAMILY variable, not
  through `γ`. `fkind_ok`'s `kB/kg` take `γ` but not `Z`, so data are uniform in any family
  variable and not uniform in anything read through `γ`. A parameter read through `γ` puts P
  into the data, which is the Q1 counter-example again.
* So the check needs kinds over two family variables (`kF w Z_self Z_par γ k t`), with
  `fkind_ok` in each one separately.
* The resulting entry is a `ccompG` with `cg_B idx = Bmu` at the code `fcode j idx` and bound
  `Paths AX AY`. This is the shape of `famN_acc` (ModelContainerFam), so `cont_ok.co_cc` can be
  built as in `ccompG_famN`, with `lfpP_acc` applied to the block's own Θ instead of GenF's.
* Prerequisite [m, run 266]: convSpec0's own 6 fields must close first, because
  `famc_okgb`/`nested_okcb` fails on them.

## Q4 landing plan [i] and the 14 fields

Order (each step is a separate gated commit with perf before/after):
1. ModelContKind: β kind (`q_*`, `lamsI_apps`, `interp_mkst`, `β_ok`) and ζ kind, as in Q2b.
   Add `strip_up` in `contPb`. Risk is low: the code is additive and compiles out of tree. Perf
   risk is in `env_chk` (one more kind in the `or` chain) [g: +2–5 %].
2. Variant entries: `acc_img` in ModelAccess or ModelContainerInv. Then a `vkind` for
   `prod`/`sigT`, read by `is_ctor_val` (`in_ind_sem_v`, `acc_transfer`) with a sub-kind per
   component and `acc_diag_prod_img`/`acc_sigma`. This changes `cont_env`/`centry` (a new entry
   variant) and `cont_env_of`. Risk is medium.
3. ι kind (`iota_eq` + wrapper) for `option_default`/`j_typ` over `Cjudgment_0[…]`, plus the δ
   that is already there. Risk is medium.
4. convSpec0 as a container (Q3): a 2-family block check plus a `cont_ok` constructor from
   `nest_param_acc`. Risk is high; it is the largest step and needs 1–3 first.

| # | block | field (measured shape, runs 266/267) | needs |
|---|---|---|---|
| 1–4 | typing | `((λΣΓ. lift_typing0 (λ t T. Up(typing…))) #a #b) (Cjudgment_0 …)` ×4 | Q2 β, δ lift_sorting, Q2 ι (option_default/j_typ/j_term), Q1 prod/sigT with self in both |
| 5 | typing | `case_side_conditions` (p1=1; args after p1 mention typing; inner `Up(All_local_env_c…)`) | Q1. Flag: the second occurrence is in a container argument, not under prod; a variant entry only works if case_side_conditions is non-recursive [i]. Otherwise it needs a 2-position GenF for that container |
| 6 | typing | `All[Up fix_obligation, λ o. Up(on_obligation (λ…Up typing…) #10 o), …]` | δ of on_obligation + Q2 β |
| 7 | typing | `case_branch_typing` (unregistered; `All2i[…, λλλ.Up(prod[All2[eq_decl…], let …])]`) | registration, Q2 ζ, Q1 prod with wf_local_fun and typing (two family params) |
| 8 | typing | `convSpec0` (unregistered; famc fails p1=0..4) | Q3, after 9–14 |
| 9–10 | convSpec0 | `conv_mfixpoint` ×2: δ+β → `All2[def,def,λλ.Up(prod[Up X, prod[Up X, prod[Box…]]])]` | Q2 β (δ exists), Q1 prod diagonal |
| 11–12 | convSpec0 | `conv_mfixpoint_up` ×2 | as 9–10, plus `strip_up` in `contPb` (something else, small) |
| 13 | convSpec0 | `conv_predicate`: `prod[conv_ctx_inst[UpA(λΓ t u T.Up X),…], prod[Box, prod[All2…, Up X]]]` | Q1 prod diagonal (X under conv_ctx_inst and directly) |
| 14 | convSpec0 | `conv_branches`: `All3[…, λλλ.Up((((…@…)@#2)@#1)@#0)]` | nested δ of conv_branch + Q2 β |

The shapes are as measured in runs 266/267 [m]; this run did not re-measure them. The
assignment of each field is [i].
