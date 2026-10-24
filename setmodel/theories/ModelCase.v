(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICContextSubst PCUICUnivSubst PCUICCases PCUICCtxInst PCUICEquality
  PCUICLiftSubst PCUICCaseInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope
  ModelInductive.

(** * The contexts of a match in the model

    A match instantiates the declaration's contexts at its own parameters and
    universe instance: the branch contexts are the constructors' argument
    contexts, and the predicate context the indices followed by the
    scrutinee, each with the lets of the parameters expanded and the
    parameters substituted.  In the model, this instantiation is the
    declaration's telescope over the environment of the parameters' values. *)

Module ModelCase (Import Z : IZFU).
Include ModelInductive.ModelInductive Z.
Import L.

Set Default Goal Selector "!".

Section Case.
Context (g : genv) (hg : genv_ok g) (P : kername -> bool).

(** ** The variables of a context, as arguments *)

Lemma to_extended_list_sem v w Δ γ bs B :
  #|bs| = context_assumptions Δ ->
  (forall i, i < #|Δ| -> B i ≡ tenv g w (List.rev Δ) γ bs i) ->
  map (interp g v B) (to_extended_list Δ) ≡ bs.
Proof.
  induction Δ as [|d Δ IH] in bs, B |- *; intros hl hB.
  - destruct bs; [reflexivity|discriminate].
  - unfold to_extended_list in *. rw to_extended_list_k_cons.
    assert (hS : forall i, i < #|Δ| ->
      (fun n => B (1 + n)) i ≡ tenv g w (List.rev Δ) γ (firstn (context_assumptions Δ) bs) i).
    { intros i hi. cbn. refine (trans (hB (S i) ltac:(cbn; lia)) _).
      refine (trans (tenv_app _ _ _ _ _ _ _) _).
      have hlen : context_assumptions (List.rev Δ) <= #|firstn (context_assumptions Δ) bs|.
      { rw context_assumptions_rev length_firstn. cbn in hl. destruct decl_body; lia. }
      refine (trans _ (tenv_args_app g w _ _ _ (skipn (context_assumptions Δ) bs) hlen i)).
      rw firstn_skipn. rw context_assumptions_rev.
      destruct d as [na [b|] ty s]; cbn; [reflexivity|].
      destruct (skipn (context_assumptions Δ) bs); reflexivity. }
    assert (hmap : map (interp g v B) (to_extended_list_k Δ 1) ≡ firstn (context_assumptions Δ) bs).
    { rw (to_extended_list_k_lift 1 0) map_map.
      refine (trans _ (IH _ _ _ hS)).
      - apply map_eqS. apply All_refl. intros x. constructor. apply interp_lift0.
      - rw length_firstn. cbn in hl. destruct decl_body; lia. }
    destruct d as [na [b|] ty s]; cbn in hl |- *.
    + refine (trans hmap _). now rw firstn_all2; [lia|].
    + rw map_app. refine (trans (fequal (fun x => x ++ _) hmap) _). cbn.
      refine (trans (fequal (fun x => _ ++ [x]) (hB 0 ltac:(cbn; lia))) _).
      refine (trans (fequal (fun x => _ ++ [x]) (tenv_app _ _ _ _ _ _ 0)) _). cbn.
      rw context_assumptions_rev.
      have hsk := length_skipn (context_assumptions Δ) bs.
      destruct (skipn (context_assumptions Δ) bs) as [|x [|y rest]] eqn:e; cbn in hsk; try lia.
      cbn. rw -{2}(firstn_skipn (context_assumptions Δ) bs) e. reflexivity.
Qed.

(** ** The parameters of a match *)

(** The values of a declaration's parameter context, lets included, at the
    parameters [pp] of a match and its instance [pu]. *)
Lemma ext_params_sem v pu params pp s γ :
  context_subst (subst_instance pu params) pp s ->
  tclosed P 0 (List.rev params) ->
  forall i, i < #|params| ->
  interp g (subst_instance_valuation pu v) (subst_env g v (List.rev pp) 0 γ)
    (nth i (extended_subst params 0) (tRel 0)) ≡
  tenv g (subst_instance_valuation pu v) (List.rev params) junk (map (interp g v γ) pp) i.
Proof.
  intros hcs hcl i hi.
  have hs := context_subst_subst_extended_subst _ _ _ hcs.
  rw -subst_instance_extended_subst in hs.
  have hlen : #|s| = #|params| by (rw -(context_subst_length hcs); now len).
  have ht := context_subst_tenv g v _ _ _ hcs γ i ltac:(now len).
  have hnth : nth i s (tRel 0) =
              subst0 (List.rev pp) (subst_instance pu (nth i (extended_subst params 0) (tRel 0))).
  { rw hs. rw (nth_indep _ _ (subst0 (List.rev pp) (subst_instance pu (tRel 0))));
      [len; now rw extended_subst_length|].
    now rw map_map map_nth. }
  rw hnth in ht.
  refine (trans (sym (interp_subst_instance _ _ _ _ _ hg)) _).
  refine (trans (sym (interp_subst g v (List.rev pp) 0 _ γ)) _).
  refine (trans ht _).
  refine (trans (sndS (tsat_subst_instance g v pu params γ _ hg) i) _).
  apply (sndS (tclosed_sem g _ P 0 (List.rev params) γ junk _ hcl
                 (fun i hi => match Nat.nlt_0_r i hi with end))).
  rw List.length_rev. lia.
Qed.

(** A context of the declaration, over its parameters, instantiated at the
    parameters and instance of a match. *)
Lemma inst_expand_sem v pu params pp s Δ γ bs :
  context_subst (subst_instance pu params) pp s ->
  tclosed P 0 (List.rev params) ->
  tclosed P #|params| (List.rev Δ) ->
  let v' := subst_instance_valuation pu v in
  let E := tenv g v' (List.rev params) junk (map (interp g v γ) pp) in
  (tsat g v (List.rev (inst_case_context pp pu (expand_lets_ctx params Δ))) γ bs ↔
   tsat g v' (List.rev Δ) E bs) ∧
  (forall i, i < #|Δ| ->
   tenv g v (List.rev (inst_case_context pp pu (expand_lets_ctx params Δ))) γ bs i ≡
   tenv g v' (List.rev Δ) E bs i).
Proof.
  intros hcs hcp hcd v' E.
  set (A := subst_env g v (List.rev pp) 0 γ).
  set (E1 := subst_env g v' (extended_subst params 0) 0 A).
  set (E2 := fun i => if i <? 0 + #|params| then E1 i
                      else E1 (context_assumptions params + i)).
  assert (hE2 : forall i, i < #|params| -> E2 i ≡ E i).
  { intros i hi. unfold E2. rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : i < 0 + #|params|)).
    unfold E1, subst_env. cbn. rw Nat.sub_0_r.
    rw (proj2 (Nat.ltb_lt _ _) (ltac:(rw extended_subst_length; lia) : i < #|extended_subst params 0|)).
    exact (ext_params_sem v pu params pp s γ hcs hcp i hi). }
  destruct (tclosed_sem g v' P #|params| (List.rev Δ) E2 E bs hcd hE2) as [hc1 hc2].
  unfold inst_case_context, expand_lets_ctx, expand_lets_k_ctx.
  split.
  - refine (bi_trans (tsat_subst_context g v _ _ _ _ _) _).
    refine (bi_trans (fstS (tsat_subst_instance g v pu _ _ _ hg)) _).
    refine (bi_trans (tsat_subst_context g v' _ _ _ _ _) _).
    refine (bi_trans (tsat_lift_context g v' _ _ _ _ _) _).
    exact hc1.
  - intros i hi.
    set (Y := lift_context (context_assumptions params) (0 + #|params|) Δ).
    set (X := subst_context (extended_subst params 0) 0 Y).
    have hY : #|Y| = #|Δ| by (unfold Y; now len).
    have hX : #|X| = #|Δ| by (unfold X; now len).
    have hi' : i < #|subst_instance pu X| by (rw subst_instance_length hX; exact hi).
    refine (trans (tenv_subst_context g v (List.rev pp) 0 (subst_instance pu X) γ bs i hi') _).
    refine (trans (sndS (tsat_subst_instance g v pu X _ _ hg) i) _).
    have hi'' : i < #|Y| by (rw hY; exact hi).
    refine (trans (tenv_subst_context g v' (extended_subst params 0) 0 Y A bs i hi'') _).
    refine (trans (tenv_lift_context g v' _ _ Δ E1 bs i hi) _).
    apply hc2. rw List.length_rev. lia.
Qed.

(** ** Shapes survive instantiation *)

Lemma same_shape_map_tel F T T' :
  All2 same_shape T T' -> All2 same_shape (map_tel F T) (map_tel F T').
Proof.
  intros h. unfold map_tel, mapi. generalize 0 as k.
  induction h as [|d d' T T' [hb ht] _ IH]; intros k; cbn; constructor; [|apply IH].
  split; cbn; [now rw hb|now rw ht].
Qed.

Lemma same_shape_inst_case_context pp pu Δ Δ' :
  All2 same_shape (List.rev Δ) (List.rev Δ') ->
  All2 same_shape (List.rev (inst_case_context pp pu Δ)) (List.rev (inst_case_context pp pu Δ')).
Proof.
  intros h. unfold inst_case_context, subst_context. rw !rev_fold_context_k.
  apply same_shape_map_tel.
  rw /subst_instance /subst_instance_context /map_context_su -!List.map_rev.
  eapply All2_map. eapply All2_impl; [exact h|]. intros d d' [hb ht].
  split; cbn; [now rw hb|now rw ht].
Qed.

(** ** The branch contexts *)

Lemma branch_ctx_sem v ci mdecl cdecl p (bnames : list aname) s γ bs :
  #|bnames| = #|cdecl.(cstr_args)| ->
  context_subst (subst_instance p.(puinst) mdecl.(ind_params)) p.(pparams) s ->
  tclosed P 0 (List.rev mdecl.(ind_params)) ->
  tclosed P #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) ->
  let v' := subst_instance_valuation p.(puinst) v in
  let E := penv g v' mdecl (map (interp g v γ) p.(pparams)) in
  let brctx := case_branch_context ci mdecl p bnames cdecl in
  (tsat g v (List.rev brctx) γ bs ↔ tsat g v' (ctel cdecl) E bs) ∧
  (forall i, i < #|cdecl.(cstr_args)| ->
   tenv g v (List.rev brctx) γ bs i ≡ tenv g v' (ctel cdecl) E bs i).
Proof.
  intros hl hcs hcp hca v' E brctx.
  set (X := inst_case_context p.(pparams) p.(puinst) (cstr_branch_context ci mdecl cdecl)).
  have hX : #|X| = #|cdecl.(cstr_args)| by (unfold X; now len).
  destruct (tsat_same_shape g v _ _ γ bs
              (map2_set_binder_name_same_shape bnames X ltac:(lia))) as [h1 h2].
  destruct (inst_expand_sem v p.(puinst) mdecl.(ind_params) p.(pparams) s cdecl.(cstr_args) γ bs
              hcs hcp hca) as [h3 h4].
  split.
  - exact (bi_trans h1 h3).
  - intros i hi. exact (trans (h2 i) (h4 i hi)).
Qed.

Lemma inst_case_branch_ctx_sem v ci mdecl cdecl p br s γ bs :
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ->
  context_subst (subst_instance p.(puinst) mdecl.(ind_params)) p.(pparams) s ->
  tclosed P 0 (List.rev mdecl.(ind_params)) ->
  tclosed P #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) ->
  let v' := subst_instance_valuation p.(puinst) v in
  let E := penv g v' mdecl (map (interp g v γ) p.(pparams)) in
  (tsat g v (List.rev (inst_case_branch_context p br)) γ bs ↔ tsat g v' (ctel cdecl) E bs) ∧
  (forall i, i < #|cdecl.(cstr_args)| ->
   tenv g v (List.rev (inst_case_branch_context p br)) γ bs i ≡ tenv g v' (ctel cdecl) E bs i).
Proof.
  intros heq hcs hcp hca v' E.
  have hsh := same_shape_inst_case_context p.(pparams) p.(puinst) _ _ (eq_upto_names_same_shape _ _ heq).
  destruct (tsat_same_shape g v _ _ γ bs hsh) as [h1 h2].
  destruct (inst_expand_sem v p.(puinst) mdecl.(ind_params) p.(pparams) s cdecl.(cstr_args) γ bs
              hcs hcp hca) as [h3 h4].
  split.
  - exact (bi_trans h1 h3).
  - intros i hi. exact (trans (h2 i) (h4 i hi)).
Qed.

(** ** The indices of a branch's constructor *)

Lemma subst_env_shift v s k E i :
  subst_env g v s k E (k + i) ≡ subst_env g v s 0 (fun j => E (k + j)) i.
Proof.
  unfold subst_env. destruct (Nat.ltb_spec (k + i) k); [lia|]. cbn.
  replace (k + i - k) with i by lia. rw Nat.sub_0_r.
  destruct (Nat.ltb_spec i #|s|).
  - apply interp_ext. intros j. reflexivity.
  - now replace (k + i - #|s|) with (k + (i - #|s|)) by lia.
Qed.

Lemma subst_env_ext v s k E E' :
  (forall i, E i ≡ E' i) -> forall i, subst_env g v s k E i ≡ subst_env g v s k E' i.
Proof.
  intros e i. unfold subst_env. destruct (i <? k); [apply e|].
  destruct (i - k <? #|s|); [|apply e]. apply interp_ext. intros j. apply e.
Qed.

Lemma branch_index_sem v mdecl cdecl pp pu s γ vals bs t :
  context_subst (subst_instance pu mdecl.(ind_params)) pp s ->
  tclosed P 0 (List.rev mdecl.(ind_params)) ->
  wfm P (#|cdecl.(cstr_args)| + #|mdecl.(ind_params)|) t ->
  let v' := subst_instance_valuation pu v in
  let E := penv g v' mdecl (map (interp g v γ) pp) in
  (forall i, i < #|cdecl.(cstr_args)| -> nth i vals ∅ ≡ tenv g v' (ctel cdecl) E bs i) ->
  interp g v (ctx_env #|cdecl.(cstr_args)| vals γ)
    (subst (List.rev pp) #|cdecl.(cstr_args)|
       (expand_lets_k (subst_instance pu mdecl.(ind_params)) #|cdecl.(cstr_args)|
          (subst_instance pu t))) ≡
  interp g v' (tenv g v' (ctel cdecl) E bs) t.
Proof.
  intros hcs hcp ht v' E hvals.
  set (n := #|cdecl.(cstr_args)|) in *.
  set (B := ctx_env n vals γ).
  refine (trans (interp_subst g v (List.rev pp) n _ B) _).
  unfold expand_lets_k.
  refine (trans (interp_subst g v (extended_subst (subst_instance pu (ind_params mdecl)) 0) n _ _) _).
  rw lift_rename. refine (trans (interp_rename _ _ _ _ _) _).
  refine (trans (interp_subst_instance _ _ _ _ _ hg) _).
  apply (interp_closed g v' (n + #|mdecl.(ind_params)|) t _ _ P ht). intros m hm.
  unfold lift_renaming. rw subst_instance_length.
  destruct (Nat.leb_spec (n + #|ind_params mdecl|) m); [lia|].
  destruct (Nat.ltb_spec m n) as [h1|h1].
  - unfold subst_env, B, ctx_env. rw (proj2 (Nat.ltb_lt _ _) h1). exact (hvals m h1).
  - replace m with (n + (m - n)) by lia. set (i := m - n).
    refine (trans (subst_env_shift _ _ _ _ _) _).
    have hi : i < #|extended_subst (subst_instance pu (ind_params mdecl)) 0|
      by (rw extended_subst_length subst_instance_length; lia).
    unfold subst_env at 1. cbn. rw Nat.sub_0_r (proj2 (Nat.ltb_lt _ _) hi).
    assert (hW : forall j, subst_env g v (List.rev pp) n B (n + (0 + j)) ≡
                           subst_env g v (List.rev pp) 0 γ j).
    { intros j. cbn. refine (trans (subst_env_shift _ _ _ _ _) _).
      apply subst_env_ext. intros q. unfold B, ctx_env.
      destruct (Nat.ltb_spec (n + q) n); [lia|]. now replace (n + q - n) with q by lia. }
    refine (trans (interp_ext _ _ _ _ _ hW) _).
    rw -subst_instance_extended_subst.
    rw (nth_indep _ _ (subst_instance pu (tRel 0))); [rw length_map extended_subst_length; lia|].
    rw map_nth.
    refine (trans (interp_subst_instance _ _ _ _ _ hg) _).
    refine (trans (ext_params_sem v pu (ind_params mdecl) pp s γ hcs hcp i ltac:(lia)) _).
    apply sym. pose proof (tenv_shift g v' (ctel cdecl) E bs i) as e.
    unfold ctel in e. rw List.length_rev in e. exact e.
Qed.

(** ** The predicate context *)

Lemma nth_mapi_rec_lt {A B} (f : nat -> A -> B) l n i (d : B) (a : A) :
  i < #|l| -> nth i (mapi_rec f l n) d = f (n + i) (nth i l a).
Proof.
  induction l as [|x l IH] in n, i |- *; cbn; intros h; [lia|].
  destruct i as [|i]; [now rw Nat.add_0_r|]. rw (IH (S n) i); [lia|]. f_equal. lia.
Qed.

Lemma nth_mapi_lvar (names : list name) i :
  i < #|names| -> nth i (mapi (fun j (_ : name) => Level.lvar j) names) (Level.lvar 0) = Level.lvar i.
Proof.
  intros h. destruct names as [|na names]; [cbn in h; lia|].
  unfold mapi. rw (nth_mapi_rec_lt _ _ _ _ _ na h). reflexivity.
Qed.

Lemma inst_agree_abstract pu univs v :
  #|pu| = #|abstract_instance univs| ->
  inst_agree (subst_instance pu (abstract_instance univs : Instance.t)) pu v v.
Proof.
  intros hl. split; [reflexivity|]. intros i.
  rw nth_subst_instance_val.
  destruct (Nat.ltb_spec i #|pu|) as [h|h].
  - destruct univs as [|[names cst]]; cbn in hl |- *; [lia|].
    rw mapi_length in hl. unfold Instance.of_level_instance.
    rw (nth_indep _ _ (Universe.of_level (Level.lvar 0))); [rw length_map mapi_length; lia|].
    rw map_nth nth_mapi_lvar; [lia|].
    cbn. lia.
  - rw !nth_overflow; [len; lia|lia|]. reflexivity.
Qed.

Lemma tsat_args_app_iff v T γ bs bs' :
  context_assumptions T <= #|bs| -> (tsat g v T γ (bs ++ bs') ↔ tsat g v T γ bs).
Proof.
  intros h. split; [exact (tsat_args_app g v T γ bs bs' h)|].
  induction T as [|d T IH] in γ, bs, h |- *; cbn; [intros h'; exact h'|].
  destruct d as [na [b|] ty s]; cbn in h |- *; [exact (IH _ _ h)|].
  destruct bs as [|b bs]; cbn in *; [lia|]. intros [h1 h2]. split; [exact h1|].
  exact (IH (scons b γ) bs ltac:(lia) h2).
Qed.

Lemma assumption_context_assumptions Δ : assumption_context Δ -> context_assumptions Δ = #|Δ|.
Proof. induction 1; cbn; lia. Qed.

Lemma tenv_assumption_context v Δ γ bs :
  assumption_context Δ -> #|bs| = #|Δ| ->
  forall i, i < #|Δ| -> tenv g v (List.rev Δ) γ bs i ≡ nth i (List.rev bs) ∅.
Proof.
  induction 1 as [|na s t Δ ha IH] in bs |- *; cbn; intros hl i hi; [lia|].
  assert (hne : bs <> []) by (intros ->; cbn in hl; lia).
  destruct (exists_last hne) as [bs' [b ->]].
  rw length_app in hl. cbn in hl.
  refine (trans (tenv_app _ _ _ _ _ _ i) _).
  rw context_assumptions_rev. rw (assumption_context_assumptions _ ha) skipn_all_app_eq; [lia|].
  rw List.rev_app_distr. cbn.
  destruct i as [|i]; [reflexivity|].
  refine (trans (tenv_args_app _ _ _ _ _ _ _ i) _).
  - rw context_assumptions_rev (assumption_context_assumptions _ ha). lia.
  - apply IH; lia.
Qed.

Lemma reln_alt_subst_instance pu k Δ :
  map (subst_instance pu) (reln_alt k Δ) = reln_alt k Δ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in k |- *; cbn; [reflexivity|apply IH|].
  f_equal. apply IH.
Qed.

Lemma to_extended_list_k_subst_instance pu k Δ :
  map (subst_instance pu) (to_extended_list_k Δ k) = to_extended_list_k Δ k.
Proof.
  unfold to_extended_list_k. rw reln_alt_eq app_nil_r map_rev.
  now rw reln_alt_subst_instance.
Qed.

Lemma to_extended_list_inst_case_context pp pu Δ :
  to_extended_list (inst_case_context pp pu Δ) = to_extended_list Δ.
Proof.
  unfold inst_case_context, subst_context, to_extended_list, to_extended_list_k.
  rw reln_fold. exact (to_extended_list_subst_instance pu Δ).
Qed.

Lemma pred_ctx_sem v ci mdecl idecl p s γ iv cv :
  context_subst (subst_instance p.(puinst) mdecl.(ind_params)) p.(pparams) s ->
  tclosed P 0 (List.rev mdecl.(ind_params)) ->
  tclosed P #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)) ->
  #|p.(pcontext)| = S #|idecl.(ind_indices)| ->
  #|p.(puinst)| = #|abstract_instance mdecl.(ind_universes)| ->
  #|iv| = context_assumptions idecl.(ind_indices) ->
  let v' := subst_instance_valuation p.(puinst) v in
  let pv := map (interp g v γ) p.(pparams) in
  tsat g v (List.rev (case_predicate_context ci mdecl idecl p)) γ (iv ++ [cv]) ↔
  (tsat g v' (List.rev idecl.(ind_indices)) (penv g v' mdecl pv) iv ∧
   cv ∈ g.(g_ind) ci p.(puinst) v (pv ++ iv)).
Proof.
  intros hcs hcp hci hpc hpu hiv v' pv.
  set (ictx := expand_lets_ctx (ind_params mdecl) (ind_indices idecl)).
  set (ICi := inst_case_context p.(pparams) p.(puinst) ictx).
  unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  set (IC := inst_case_context p.(pparams) p.(puinst) (ind_predicate_context ci mdecl idecl)).
  have hIC : #|IC| = S #|ind_indices idecl| by (unfold IC; now len).
  destruct (tsat_same_shape g v _ _ γ (iv ++ [cv])
              (map2_set_binder_name_same_shape (forget_types (pcontext p)) IC
                 ltac:(unfold forget_types; rw length_map; lia))) as [hA _].
  refine (bi_trans hA _). clear hA.
  set (D := subst_decl (List.rev (pparams p)) (#|subst_instance (puinst p) ictx| + 0)
              (subst_instance (puinst p)
                 {| decl_name := {| binder_name := nNamed (ind_name idecl);
                                    binder_relevance := ind_relevance idecl |};
                    decl_body := None;
                    decl_type := tInd ci (abstract_instance (ind_universes mdecl))
                                   (to_extended_list (smash_context [] (ind_params mdecl) ,,, ictx));
                    decl_sort := ind_sort idecl |})).
  have hICeq : IC = ICi ,, D.
  { unfold IC, ICi, D, inst_case_context, ind_predicate_context. now rw -subst_context_snoc. }
  rw hICeq. change (List.rev (ICi ,, D)) with (List.rev ICi ++ [D]).
  have hassm : context_assumptions (List.rev ICi) = #|iv|.
  { unfold ICi, ictx. rw context_assumptions_rev inst_case_context_assumptions
      context_assumptions_expand_lets_ctx. lia. }
  refine (bi_trans (tsat_app _ _ _ _ _ _) _).
  rw hassm skipn_all_app_eq //.
  apply and_iff.
  - refine (bi_trans (tsat_args_app_iff v (List.rev ICi) γ iv [cv] ltac:(lia)) _).
    exact (fstS (inst_expand_sem v (puinst p) (ind_params mdecl) (pparams p) s
                   (ind_indices idecl) γ iv hcs hcp hci)).
  - cbn.
    set (T := tenv g v (List.rev ICi) γ (iv ++ [cv])).
    set (n := #|subst_instance (puinst p) ictx| + 0).
    have hn : n = #|ictx| by (unfold n; len; lia).
    have hICilen : #|ICi| = #|ictx| by (unfold ICi; now len).
    set (W := subst_env g v (List.rev (pparams p)) n T).
    set (X := to_extended_list (smash_context [] (ind_params mdecl) ,,, ictx)).
    have hpp : #|pparams p| = context_assumptions (ind_params mdecl).
    { rw (context_subst_length2 hcs). now rw context_assumptions_subst_instance. }
    assert (hL : map (interp g v T) (map (subst (List.rev (pparams p)) n)
                   (map (subst_instance (puinst p)) X)) ≡ pv ++ iv).
    { unfold X, to_extended_list. rw to_extended_list_k_subst_instance map_map.
      refine (trans (map_eqS _ (interp g v W) _ (All_refl _ _ (fun t => box (interp_subst g v _ _ t T)))) _).
      rw to_extended_list_k_app_ctx map_app. rw Nat.add_0_r.
      refine (fequal2 (fun x y => x ++ y) _ _).
      - replace (to_extended_list_k (smash_context [] (ind_params mdecl)) #|ictx|) with
          (map (lift0 #|ictx|) (to_extended_list_k (smash_context [] (ind_params mdecl)) 0))
          by (rw -to_extended_list_k_lift; f_equal; lia).
        rw map_map.
        set (A0 := subst_env g v (List.rev (pparams p)) 0 γ).
        refine (trans (map_eqS _ (interp g v A0) _ (All_refl _ _ (fun t => box _))) _).
        { refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. intros j.
          unfold W. rw hn. refine (trans (subst_env_shift _ _ _ _ _) _).
          apply subst_env_ext. intros q. unfold T.
          have e := tenv_shift g v (List.rev ICi) γ (iv ++ [cv]) q.
          rw List.length_rev hICilen in e. exact e. }
        have hsm : #|smash_context [] (ind_params mdecl)| = context_assumptions (ind_params mdecl)
          by (rw smash_context_length; cbn; lia).
        apply (to_extended_list_sem v v _ γ).
        + unfold pv. rw length_map hpp.
          rw (assumption_context_assumptions _ (assumption_context_smash_nil _)) hsm. reflexivity.
        + intros i hi.
          have hpvl : #|pv| = #|smash_context [] (ind_params mdecl)|
            by (unfold pv; rw length_map; lia).
          refine (trans _ (sym (tenv_assumption_context v (smash_context [] (ind_params mdecl)) γ pv
                                  (assumption_context_smash_nil _) hpvl i hi))).
          unfold A0, subst_env. cbn. rw Nat.sub_0_r.
          rw (proj2 (Nat.ltb_lt _ _) (ltac:(rw List.length_rev; lia) : i < #|List.rev (pparams p)|)).
          destruct (Nat.ltb_spec i 0); [lia|].
          unfold pv. rw -List.map_rev.
          rw (nth_indep _ _ (interp g v γ (tRel 0))); [rw length_map List.length_rev; lia|].
          rw map_nth. apply interp_ext. intros j. reflexivity.
      - change (to_extended_list_k ictx 0) with (to_extended_list ictx).
        rw -(to_extended_list_inst_case_context (pparams p) (puinst p) ictx).
        fold ICi.
        apply (to_extended_list_sem v v ICi γ).
        + rw hiv. unfold ICi, ictx. rw inst_case_context_assumptions
            context_assumptions_expand_lets_ctx. reflexivity.
        + intros i hi. unfold W, subst_env. rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : i < n)).
          apply tenv_args_app. rw hiv. unfold ICi, ictx.
          rw context_assumptions_rev inst_case_context_assumptions
            context_assumptions_expand_lets_ctx. lia. }
    assert (hI : g_ind g ci (subst_instance_instance (puinst p) (abstract_instance (ind_universes mdecl))) v
                   (pv ++ iv) ≡ g_ind g ci (puinst p) v (pv ++ iv)).
    { destruct hg as [_ [hi _]]. apply hi. apply inst_agree_abstract. exact hpu. }
    split.
    + intros [h _]. refine (transpS (fun X => cv ∈ X) hI _).
      exact (transpS (fun l => cv ∈ g_ind g ci _ v l) hL h).
    + intros h. split; [|exact ttS].
      refine (transpS (fun l => cv ∈ g_ind g ci _ v l) (sym hL) _).
      exact (transpS (fun X => cv ∈ X) (sym hI) h).
Qed.

End Case.
End ModelCase.
