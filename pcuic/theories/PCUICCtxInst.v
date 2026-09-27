(* Distributed under the terms of the MIT license. *)
(** Substitutions obtained by walking an annotated telescope, including lets. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICInduction PCUICEquality PCUICTyping PCUICCumulativitySpec PCUICContextSubst
  PCUICSubslet PCUICSubstitution PCUICContextConversionTyp PCUICSubstCongr PCUICWfUniverses.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma subst_telescope_length s k Γ : #|subst_telescope s k Γ| = #|Γ|.
Proof. now rw /subst_telescope mapi_length. Qed.

Lemma subst_telescope_empty k Δ : subst_telescope [] k Δ = Δ.
Proof.
  unfold subst_telescope, mapi. generalize 0. induction Δ; simpl; auto.
  intros.
  destruct a as [na [b|] ty ds]; unfold map_decl at 1; simpl; rw !subst_empty.
  - f_equal. apply IHΔ.
  - f_equal. apply IHΔ.
Qed.

Lemma subst_telescope_app s k Γ Δ :
  subst_telescope s k (Γ ++ Δ) =
  subst_telescope s k Γ ++ subst_telescope s (#|Γ| + k) Δ.
Proof.
  rw /subst_telescope /mapi.
  rw mapi_rec_app. f_equal. rw mapi_rec_add.
  apply mapi_rec_ext. intros. destruct x as [na [b|] ty ds]; simpl; f_equal; f_equal; lia.
Qed.

Lemma context_assumptions_subst_telescope s k Δ :
  context_assumptions (subst_telescope s k Δ) = context_assumptions Δ.
Proof.
  rw /subst_telescope /mapi. generalize 0.
  induction Δ; simpl; auto.
  destruct a as [na [b|] ty ds]; simpl; [now intros; apply IHΔ|].
  intros. specialize (IHΔ (S n)). lia.
Qed.

Lemma subst_app_telescope s s' k Γ :
  subst_telescope (s ++ s') k Γ = subst_telescope s k (subst_telescope s' (#|s| + k) Γ).
Proof.
  rw /subst_telescope /mapi.
  rw mapi_rec_compose.
  apply mapi_rec_ext. intros. destruct x as [na [b|] ty ds]; simpl; unfold map_decl; simpl; f_equal.
  - rw subst_app_simpl. f_equal; f_equal. f_equal. lia.
  - rw subst_app_simpl. f_equal; f_equal. lia.
  - rw subst_app_simpl. f_equal; f_equal. lia.
Qed.

Lemma make_context_subst_length Γ args acc sub :
  make_context_subst Γ args acc = Some sub -> #|sub| = #|Γ| + #|acc|.
Proof.
  induction Γ in args, acc, sub |- *; simpl.
  - destruct args; try discriminate. now intros [= ->].
  - destruct a as [? [b|] ty ds] => /=.
    + intros H. specialize (IHΓ _ _ _ H). simpl in IHΓ. lia.
    + destruct args; try discriminate.
      intros H. specialize (IHΓ _ _ _ H). simpl in IHΓ. lia.
Qed.

Lemma make_context_subst_tele s s' Δ inst sub :
  make_context_subst (subst_telescope s' #|s| Δ) inst s = Some sub ->
  make_context_subst Δ inst (s ++ s') = Some (sub ++ s').
Proof.
  induction Δ in s, s', sub, inst |- *.
  - simpl. destruct inst; try discriminate.
    intros [= ->]. reflexivity.
  - rw subst_telescope_cons.
    destruct a as [na [b|] ty ds]; simpl in *.
    + intros. specialize (IHΔ _ _ _ _ H).
      now rw -subst_app_simpl in IHΔ.
    + destruct inst; [discriminate|].
      intros. now specialize (IHΔ _ _ _ _ H).
Qed.

Lemma subst_telescope_subst_context s k Γ :
  subst_telescope s k (List.rev Γ) = List.rev (subst_context s k Γ).
Proof.
  rw /subst_telescope subst_context_alt.
  rw rev_mapi. apply mapi_rec_ext.
  intros n [na [b|] ty ds] le le'; rw /= /subst_decl /map_decl /=;
  rw List.length_rev Nat.add_0_r in le'.
  - f_equal; [f_equal; f_equal; lia|f_equal; lia].
  - f_equal; f_equal; lia.
Qed.

(* ========================================================================== *)
(** * 4. The substitution a [ctx_inst] carries                                *)
(* ========================================================================== *)

Fixpoint ctx_inst_sub {cf : checker_flags} {Σ Γ Δ args}
  (c : ctx_inst (typing Σ) Γ args Δ) {struct c} : list term :=
  match c return _ with
  | ctx_inst_nil => []
  | ctx_inst_ass na s t i inst Δ P c => ctx_inst_sub c ++ [i]
  | ctx_inst_def na s b t inst Δ c => ctx_inst_sub c ++ [b]
  end.

Section CtxInst.
Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma ctx_inst_sub_spec {Γ Δ args} (c : ctx_inst (typing Σ) Γ args Δ) :
  make_context_subst Δ args [] = Some (ctx_inst_sub c).
Proof using Type.
  induction c; simpl; auto.
  - now apply (make_context_subst_tele [] [i]) in IHc.
  - apply (make_context_subst_tele [] [b]) in IHc.
    now rw subst_empty.
Qed.

Lemma ctx_inst_subst_length {Γ} {Δ : context} {args} (c : ctx_inst (typing Σ) Γ args Δ) :
  #|ctx_inst_sub c| = #|Δ|.
Proof using Type.
  induction c; simpl; auto; try lia;
  rw length_app IHc subst_telescope_length /=; lia.
Qed.

Lemma ctx_inst_app_inv {Γ} {Δ : context} {Δ' args}
  (c : ctx_inst (typing Σ) Γ args (Δ ++ Δ')) :
  ∑ (dom : ctx_inst (typing Σ) Γ (firstn (context_assumptions Δ) args) Δ),
    ctx_inst (typing Σ) Γ (skipn (context_assumptions Δ) args)
             (subst_telescope (ctx_inst_sub dom) 0 Δ').
Proof using Type.
  revert args Δ' c.
  induction Δ using ctx_length_ind; intros.
  - simpl. unshelve eexists; [constructor|].
    simpl. rw ?skipn_0. now rw subst_telescope_empty.
  - depelim c; simpl.
    + specialize (X (subst_telescope [i] 0 Γ0) ltac:(now rw /subst_telescope mapi_length)).
      rw subst_telescope_app in c.
      specialize (X _ _ c).
      rw context_assumptions_subst_telescope in X.
      destruct X as [dom codom].
      unshelve eexists; [constructor; auto|]. simpl.
      pose proof (ctx_inst_sub_spec dom) as Hsub.
      simpl in *. rw Nat.add_0_r in codom. rw ?skipn_S.
      rw subst_app_telescope.
      apply make_context_subst_length in Hsub.
      rw subst_telescope_length Nat.add_0_r in Hsub.
      now rw Hsub Nat.add_0_r.
    + specialize (X (subst_telescope [b] 0 Γ0) ltac:(now rw /subst_telescope mapi_length)).
      rw subst_telescope_app in c.
      specialize (X _ _ c).
      rw context_assumptions_subst_telescope in X.
      destruct X as [dom codom].
      unshelve eexists; [constructor; auto|]. simpl.
      pose proof (ctx_inst_sub_spec dom) as Hsub.
      simpl in *. rw Nat.add_0_r in codom.
      rw subst_app_telescope.
      apply make_context_subst_length in Hsub.
      rw subst_telescope_length Nat.add_0_r in Hsub.
      now rw Hsub Nat.add_0_r.
Qed.

(** The form the parameters/indices split of [type_Case] needs: the two halves
    of the telescope are instantiated by the two halves of the argument list,
    and only the substitution the first half produces is kept (the derivation
    itself is not needed downstream, and keeping it would make the second half
    depend on it). *)
Lemma ctx_inst_app_split {Γ} {Δ Δ' : context} {args args'} :
  context_assumptions Δ = #|args| ->
  ctx_inst (typing Σ) Γ (args ++ args') (Δ ++ Δ') ->
  ∑ s, (make_context_subst Δ args [] = Some s) ×
       ctx_inst (typing Σ) Γ args' (subst_telescope s 0 Δ').
Proof using Type.
  intros ha c.
  assert (e1 : firstn (context_assumptions Δ) (args ++ args') = args).
  { rw ha firstn_app firstn_all Nat.sub_diag /=. now rw app_nil_r. }
  assert (e2 : skipn (context_assumptions Δ) (args ++ args') = args').
  { now rw ha skipn_app skipn_all Nat.sub_diag /=. }
  destruct (ctx_inst_app_inv c) as [dom codom].
  pose proof (ctx_inst_sub_spec dom) as hdom.
  exists (ctx_inst_sub dom).
  set (s := ctx_inst_sub dom) in *. clearbody s.
  rw e1 in hdom. rw e2 in codom.
  now split.
Qed.

Set Default Goal Selector "1".

Lemma ctx_inst_sub_eq {Γ} {Δ : context} {Δ' args args'}
  (c : ctx_inst (typing Σ) Γ args Δ) (d : ctx_inst (typing Σ) Γ args' Δ') :
  args' = args -> Δ = Δ' -> ctx_inst_sub c = ctx_inst_sub d.
Proof using Type.
  intros -> ->. induction c; depelim d; auto; simpl in *; now rw (IHc d).
Qed.

Lemma ctx_inst_app_sub {Γ} {Δ : context} {Δ' args}
  (c : ctx_inst (typing Σ) Γ args (Δ ++ Δ')) :
  let (dom, codom) := ctx_inst_app_inv c in
  ctx_inst_sub c = ctx_inst_sub codom ++ ctx_inst_sub dom.
Proof using Type.
  destruct (ctx_inst_app_inv c).
  induction Δ using ctx_length_ind in Δ', c, x, args, c0 |- *. simpl in *. depelim x. simpl in *.
  rw app_nil_r; apply ctx_inst_sub_eq. now rw ?skipn_0.
  now rw subst_telescope_empty.
  simpl in *. destruct d as [na [b|] ty ds]; simpl in *.
  depelim c; simpl in *.
  depelim x; simpl in *.
  injection H0. discriminate. injection H0. discriminate.
  specialize (H (subst_telescope [b] 0 Γ0) ltac:(now rw /subst_telescope mapi_length)).
  revert c. rw subst_telescope_app.
  intros c.
  specialize (H  _ _ c). simpl in *.
  revert H. rw context_assumptions_subst_telescope.
  intros.
  specialize (H x).
  revert c0. rw subst_app_telescope.
  rw (ctx_inst_subst_length x) subst_telescope_length.
  intros c1.
  now rw (H c1) app_assoc.

  depelim c; depelim x; simpl in *.
  specialize (H (subst_telescope [i] 0 Γ0) ltac:(now rw /subst_telescope mapi_length)).
  revert c. rw subst_telescope_app. intros c.
  specialize (H _ _ c). simpl in *.
  revert H. rw context_assumptions_subst_telescope.
  intros.
  specialize (H x).
  revert c0. rw subst_app_telescope.
  rw (ctx_inst_subst_length x) subst_telescope_length.
  intros c1.
  now rw (H c1) app_assoc.
Qed.

Lemma ctx_inst_def {Γ args na s b t} (c : ctx_inst (typing Σ) Γ args [vdef na s b t]) :
  ((args = []) * (ctx_inst_sub c = [b]))%type.
Proof using Type.
  depelim c; simpl in c. depelim c; simpl in *. constructor; simpl in *; auto.
Qed.

Lemma ctx_inst_ass {Γ args na s t} (c : ctx_inst (typing Σ) Γ args [vass na s t]) :
  ∑ i, ((args = [i]) * (typing Σ Γ i t) * (ctx_inst_sub c = [i]))%type.
Proof using Type.
  depelim c; simpl in *.
  depelim c. exists i; constructor; auto.
Qed.

(** Upstream's [PCUICSpine.ctx_inst_spine_subst], split into its
    [context_subst] half (which is purely syntactic) and its [subslet] half
    (which is where the [wf_local] premise is consumed, by [substitution] at
    each let-binder). *)
Lemma ctx_inst_context_subst {Γ Δ args} (ci : ctx_inst (typing Σ) Γ args (List.rev Δ)) :
  context_subst Δ args (ctx_inst_sub ci).
Proof using Type.
  pose proof (ctx_inst_sub_spec ci) as msub.
  eapply make_context_subst_spec in msub.
  now rw List.rev_involutive in msub.
Qed.

Lemma ctx_inst_subslet {Γ Δ args} :
  wf_local Σ (Γ ,,, Δ) ->
  forall ci : ctx_inst (typing Σ) Γ args (List.rev Δ),
  subslet Σ Γ (ctx_inst_sub ci) Δ.
Proof using wfΣ.
  intros wfΔ ci.
  pose proof (ctx_inst_context_subst ci) as msub.
  move: ci msub.
  induction Δ in wfΔ, args |- *.
  simpl. intros ci. depelim ci. constructor.
  intros. simpl in ci.
  pose proof (ctx_inst_app_sub ci).
  destruct (ctx_inst_app_inv ci). rw H in msub |- *.
  clear ci H.
  simpl in c.
  apply (@context_subst_app [a]) in msub.
  simpl in msub.
  destruct a as [na [b|] ty ds]; simpl in *.
  - pose proof (ctx_inst_def c) as [Hargs Hinst].
    rw Hinst in msub |- *. simpl in *.
    destruct msub as [subl subr].
    rw ?skipn_S ?skipn_0 in subr.
    generalize dependent x. rw context_assumptions_rev.
    intros.
    depelim wfΔ.
    specialize (IHΔ _ wfΔ _ subr). constructor; auto.
    apply unlift_TermTyp in l.
    eapply (substitution (Δ := [])); eauto.
  - pose proof (ctx_inst_ass c) as [i [[Hargs Hty] Hinst]].
    rw Hinst in msub |- *. simpl in *.
    destruct msub as [subl subr].
    rw ?skipn_S ?skipn_0 in subr subl.
    generalize dependent x. rw context_assumptions_rev.
    intros.
    depelim wfΔ.
    specialize (IHΔ _ wfΔ _ subr). constructor; auto.
Qed.

Set Default Goal Selector "!".

End CtxInst.

Section CumulCtxInst.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Definition typed_cumul Γ t u A :=
  cumulSpec0 typing Σ Γ Conv t u A × (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).

Lemma cumul_ctx_inst_left {Γ args args' Δ} :
  cumul_ctx_inst typed_cumul Γ args args' Δ -> ctx_inst (typing Σ) Γ args Δ.
Proof using Type.
  induction 1 as [|na sd T a a' args args' tel hp hc ih|na sd b T args args' tel hc ih].
  - constructor.
  - constructor; [exact hp.2.1|exact ih].
  - constructor. exact ih.
Qed.

(** Consume the telescope from its outer end, extending two substitutions.
    In the right substitution every dependent argument type is transported
    along the preceding argument comparisons. A let contributes its body on
    each side and consumes no argument. *)
Lemma cumul_ctx_inst_subslet_aux Γ (tel : context) :
  forall Δ s s' pars pars' args args',
    wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ->
    context_subst Δ pars s -> context_subst Δ pars' s' ->
    conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ->
    cumul_ctx_inst typed_cumul Γ args args' (subst_telescope s 0 tel) ->
    ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ×
    ∑ ss ss', context_subst (Δ ,,, List.rev tel) (pars ++ args) ss ×
      context_subst (Δ ,,, List.rev tel) (pars' ++ args') ss' ×
      conv_subslet2 (Σ := Σ) Γ ss ss' (Δ ,,, List.rev tel) (Δ ,,, List.rev tel).
Proof using wfΣ.
  induction tel as [|[na [b|] T sd] tel ih];
    intros Δ s s' pars pars' args args' hw hp hp' hsub hc.
  - cbn in hc. depelim hc. cbn. rw !app_nil_r.
    split; [constructor|]. exists s, s'. auto.
  - rw subst_telescope_cons in hc. cbn in hc.
    depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vdef na sd b T)).
    { exact (All_local_env_app_inv hw).1. }
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    pose proof (hwb := unlift_TermTyp hj).
    pose proof (hwΓ := (All_local_env_app_inv hwΔ).1).
    pose proof (hb := substitution (Δ := []) (conv_subslet2_left hsub) hwb).
    pose proof (hb' := substitution (Δ := []) (conv_subslet2_right hsub) hwb).
    pose proof (cb := typing_subst_congr_list2 hwΓ hwΔ
      (cumul_ctx_pb_refl hwΔ) hsub hwb).
    assert (hsub' : conv_subslet2 (Σ := Σ) Γ
      (subst0 s b :: s) (subst0 s' b :: s')
      (Δ ,, vdef na sd b T) (Δ ,, vdef na sd b T)).
    { econstructor; eassumption. }
    rw -(subst_app_telescope [subst0 s b] s 0 tel) in hc.
    specialize (ih (Δ ,, vdef na sd b T) _ _ pars pars' _ _ hw
      ltac:(constructor; exact hp) ltac:(constructor; exact hp') hsub' hc).
    destruct ih as [hr (ss & ss' & hcs & hcs' & hss)].
    split; [|exists ss, ss'; cbn; rw /app_context -!app_assoc; exact (hcs, (hcs', hss))].
    rw subst_telescope_cons. cbn. constructor.
    now rw -(subst_app_telescope [subst0 s' b] s' 0 tel).
  - rw subst_telescope_cons in hc. cbn in hc.
    depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vass na sd T)).
    { exact (All_local_env_app_inv hw).1. }
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    destruct hj as [_ (sd' & hT & es & rel)]. cbn in es. subst sd'.
    pose proof (hwΓ := (All_local_env_app_inv hwΔ).1).
    pose proof (hT' := substitution (Δ := []) (conv_subslet2_right hsub) hT).
    pose proof (cT := typing_subst_congr_list2 hwΓ hwΔ
      (cumul_ctx_pb_refl hwΔ) hsub hT).
    match goal with h : typed_cumul _ _ _ _ |- _ => destruct h as [ca [ha ha']] end.
    assert (ha'' : Σ ;;; Γ |- i' : subst0 s' T).
    { eapply type_Cumul; eassumption. }
    assert (hsub' : conv_subslet2 (Σ := Σ) Γ (i :: s) (i' :: s')
      (Δ ,, vass na sd T) (Δ ,, vass na sd T)).
    { econstructor; eassumption. }
    rw -(subst_app_telescope [i] s 0 tel) in hc.
    specialize (ih (Δ ,, vass na sd T) _ _ (pars ++ [i]) (pars' ++ [i']) _ _ hw
      ltac:(constructor; exact hp) ltac:(constructor; exact hp') hsub' hc).
    destruct ih as [hr (ss & ss' & hcs & hcs' & hss)].
    split.
    + rw subst_telescope_cons. cbn. constructor; [exact ha''|].
      now rw -(subst_app_telescope [i'] s' 0 tel).
    + exists ss, ss'. rw -!app_assoc in hcs, hcs'. cbn. rw /app_context -!app_assoc. exact (hcs, (hcs', hss)).
Qed.

Lemma cumul_ctx_inst_subslet {Γ Δ args args'} :
  wf_local Σ (Γ ,,, Δ) ->
  cumul_ctx_inst typed_cumul Γ args args' (List.rev Δ) ->
  ctx_inst (typing Σ) Γ args' (List.rev Δ) ×
  ∑ s s', context_subst Δ args s × context_subst Δ args' s' ×
    conv_subslet2 (Σ := Σ) Γ s s' Δ Δ.
Proof using wfΣ.
  intros hw hc.
  pose proof (h := cumul_ctx_inst_subslet_aux Γ (List.rev Δ)
    [] [] [] [] [] args args').
  rw List.rev_involutive !subst_telescope_empty in h.
  specialize (h hw context_subst_nil context_subst_nil (conv_subslet2_nil Γ) hc).
  cbn in h. rw /app_context app_nil_r in h. exact h.
Qed.

End CumulCtxInst.

(** Context equality for telescope instantiation compares the recorded sorts
    semantically. Binder names do not participate in an argument walk. *)
Section TelescopeAnnotations.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Definition telescope_decl_eq (d d' : context_decl) :=
  eq_sort Σ d.(decl_sort) d'.(decl_sort) ×
  eq_term empty_global_env Σ d.(decl_type) d'.(decl_type) ×
  rel_option (eq_term empty_global_env Σ) d.(decl_body) d'.(decl_body).

Lemma telescope_eq_substs {t t' s s'} :
  eq_term empty_global_env Σ t t' ->
  All2 (eq_term empty_global_env Σ) s s' ->
  eq_term empty_global_env Σ (subst0 s t) (subst0 s' t').
Proof using Type.
  intros ht hs. eapply eq_term_upto_univ_substs; [| |exact ht|exact hs];
    intros x y h; exact h.
Qed.

Lemma telescope_type_eq {Γ T T' sd sd'} :
  Σ ;;; Γ |- T : tSort sd ->
  Σ ;;; Γ |- T' : tSort sd' ->
  eq_sort Σ sd sd' -> eq_term empty_global_env Σ T T' ->
  cumulSpec0 typing Σ Γ Conv T T' (tSort sd').
Proof using wfΣ.
  intros hT hT' hs he.
  pose proof (hw := typing_wf_local hT).
  pose proof (ws := typing_wf_sort wfΣ hT).
  pose proof (ws' := typing_wf_sort wfΣ hT').
  eapply cumul_Alpha; [|exact hT'|exact he].
  eapply type_Cumul; [exact hT|now apply type_Sort|now apply cumul_Sort].
Qed.

Lemma ctx_inst_telescope_eq_aux Γ tel tel' :
  All2 telescope_decl_eq tel tel' ->
  forall Δ Δ' s s' args,
    wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ->
    wf_local Σ (Γ ,,, Δ' ,,, List.rev tel') ->
    subslet Σ Γ s Δ -> subslet Σ Γ s' Δ' ->
    All2 (eq_term empty_global_env Σ) s s' ->
    ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ->
    ctx_inst (typing Σ) Γ args (subst_telescope s' 0 tel').
Proof using wfΣ.
  induction 1 as [|d d' tel tel' hd htel ih];
    intros Δ Δ' s s' args hw hw' hsub hsub' heq hc.
  - cbn in hc |- *. depelim hc. constructor.
  - destruct d as [na [b|] T sd], d' as [na' [b'|] T' sd'];
      destruct hd as [hs [hT hb]]; cbn in hs, hT, hb;
      depelim hb.
    + rw subst_telescope_cons in hc. rw subst_telescope_cons. cbn in hc |- *. depelim hc.
      cbn in hw, hw'. rw /app_context -app_assoc in hw. rw /app_context -app_assoc in hw'.
      assert (hwh : wf_local Σ (Γ ,,, Δ ,, vdef na sd b T))
        by exact (All_local_env_app_inv hw).1.
      assert (hwh' : wf_local Σ (Γ ,,, Δ' ,, vdef na' sd' b' T'))
        by exact (All_local_env_app_inv hw').1.
      pose proof (hb := unlift_TermTyp (All_local_env_tip hwh).2).
      pose proof (hb' := unlift_TermTyp (All_local_env_tip hwh').2).
      pose proof (ht := substitution (Δ := []) hsub hb).
      pose proof (ht' := substitution (Δ := []) hsub' hb').
      constructor. rw -(subst_app_telescope [subst0 s' b'] s' 0 tel').
      rw -(subst_app_telescope [subst0 s b] s 0 tel) in hc.
      eapply (ih (Δ ,, vdef na sd b T) (Δ' ,, vdef na' sd' b' T'));
        [exact hw|exact hw'| | | |exact hc].
      * constructor; assumption.
      * constructor; assumption.
      * constructor; [eapply telescope_eq_substs; eassumption|exact heq].
    + rw subst_telescope_cons in hc. rw subst_telescope_cons. cbn in hc |- *. depelim hc.
      cbn in hw, hw'. rw /app_context -app_assoc in hw. rw /app_context -app_assoc in hw'.
      assert (hwh : wf_local Σ (Γ ,,, Δ ,, vass na sd T))
        by exact (All_local_env_app_inv hw).1.
      assert (hwh' : wf_local Σ (Γ ,,, Δ' ,, vass na' sd' T'))
        by exact (All_local_env_app_inv hw').1.
      destruct (All_local_env_tip hwh).2 as [_ (sd0 & ht & es & _)];
        cbn in es; subst sd0.
      destruct (All_local_env_tip hwh').2 as [_ (sd0 & ht' & es & _)];
        cbn in es; subst sd0.
      pose proof (hTs := substitution (Δ := []) hsub ht).
      pose proof (hTs' := substitution (Δ := []) hsub' ht').
      pose proof (cT := telescope_type_eq hTs hTs' hs (telescope_eq_substs hT heq)).
      assert (ha' : Σ ;;; Γ |- i : subst0 s' T').
      { eapply type_Cumul; eassumption. }
      constructor; [exact ha'|].
      rw -(subst_app_telescope [i] s' 0 tel').
      rw -(subst_app_telescope [i] s 0 tel) in hc.
      eapply (ih (Δ ,, vass na sd T) (Δ' ,, vass na' sd' T'));
        [exact hw|exact hw'| | | |exact hc].
      * constructor; assumption.
      * constructor; assumption.
      * constructor; [reflexivity|exact heq].
Qed.

Lemma ctx_inst_telescope_eq {Γ Δ Δ' args} :
  All2 telescope_decl_eq Δ Δ' ->
  wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, Δ') ->
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  ctx_inst (typing Σ) Γ args (List.rev Δ').
Proof using wfΣ.
  intros he hw hw' hc.
  pose proof (h := ctx_inst_telescope_eq_aux Γ _ _ (All2_rev _ _ _ _ _ he)
    [] [] [] [] args).
  rw !List.rev_involutive !subst_telescope_empty in h.
  exact (h hw hw' ltac:(constructor) ltac:(constructor) ltac:(constructor) hc).
Qed.

End TelescopeAnnotations.

Lemma reln_acc acc k (Γ : context) : reln acc k Γ = reln [] k Γ ++ acc.
Proof.
  induction Γ as [|d Γ ih] in acc, k |- *; cbn; [reflexivity|].
  destruct d as [na [b|] ty ds].
  - now rw ih.
  - rw ih [reln [_] _ _]ih. now rw -app_assoc.
Qed.

Lemma reln_alt_app k (Δ Γ : context) :
  reln_alt k (Δ ++ Γ) = reln_alt k Δ ++ reln_alt (#|Δ| + k) Γ.
Proof.
  induction Δ as [|d Δ ih] in k |- *; cbn; [reflexivity|].
  destruct d as [na [b|] ty ds]; cbn;
    rw ih; (replace (#|Δ| + (k + 1)) with (S #|Δ| + k) by lia); reflexivity.
Qed.

Lemma reln_alt_lift n k (Γ : context) :
  reln_alt (n + k) Γ = map (lift0 n) (reln_alt k Γ).
Proof.
  induction Γ as [|d Γ ih] in k |- *; cbn; [reflexivity|].
  destruct d as [na [b|] ty ds]; cbn.
  - rw -(ih (k + 1)). f_equal. lia.
  - rw -(ih (k + 1)). cbn. f_equal. f_equal. lia.
Qed.

Lemma to_extended_list_k_app_ctx (Γ Δ : context) k :
  to_extended_list_k (Γ ,,, Δ) k =
  to_extended_list_k Γ (#|Δ| + k) ++ to_extended_list_k Δ k.
Proof.
  rw /app_context /to_extended_list_k !reln_alt_eq !app_nil_r.
  now rw reln_alt_app rev_app_distr.
Qed.

Lemma reln_lift n k (Γ : context) :
  reln [] (n + k) Γ = map (lift0 n) (reln [] k Γ).
Proof.
  rw !reln_alt_eq !app_nil_r.
  now rw reln_alt_lift map_rev.
Qed.

Lemma to_extended_list_k_lift n k (Γ : context) :
  to_extended_list_k Γ (n + k) = map (lift0 n) (to_extended_list_k Γ k).
Proof. apply reln_lift. Qed.

(* ========================================================================== *)
(** * 2. [context_subst] against [to_extended_list]                           *)
(* ========================================================================== *)

(** Upstream's [PCUICSpine.spine_subst_subst_to_extended_list_k], which uses
    only the [context_subst] field of the [spine_subst] record, so it is
    stated on [context_subst] directly. *)
Lemma context_subst_subst_to_extended_list_k {Δ args s} :
  context_subst Δ args s ->
  map (subst0 s) (to_extended_list_k Δ 0) = args.
Proof.
  intros sub.
  rw /to_extended_list_k.
  rw -(map_lift0 args).
  generalize 0 at 1 2 3.
  induction sub; simpl; auto.
  - intros n.
    rw reln_acc !map_app /=.
    rw Nat.leb_refl Nat.sub_diag /=.
    f_equal. rw -IHsub.
    rw reln_lift (reln_lift 1) -{4}(Nat.add_0_r n) (reln_lift n 0).
    rw !map_map_compose. apply map_ext.
    intros x. rw (subst_app_decomp [a] s). f_equal. simpl.
    rw -(commut_lift_subst_rec _ _ _ 0) //.
    rw simpl_subst_k //.
  - intros n.
    rw -IHsub.
    rw reln_lift (reln_lift 1) -{4}(Nat.add_0_r n) (reln_lift n 0).
    rw !map_map_compose. apply map_ext.
    intros x. rw (subst_app_decomp [subst0 s b] s). f_equal. simpl.
    rw -(commut_lift_subst_rec _ _ _ 0) //.
    rw simpl_subst_k //.
Qed.


Lemma context_subst_parameters {Δ Δ' args s} :
  context_subst (Δ ,,, Δ') args s ->
  map (subst0 s) (to_extended_list_k Δ #|Δ'|) =
    firstn (context_assumptions Δ) args.
Proof.
  intro hc.
  pose proof (context_subst_app hc).2 as hp.
  rw -(context_subst_subst_to_extended_list_k hp).
  rw -(Nat.add_0_r #|Δ'|) to_extended_list_k_lift map_map.
  apply map_ext. intro t.
  assert (hn : #|Δ'| <= #|s|).
  { pose proof (context_subst_length hc). rw /app_context length_app in H. lia. }
  rw -{1}(firstn_skipn #|Δ'| s) subst_app_simpl.
  rw firstn_length_le //.
  rw -(commut_lift_subst_rec t (skipn #|Δ'| s) #|Δ'| 0 0) //.
  rw (simpl_subst_k (firstn #|Δ'| s) _ 0 #|Δ'|) //.
  all: try reflexivity; try (rw firstn_length_le; lia).
  all: now rw Nat.add_0_r.
Qed.
