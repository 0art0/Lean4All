(* Distributed under the terms of the MIT license. *)
(** Completeness of the environment checker's dependent telescope walk. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICContextSubst PCUICCtxInst PCUICSubstitution PCUICSubslet
  PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICLiftSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICSubstCongr
  PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICCertifiedNormalizationFuel
  TemplateBidirectional TemplateAnnotationSearch TemplateAnnotationCompleteness
  TemplateMetadataCompleteness TemplateElaborationCompleteness TemplateGlobalHeadCompleteness
  TemplateTypingCompleteness TemplateFixpointCompleteness TemplateEnvCheck PCUICTelescopeType.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma wf_tele_context {cf : checker_flags} {Σ : global_env_ext} {Γ Ξ}
    (typed : wf_tele (Σ := Σ) Γ Ξ) :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, List.rev Ξ).
Proof.
  induction typed; intro base.
  - exact base.
  - cbn [List.rev]. rw /app_context -app_assoc.
    apply IHtyped. eapply All_local_env_snoc; [exact base|eassumption].
Qed.

Section TelescopeTransport.
Context {cf : checker_flags} {Σ : global_env_ext} (w : wf Σ).

(** Both the substitution entries and the declarations they instantiate may
    change. In particular, local definitions need two different substitutions. *)
Lemma paired_substitution_conversion {Γ Δ Δ' σ σ' t u A}
    (base : wf_local Σ Γ) (target : wf_local Σ (Γ ,,, Δ'))
    (contexts : conv_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ))
    (substitutions : conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ')
    (terms : cumulSpec0 typing Σ (Γ ,,, Δ) Conv t u A) :
  cumulSpec0 typing Σ Γ Conv (subst0 σ t) (subst0 σ' u) (subst0 σ A).
Proof.
  pose proof (left := (cumul_typing w _ _ _ _ _ terms).1).
  pose proof (first := typing_subst_congr_list2 base target
    (conv_ctx_cumul_ctx contexts) substitutions left).
  pose proof (moved := context_conversion_cumulSpec0 (wfΣ := w) contexts target terms).
  pose proof (second := conv_subslet_subst_conv base target
    (conv_subslet2_right substitutions) moved).
  eapply cumul_Trans; [exact (wf_local_closed_context base)|exact first|].
  exact (reconstructed_subject_retype w second (cumul_typing w _ _ _ _ _ first).2).
Qed.

Lemma conv_ctx_telescope_tip {Γ Δ Δ' d d' Ξ Ξ'}
    (lengths : #|Δ| = #|Δ'|)
    (contexts : conv_ctx Σ (Γ ,,, Δ ,,, List.rev (d :: Ξ))
      (Γ ,,, Δ' ,,, List.rev (d' :: Ξ'))) :
  conv_ctx Σ (Γ ,,, Δ) (Γ ,,, Δ') *
  All_decls_alpha_pb Conv (compare_sort Σ Conv) (cumul_typed Σ (Γ ,,, Δ)) d d'.
Proof.
  cbn [List.rev] in contexts. rw /app_context -!app_assoc in contexts.
  pose proof (prefix := (All2_fold_app_inv_l
    (d :: (Δ ++ Γ)) (d' :: (Δ' ++ Γ)) (List.rev Ξ) (List.rev Ξ')
    ltac:(cbn; rw !length_app lengths; reflexivity) contexts).1).
  depelim prefix. split; assumption.
Qed.

(** Transport instances through an entire telescope. The two consumed
    prefixes may contain convertible definitions with different bodies. *)
Lemma ctx_inst_telescope_conversion_aux Γ (base : wf_local Σ Γ) Ξ :
  forall Ξ' Δ Δ' σ σ' args,
    wf_local Σ (Γ ,,, Δ ,,, List.rev Ξ) ->
    wf_local Σ (Γ ,,, Δ' ,,, List.rev Ξ') ->
    conv_ctx Σ (Γ ,,, Δ ,,, List.rev Ξ) (Γ ,,, Δ' ,,, List.rev Ξ') ->
    conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ' ->
    ctx_inst (typing Σ) Γ args (subst_telescope σ 0 Ξ) ->
    ctx_inst (typing Σ) Γ args (subst_telescope σ' 0 Ξ').
Proof.
  induction Ξ as [|d Ξ ih]; intros Ξ' Δ Δ' σ σ' args source target contexts subs typed;
    pose proof (prefix_lengths := conv_subslet2_ctx_length subs);
    pose proof (full_lengths := All2_fold_length contexts);
    destruct Ξ' as [|d' Ξ'].
  - cbn in typed |- *. exact typed.
  - exfalso. unfold app_context in full_lengths. rw !length_app !List.length_rev in full_lengths. cbn in full_lengths. lia.
  - exfalso. unfold app_context in full_lengths. rw !length_app !List.length_rev in full_lengths. cbn in full_lengths. lia.
  - destruct (conv_ctx_telescope_tip prefix_lengths contexts) as [prefix declarations].
    cbn [List.rev] in source, target, contexts.
    rw /app_context -!app_assoc in source, target, contexts.
    pose proof (source_head := (All_local_env_app_inv source).1).
    pose proof (target_head := (All_local_env_app_inv target).1).
    pose proof (source_prefix := (All_local_env_tip source_head).1).
    pose proof (target_prefix := (All_local_env_tip target_head).1).
    pose proof (back := conv_ctx_sym (wfΣ := w) source_prefix target_prefix prefix).
    destruct declarations as [na na' T T' sd sd' names sorts [domains sorted]
      |na na' b T b' T' sd sd' names sorts [bodies body_typed] [domains sorted]].
    + rw PCUICContextSubst.subst_telescope_cons in typed.
      rw PCUICContextSubst.subst_telescope_cons.
      depelim typed.
      pose proof (types := paired_substitution_conversion base target_prefix back subs domains).
      cbn in types.
      pose proof (sorted' := (cumul_typing w _ _ _ _ _ types).2).
      assert (argument' : typing Σ Γ i (subst0 σ' T')).
      { eapply type_Cumul; [eassumption|exact sorted'|exact types]. }
      constructor; [exact argument'|].
      change (ctx_inst (typing Σ) Γ inst (subst_telescope [i] 0 (subst_telescope σ' 1 Ξ'))).
      rw -(PCUICCtxInst.subst_app_telescope [i] σ' 0 Ξ').
      eapply (ih Ξ' (Δ ,, vass na sd T) (Δ' ,, vass na' sd' T')
        (i :: σ) (i :: σ')).
      * exact source.
      * exact target.
      * exact contexts.
      * econstructor; [exact subs|eassumption|exact argument'|].
        apply cumul_Refl. eassumption.
      * rw (PCUICCtxInst.subst_app_telescope [i] σ 0 Ξ).
        eassumption.
    + rw PCUICContextSubst.subst_telescope_cons in typed.
      rw PCUICContextSubst.subst_telescope_cons.
      depelim typed. constructor.
      rw -(PCUICCtxInst.subst_app_telescope [subst0 σ' b'] σ' 0 Ξ').
      eapply (ih Ξ' (Δ ,, vdef na sd b T) (Δ' ,, vdef na' sd' b' T')
        (subst0 σ b :: σ) (subst0 σ' b' :: σ')).
      * exact source.
      * exact target.
      * exact contexts.
      * econstructor; [exact subs| | |].
        -- exact (substitution (Δ := []) (conv_subslet2_left subs)
             (unlift_TermTyp (All_local_env_tip source_head).2)).
        -- exact (substitution (Δ := []) (conv_subslet2_right subs)
             (unlift_TermTyp (All_local_env_tip target_head).2)).
        -- exact (paired_substitution_conversion base target_prefix back subs bodies).
      * rw (PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 Ξ).
        eassumption.
Qed.

Lemma cumul_ctx_inst_telescope_conversion_aux Γ (base : wf_local Σ Γ) Ξ :
  forall Ξ' Δ Δ' σ σ' args args',
    wf_local Σ (Γ ,,, Δ ,,, List.rev Ξ) ->
    wf_local Σ (Γ ,,, Δ' ,,, List.rev Ξ') ->
    conv_ctx Σ (Γ ,,, Δ ,,, List.rev Ξ) (Γ ,,, Δ' ,,, List.rev Ξ') ->
    conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ' ->
    cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) Γ args args' (subst_telescope σ 0 Ξ) ->
    cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) Γ args args' (subst_telescope σ' 0 Ξ').
Proof.
  induction Ξ as [|d Ξ ih]; intros Ξ' Δ Δ' σ σ' args args' source target contexts subs typed;
    pose proof (prefix_lengths := conv_subslet2_ctx_length subs);
    pose proof (full_lengths := All2_fold_length contexts);
    destruct Ξ' as [|d' Ξ'].
  - cbn in typed |- *. exact typed.
  - exfalso. unfold app_context in full_lengths. rw !length_app !List.length_rev in full_lengths. cbn in full_lengths. lia.
  - exfalso. unfold app_context in full_lengths. rw !length_app !List.length_rev in full_lengths. cbn in full_lengths. lia.
  - destruct (conv_ctx_telescope_tip prefix_lengths contexts) as [prefix declarations].
    cbn [List.rev] in source, target, contexts.
    rw /app_context -!app_assoc in source, target, contexts.
    pose proof (source_head := (All_local_env_app_inv source).1).
    pose proof (target_head := (All_local_env_app_inv target).1).
    pose proof (source_prefix := (All_local_env_tip source_head).1).
    pose proof (target_prefix := (All_local_env_tip target_head).1).
    pose proof (back := conv_ctx_sym (wfΣ := w) source_prefix target_prefix prefix).
    destruct declarations as [na na' T T' sd sd' names sorts [domains sorted]
      |na na' b T b' T' sd sd' names sorts [bodies body_typed] [domains sorted]].
    + rw PCUICContextSubst.subst_telescope_cons in typed.
      rw PCUICContextSubst.subst_telescope_cons.
      depelim typed.
      pose proof (types := paired_substitution_conversion base target_prefix back subs domains).
      cbn in types.
      pose proof (sorted' := (cumul_typing w _ _ _ _ _ types).2).
      match goal with comparison : cumulSpec0 typing Σ Γ Conv ?left ?right ?old_type |- _ =>
        pose proof (source_argument := (cumul_typing w _ _ _ _ _ comparison).1);
        assert (argument' : typing Σ Γ left (subst0 σ' T'))
          by (eapply type_Cumul; [exact source_argument|exact sorted'|exact types]);
        assert (compared' : cumulSpec0 typing Σ Γ Conv left right (subst0 σ' T'))
          by (eapply cumul_Cumul; [exact comparison|exact sorted'|exact types])
      end.
      constructor; [exact compared'|].
      change (cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
        Γ inst inst' (subst_telescope [i] 0 (subst_telescope σ' 1 Ξ'))).
      rw -(PCUICCtxInst.subst_app_telescope [i] σ' 0 Ξ').
      eapply (ih Ξ' (Δ ,, vass na sd T) (Δ' ,, vass na' sd' T')
        (i :: σ) (i :: σ')).
      * exact source.
      * exact target.
      * exact contexts.
      * econstructor; [exact subs|eassumption|exact argument'|].
        apply cumul_Refl. eassumption.
      * rw (PCUICCtxInst.subst_app_telescope [i] σ 0 Ξ).
        eassumption.
    + rw PCUICContextSubst.subst_telescope_cons in typed.
      rw PCUICContextSubst.subst_telescope_cons.
      depelim typed. constructor.
      rw -(PCUICCtxInst.subst_app_telescope [subst0 σ' b'] σ' 0 Ξ').
      eapply (ih Ξ' (Δ ,, vdef na sd b T) (Δ' ,, vdef na' sd' b' T')
        (subst0 σ b :: σ) (subst0 σ' b' :: σ')).
      * exact source.
      * exact target.
      * exact contexts.
      * econstructor; [exact subs| | |].
        -- exact (substitution (Δ := []) (conv_subslet2_left subs)
             (unlift_TermTyp (All_local_env_tip source_head).2)).
        -- exact (substitution (Δ := []) (conv_subslet2_right subs)
             (unlift_TermTyp (All_local_env_tip target_head).2)).
        -- exact (paired_substitution_conversion base target_prefix back subs bodies).
      * rw (PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 Ξ).
        eassumption.
Qed.

Lemma ctx_inst_telescope_conversion {Γ args Ξ Ξ'}
    (base : wf_local Σ Γ)
    (source : wf_local Σ (Γ ,,, List.rev Ξ))
    (target : wf_local Σ (Γ ,,, List.rev Ξ'))
    (contexts : conv_ctx Σ (Γ ,,, List.rev Ξ') (Γ ,,, List.rev Ξ))
    (typed : ctx_inst (typing Σ) Γ args Ξ) :
  ctx_inst (typing Σ) Γ args Ξ'.
Proof.
  assert (typed' : ctx_inst (typing Σ) Γ args (subst_telescope [] 0 Ξ)).
  { rw PCUICCtxInst.subst_telescope_empty. exact typed. }
  pose proof (transported := ctx_inst_telescope_conversion_aux Γ base Ξ Ξ'
    [] [] [] [] args source target
    (conv_ctx_sym (wfΣ := w) target source contexts) (conv_subslet2_nil Γ) typed').
  rw PCUICCtxInst.subst_telescope_empty in transported. exact transported.
Qed.

Lemma cumul_ctx_inst_telescope_conversion {Γ args args' Ξ Ξ'}
    (base : wf_local Σ Γ)
    (source : wf_local Σ (Γ ,,, List.rev Ξ))
    (target : wf_local Σ (Γ ,,, List.rev Ξ'))
    (contexts : conv_ctx Σ (Γ ,,, List.rev Ξ') (Γ ,,, List.rev Ξ))
    (compared : cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
      Γ args args' Ξ) :
  cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) Γ args args' Ξ'.
Proof.
  assert (compared' : cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    Γ args args' (subst_telescope [] 0 Ξ)).
  { rw PCUICCtxInst.subst_telescope_empty. exact compared. }
  pose proof (transported := cumul_ctx_inst_telescope_conversion_aux Γ base Ξ Ξ'
    [] [] [] [] args args' source target
    (conv_ctx_sym (wfΣ := w) target source contexts) (conv_subslet2_nil Γ) compared').
  rw PCUICCtxInst.subst_telescope_empty in transported. exact transported.
Qed.

(** Extending an ambient conversion with the same well-formed declarations
    preserves conversion, including the recorded sorts. *)
Lemma conv_ctx_extend {Γ Γ' Ξ}
    (contexts : conv_ctx Σ Γ' Γ) (base : wf_local Σ Γ')
    (source : wf_local Σ (Γ ,,, Ξ)) :
  wf_local Σ (Γ' ,,, Ξ) * conv_ctx Σ (Γ' ,,, Ξ) (Γ ,,, Ξ).
Proof.
  pose proof (decls := (All_local_env_app_inv source).2).
  induction Ξ as [|d Ξ ih] in decls |- *.
  - exact (base, contexts).
  - destruct (All_local_rel_tip decls) as [tail hd].
    destruct (ih tail) as [localenv related].
    assert (hd' : lift_typing0 (typing Σ (Γ' ,,, Ξ))
      (j_decl_s d (Some d.(decl_sort)))).
    { eapply lift_typing_impl; [exact hd|].
      intros t T ht. exact (context_conversion_typing (wfΣ := w) related localenv ht). }
    split.
    + exact (All_local_env_snoc localenv hd').
    + constructor; [exact related|exact (cumul_pb_decls_refl hd')].
Qed.

Lemma conv_ctx_insert_aux {Γ Γ' args args' indices indices'}
    (arguments : conv_ctx Σ (Γ ,,, args) (Γ' ,,, args'))
    (lengths : #|args| = #|args'|)
    (localargs : wf_local Σ (Γ ,,, args))
    (source : wf_local Σ (Γ ,,, indices))
    (indices_related : All2_fold (fun Ξ _ =>
      All_decls_alpha_pb Conv (compare_sort Σ Conv) (cumul_typed Σ (Γ ,,, Ξ)))
      indices indices') :
  conv_ctx Σ (Γ ,,, args ,,, lift_context #|args| 0 indices)
    (Γ' ,,, args' ,,, lift_context #|args'| 0 indices').
Proof.
  induction indices_related as [|d d' Ξ Ξ' related ih declarations] in source |- *.
  - exact arguments.
  - pose proof (tail_typed := (All_local_env_tip source).1).
    pose proof (tail_lengths := All2_fold_length related).
    rw !lift_context_snoc0 !Nat.add_0_r.
    constructor; [exact (ih tail_typed)|].
    rw -lengths -tail_lengths.
    destruct declarations as [na na' T T' sd sd' names sorts [domains sorted]
      |na na' b T b' T' sd sd' names sorts [bodies body_typed] [domains sorted]];
      cbn [lift_decl map_decl].
    + eapply all_decls_alpha_vass; [exact names|exact sorts|]. split.
      * exact (weakening_cumulSpec0 (wfΣ := w) localargs
          (wf_local_closed_context tail_typed) domains).
      * exact (weakening_typing (wfΣ := w) localargs sorted).
    + eapply all_decls_alpha_vdef; [exact names|exact sorts| |].
      * split.
        -- exact (weakening_cumulSpec0 (wfΣ := w) localargs
             (wf_local_closed_context tail_typed) bodies).
        -- exact (weakening_typing (wfΣ := w) localargs body_typed).
      * split.
        -- exact (weakening_cumulSpec0 (wfΣ := w) localargs
             (wf_local_closed_context tail_typed) domains).
        -- exact (weakening_typing (wfΣ := w) localargs sorted).
Qed.

(** Insert convertible constructor argument contexts between the parameters
    and arity indices. The arity declarations are lifted past those arguments. *)
Lemma conv_ctx_insert {Γ Γ' args args' indices indices'}
    (parameters : conv_ctx Σ Γ Γ')
    (arguments : conv_ctx Σ (Γ ,,, args) (Γ' ,,, args'))
    (arities : conv_ctx Σ (Γ ,,, indices) (Γ' ,,, indices'))
    (localargs : wf_local Σ (Γ ,,, args))
    (source : wf_local Σ (Γ ,,, indices)) :
  conv_ctx Σ (Γ ,,, args ,,, lift_context #|args| 0 indices)
    (Γ' ,,, args' ,,, lift_context #|args'| 0 indices').
Proof.
  pose proof (parameter_lengths := All2_fold_length parameters).
  pose proof (argument_lengths := All2_fold_length arguments).
  unfold app_context in argument_lengths. rw !length_app in argument_lengths.
  assert (lengths : #|args| = #|args'|) by lia.
  pose proof (indices_related := (All2_fold_app_inv_l Γ Γ' indices indices'
    parameter_lengths arities).2).
  exact (conv_ctx_insert_aux arguments lengths localargs source indices_related).
Qed.
End TelescopeTransport.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} (w : wf Σ)
  (inj : Property1 Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
  (comparison : DeclarativeComparisonInjectivity Σ) (budget head : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Definition normalize := normalization_from_deep_normalization (sq w) (sq norm)
  (sq inj) (sq comparison) guards.
Local Abbreviation search :=
  (infer_template (sq w) (sq inj) (sq norm) (sq comparison) normalize budget head guards).
Local Abbreviation check :=
  (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards budget head).

(** Keep the unconsumed telescope fixed and relate the two substitution
    prefixes. Each recovered index extends that relation, so subsequent
    dependent domains and local definitions may change by conversion. *)
Lemma check_ctx_inst_converted_aux Γ Ξ :
  forall Δ σ σ' rawargs args,
    ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev Ξ) ∥ ->
    ∥ conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ ∥ ->
    ∥ ctx_inst (typing Σ) Γ args (subst_telescope σ 0 Ξ) ∥ ->
    forall fuel, All2 (argument_inference_agreement (search fuel) Γ) rawargs args ->
    forall hwΓ hss hΞ,
    {result & (check fuel Γ hwΓ Δ σ' hss Ξ hΞ rawargs = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
        Γ args result.π1 (subst_telescope σ 0 Ξ) ∥}.
Proof.
  induction Ξ as [|[na [b|] T sd] Ξ ih];
    intros Δ σ σ' rawargs args hw hsub typed fuel ready hwΓ hss hΞ.
  - assert (nilargs : args = []).
    { destruct typed as [typed0]. cbn in typed0. depelim typed0. reflexivity. }
    subst args. depelim ready.
    eexists. split; [reflexivity|]. apply sq. constructor.
  - rw PCUICContextSubst.subst_telescope_cons in typed.
    pose proof (tail_typed := ctx_inst_def_squashed typed).
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (extended : ∥ conv_subslet2 (Σ := Σ) Γ
      (subst0 σ b :: σ) (subst0 σ' b :: σ')
      (Δ ,, vdef na sd b T) (Δ ,, vdef na sd b T) ∥).
    { destruct hsub as [sub0]. destruct hw as [hw0].
      pose proof (hwhead := (All_local_env_app_inv hw0).1).
      pose proof (hwΔ := (All_local_env_tip hwhead).1).
      pose proof (hb := unlift_TermTyp (All_local_env_tip hwhead).2).
      pose proof (hwbase := (All_local_env_app_inv hwΔ).1).
      apply sq. econstructor;
        [exact sub0
        |exact (substitution (Δ := []) (conv_subslet2_left sub0) hb)
        |exact (substitution (Δ := []) (conv_subslet2_right sub0) hb)
        |exact (typing_subst_congr_list2 hwbase hwΔ (cumul_ctx_pb_refl hwΔ) sub0 hb)]. }
    rw -(PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 Ξ) in tail_typed.
    cbn [check_ctx_inst].
    match goal with |- context [check_ctx_inst _ _ _ _ _ _ _ _ _ _ _ _ ?sub _ ?tele _] =>
      pose (tail_sub := sub); pose (tail_tele := tele)
    end.
    destruct (ih (Δ ,, vdef na sd b T) _ _ _ _ hw extended tail_typed fuel ready
      hwΓ tail_sub tail_tele) as [result [success compared]].
    unfold tail_sub, tail_tele in success. rw success.
    destruct result as [args' certificate]. eexists. split; [reflexivity|].
    change (∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
      Γ args args' (subst_telescope σ 0 (vdef na sd b T :: Ξ)) ∥).
    destruct compared as [compared0].
    rw PCUICContextSubst.subst_telescope_cons. apply sq. constructor.
    rw (PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 Ξ) in compared0.
    exact compared0.
  - destruct args as [|arg args];
      [exfalso; rw PCUICContextSubst.subst_telescope_cons in typed;
       destruct typed as [typed0]; depelim typed0|].
    depelim ready.
    rw PCUICContextSubst.subst_telescope_cons in typed.
    pose proof (parts := ctx_inst_ass_squashed typed).
    pose proof (head_typed := map_squash fst parts).
    pose proof (tail_typed := map_squash snd parts).
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (types : ∥ cumulSpec0 typing Σ Γ Conv (subst0 σ T) (subst0 σ' T)
      (tSort sd) ∥).
    { destruct hsub as [sub0]. destruct hw as [hw0].
      pose proof (hwhead := (All_local_env_app_inv hw0).1).
      pose proof (hwΔ := (All_local_env_tip hwhead).1).
      pose proof (hT := unlift_TypUniv (All_local_env_tip hwhead).2).
      pose proof (hwbase := (All_local_env_app_inv hwΔ).1).
      apply sq.
      exact (typing_subst_congr_list2 hwbase hwΔ (cumul_ctx_pb_refl hwΔ) sub0 hT). }
    match goal with h : argument_inference_agreement _ _ _ _ |- _ =>
      destruct (h hwΓ) as [inferred [found subjects]]
    end.
    pose proof (subjects' := sq2 (fun p q => reconstructed_subject_retype w p.π2 q)
      subjects head_typed).
    rw -(PCUICCtxInst.subst_app_telescope [arg] σ 0 Ξ) in tail_typed.
    cbn [check_ctx_inst]. unfold check_template.
    rw found.
    match goal with |- context [check_inferred _ _ _ _ _ _ _ ?sorting _] =>
      destruct (answered (check_reconstructed_cast w inj norm comparison normalize
        budget head sorting types inferred subjects'))
        as [[arg' harg'] [checked subjects'']]
    end.
    rw checked.
    assert (extended : ∥ conv_subslet2 (Σ := Σ) Γ (arg :: σ) (arg' :: σ')
      (Δ ,, vass na sd T) (Δ ,, vass na sd T) ∥).
    { destruct hsub as [sub0]. destruct harg' as [[typed' read]].
      destruct subjects'' as [subjects0]. destruct head_typed as [typed0].
      apply sq. econstructor; eassumption. }
    match goal with |- context [check_ctx_inst _ _ _ _ _ _ _ _ _ _ _ _ ?sub _ ?tele _] =>
      pose (tail_sub := sub); pose (tail_tele := tele)
    end.
    destruct (ih (Δ ,, vass na sd T) _ _ _ _ hw extended tail_typed fuel ready
      hwΓ tail_sub tail_tele) as [result [success compared]].
    unfold tail_sub, tail_tele in success. rw success.
    destruct result as [args' certificate]. eexists. split; [reflexivity|].
    destruct compared as [compared0]. destruct subjects'' as [subjects0].
    change (∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
      Γ (arg :: args) (arg' :: args') (subst_telescope σ 0 (vass na sd T :: Ξ)) ∥).
    rw PCUICContextSubst.subst_telescope_cons.
    apply sq. constructor; [exact subjects0|].
    rw (PCUICCtxInst.subst_app_telescope [arg] σ 0 Ξ) in compared0.
    exact compared0.
Qed.

Context (rec_compat : annotation_recursive_compatibility (Σ := Σ)).
Local Definition settings : validation_settings Σ :=
  {| validation_environment := w; validation_injectivity := inj;
     validation_normalization := norm; validation_comparison_injectivity := comparison;
     validation_normalizer := normalize; validation_conversion_budget := budget;
     validation_head_fuel := head; validation_guard := guards |}.

(** The bound comes solely from inference of the source arguments. Target
    telescope types, their annotations, and their certificates can vary at
    every fuel value. Typing transport to those types is a separate premise. *)
Theorem check_ctx_inst_target_complete {Γ args Ξ}
    (typed : ctx_inst (typing Σ) Γ args Ξ) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall Ξ' hwΓ' hΞ',
    ∥ ctx_inst (typing Σ) Γ' args Ξ' ∥ ->
    {result & (check fuel Γ' hwΓ' [] [] (sq (emptyslet Σ Γ')) Ξ' hΞ'
      (map trans args) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
        Γ' args result.π1 Ξ' ∥}).
Proof.
  assert (children : ctx_inst (fun Γ t A => typing Σ Γ t A *
    typed_erasure_reconstruction Σ Γ t A) Γ args Ξ).
  { eapply ctx_inst_impl; [exact typed|].
    intros t A ht. split; [exact ht|].
    intros config compatible. exact (typed_erasure_inference_complete config compatible ht). }
  destruct (erased_arguments_complete children settings rec_compat) as [bound complete].
  exists bound. intros fuel enough Γ' contexts Ξ' hwΓ' hΞ' arguments.
  pose proof (source_wf := sq2 (fun g h => wf_tele_context h g) hwΓ' hΞ').
  assert (arguments' : ∥ ctx_inst (typing Σ) Γ' args (subst_telescope [] 0 Ξ') ∥).
  { rw PCUICCtxInst.subst_telescope_empty. exact arguments. }
  destruct (check_ctx_inst_converted_aux Γ' Ξ' [] [] [] (map trans args) args
    source_wf (sq (conv_subslet2_nil Γ')) arguments' fuel (complete fuel enough Γ' contexts)
    hwΓ' (sq (emptyslet Σ Γ')) hΞ') as [result [found compared]].
  exists result. split; [exact found|].
  set (values := result.π1) in *.
  rw PCUICCtxInst.subst_telescope_empty in compared. exact compared.
Qed.

(** Recovered telescope certificates supply typing by context conversion;
    callers only provide conversion of the full contexts, not an instance
    typing judgement for the reconstructed telescope. *)
Theorem check_ctx_inst_recovered_complete {Γ args Ξ}
    (typed : ctx_inst (typing Σ) Γ args Ξ)
    (source : wf_local Σ (Γ ,,, List.rev Ξ)) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall Ξ' hwΓ' hΞ',
    ∥ conv_ctx Σ (Γ' ,,, List.rev Ξ') (Γ ,,, List.rev Ξ) ∥ ->
    {result & (check fuel Γ' hwΓ' [] [] (sq (emptyslet Σ Γ')) Ξ' hΞ'
      (map trans args) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
        Γ' args result.π1 Ξ' ∥}).
Proof.
  destruct (check_ctx_inst_target_complete typed) as [bound complete].
  exists bound. intros fuel enough Γ' contexts Ξ' hwΓ' hΞ' telescopes.
  apply (complete fuel enough Γ' contexts Ξ' hwΓ' hΞ').
  destruct contexts as [contexts0]. destruct hwΓ' as [base].
  destruct hΞ' as [tele]. destruct telescopes as [telescopes0].
  destruct (conv_ctx_extend w contexts0 base source) as [source' extended].
  pose proof (target := wf_tele_context tele base).
  pose proof (back := conv_ctx_sym (wfΣ := w) source' source extended).
  pose proof (related := conv_ctx_trans (wfΣ := w) target source telescopes0 back).
  apply sq. exact (ctx_inst_telescope_conversion w base source' target related
    (ctx_inst_cumul_ctx (wfΣ := w) typed (conv_ctx_cumul_ctx contexts0) base)).
Qed.

(** When the telescope stays fixed, ambient context conversion supplies the
    target instance typing, so no extra typing hypothesis is needed. *)
Corollary check_ctx_inst_complete {Γ args Ξ}
    (typed : ctx_inst (typing Σ) Γ args Ξ) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hwΓ' hΞ,
    {result & (check fuel Γ' hwΓ' [] [] (sq (emptyslet Σ Γ')) Ξ hΞ
      (map trans args) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
        Γ' args result.π1 Ξ ∥}).
Proof.
  destruct (check_ctx_inst_target_complete typed) as [bound complete].
  exists bound. intros fuel enough Γ' contexts hwΓ' hΞ.
  apply (complete fuel enough Γ' contexts Ξ hwΓ' hΞ).
  exact (sq3 (fun c g i => ctx_inst_cumul_ctx (wfΣ := w) i
    (conv_ctx_cumul_ctx c) g) contexts hwΓ' (sq typed)).
Qed.
End Completeness.
