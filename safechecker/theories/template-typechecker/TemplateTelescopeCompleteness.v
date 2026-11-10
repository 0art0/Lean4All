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
From MetaRocq.SafeChecker Require Import PCUICGuardAnnotationInterface TemplateBidirectional TemplateAnnotationSearch TemplateCheckCompleteness.
From MetaRocq.PCUIC Require Import PCUICTelescopeType.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TelescopeTransport.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (w : wf Σ).

(** Both the substitution entries and the declarations they instantiate may
    change. In particular, local definitions need two different substitutions. *)
Lemma paired_substitution_conversion {Γ Δ Δ' σ σ' t u A}
    (base : wf_local Σ Γ) (target : wf_local Σ (Γ ,,, Δ'))
    (contexts : conv_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ))
    (substitutions : conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ')
    (terms : convSpec0 typing Σ (Γ ,,, Δ)  t u A) :
  convSpec0 typing Σ Γ  (subst0 σ t) (subst0 σ' u) (subst0 σ A).
Proof.
  pose proof (left := (conv_typing w _  _ _ _ terms).1).
  pose proof (first := typing_subst_congr_list2 base target
    (contexts) substitutions left).
  pose proof (moved := context_conversion_convSpec0 (wfΣ := w) contexts target terms).
  pose proof (second := conv_subslet_subst_conv base target
    (conv_subslet2_right substitutions) moved).
  eapply conv_Trans; [exact (wf_local_closed_context base)|exact first|].
  exact (reconstructed_subject_retype w second (conv_typing w _  _ _ _ first).2).
Qed.

Lemma conv_ctx_telescope_tip {Γ Δ Δ' d d' Ξ Ξ'}
    (lengths : #|Δ| = #|Δ'|)
    (contexts : conv_ctx Σ (Γ ,,, Δ ,,, List.rev (d :: Ξ))
      (Γ ,,, Δ' ,,, List.rev (d' :: Ξ'))) :
  conv_ctx Σ (Γ ,,, Δ) (Γ ,,, Δ') *
  All_decls_alpha  (compare_sort Σ Conv) (conv_typed Σ (Γ ,,, Δ)) d d'.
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
      pose proof (sorted' := (conv_typing w _  _ _ _ types).2).
      assert (argument' : typing Σ Γ i (subst0 σ' T')).
      { eapply type_Conv; [eassumption|exact sorted'|exact types]. }
      constructor; [exact argument'|].
      change (ctx_inst (typing Σ) Γ inst (subst_telescope [i] 0 (subst_telescope σ' 1 Ξ'))).
      rw -(PCUICCtxInst.subst_app_telescope [i] σ' 0 Ξ').
      eapply (ih Ξ' (Δ ,, vass na sd T) (Δ' ,, vass na' sd' T')
        (i :: σ) (i :: σ')).
      * exact source.
      * exact target.
      * exact contexts.
      * econstructor; [exact subs|eassumption|exact argument'|].
        apply conv_Refl. eassumption.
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

Lemma conv_ctx_inst_telescope_conversion_aux Γ (base : wf_local Σ Γ) Ξ :
  forall Ξ' Δ Δ' σ σ' args args',
    wf_local Σ (Γ ,,, Δ ,,, List.rev Ξ) ->
    wf_local Σ (Γ ,,, Δ' ,,, List.rev Ξ') ->
    conv_ctx Σ (Γ ,,, Δ ,,, List.rev Ξ) (Γ ,,, Δ' ,,, List.rev Ξ') ->
    conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ' ->
    conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ  t u A) Γ args args' (subst_telescope σ 0 Ξ) ->
    conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ  t u A) Γ args args' (subst_telescope σ' 0 Ξ').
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
      pose proof (sorted' := (conv_typing w _  _ _ _ types).2).
      match goal with comparison : convSpec0 typing Σ Γ  ?left ?right ?old_type |- _ =>
        pose proof (source_argument := (conv_typing w _  _ _ _ comparison).1);
        assert (argument' : typing Σ Γ left (subst0 σ' T'))
          by (eapply type_Conv; [exact source_argument|exact sorted'|exact types]);
        assert (compared' : convSpec0 typing Σ Γ  left right (subst0 σ' T'))
          by (eapply conv_Conv; [exact comparison|exact sorted'|exact types])
      end.
      constructor; [exact compared'|].
      change (conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ  t u A)
        Γ inst inst' (subst_telescope [i] 0 (subst_telescope σ' 1 Ξ'))).
      rw -(PCUICCtxInst.subst_app_telescope [i] σ' 0 Ξ').
      eapply (ih Ξ' (Δ ,, vass na sd T) (Δ' ,, vass na' sd' T')
        (i :: σ) (i :: σ')).
      * exact source.
      * exact target.
      * exact contexts.
      * econstructor; [exact subs|eassumption|exact argument'|].
        apply conv_Refl. eassumption.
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

Lemma conv_ctx_inst_telescope_conversion {Γ args args' Ξ Ξ'}
    (base : wf_local Σ Γ)
    (source : wf_local Σ (Γ ,,, List.rev Ξ))
    (target : wf_local Σ (Γ ,,, List.rev Ξ'))
    (contexts : conv_ctx Σ (Γ ,,, List.rev Ξ') (Γ ,,, List.rev Ξ))
    (compared : conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ  t u A)
      Γ args args' Ξ) :
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ  t u A) Γ args args' Ξ'.
Proof.
  assert (compared' : conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ  t u A)
    Γ args args' (subst_telescope [] 0 Ξ)).
  { rw PCUICCtxInst.subst_telescope_empty. exact compared. }
  pose proof (transported := conv_ctx_inst_telescope_conversion_aux Γ base Ξ Ξ'
    [] [] [] [] args args' source target
    (conv_ctx_sym (wfΣ := w) target source contexts) (conv_subslet2_nil Γ) compared').
  rw PCUICCtxInst.subst_telescope_empty in transported. exact transported.
Qed.
End TelescopeTransport.
