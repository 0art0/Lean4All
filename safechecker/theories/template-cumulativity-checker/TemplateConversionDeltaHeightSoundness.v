(* Distributed under the terms of the MIT license. *)
(** One-head unfolding preserves typed conversion, regardless of the hints. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICNormalCertificate
  PCUICNormalInjectivity PCUICDeepNormal PCUICComputationalNormalCertification PCUICChainCollapse.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionDeltaHeights.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From Equations.Prop Require Import DepElim.
Import ListNotations TemplateDeltaHeights.
Import TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma unfold_head_mkApps declarations f args :
  unfold_head declarations (Ast.mkApps f args) =
  option_map (fun f' => Ast.mkApps f' args) (unfold_head declarations f).
Proof.
  destruct args as [|a args]; [now rewrite !AstUtils.mkApps_nil; destruct (unfold_head declarations f)|].
  destruct f; cbn [Ast.mkApps unfold_head]; try reflexivity.
  destruct (unfold_head declarations f) as [next|]; cbn; [|reflexivity].
  change (Some (Ast.mkApps next (args0 ++ a :: args)) =
    Some (Ast.mkApps (Ast.mkApps next args0) (a :: args))).
  now rewrite AstUtils.mkApps_app.
Qed.
Lemma beta_apply_nonlambda f args : Ast.isLambda f = false ->
  beta_apply f args = Ast.mkApps f args.
Proof.
  destruct args as [|a args]; [reflexivity|].
  destruct f; cbn [Ast.isLambda beta_apply]; intro different; try reflexivity; discriminate.
Qed.
Lemma mkApps_nonlambda f a args : Ast.isLambda (Ast.mkApps f (a :: args)) = false.
Proof. destruct f; reflexivity. Qed.
Lemma beta_apply_app f args tail :
  beta_apply (beta_apply f args) tail = beta_apply f (args ++ tail).
Proof.
  revert f. induction args as [|a args IH]; intro f; [reflexivity|].
  destruct f; cbn [beta_apply]; try apply IH.
  all: rewrite (beta_apply_nonlambda _ _ (mkApps_nonlambda _ _ _)).
  all: now rewrite AstUtils.mkApps_app.
Qed.
Lemma expose_beta_mkApps f args :
  expose_beta (Ast.mkApps f args) = beta_apply (expose_beta f) args.
Proof.
  destruct args as [|a args]; [reflexivity|].
  destruct f; cbn [Ast.mkApps expose_beta]; try reflexivity.
  symmetry. apply beta_apply_app.
Qed.
Section Soundness.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (constants : template_constants_translated Σ declarations).

Lemma converted_application_head {Γ na sa sb D B f f' a A} :
  typing Σ Γ (tApp na sa sb D B f a) A ->
  convSpec0 typing Σ Γ f f' (tProd na sa sb D B) ->
  convSpec0 typing Σ Γ (tApp na sa sb D B f a) (tApp na sa sb D B f' a) A.
Proof.
  intros typed converted. destruct (inversion_App_parts typed) as (hj & hB & hf & ha).
  eapply (conversion_retype wfΣ); [|exact typed].
  eapply conv_App.
  - reflexivity.
  - apply eq_sort_refl.
  - exact (typing_wf_sort wfΣ (conv_boundary_vass_typ hj)).
  - apply eq_sort_refl.
  - exact (typing_wf_sort wfΣ hB).
  - exact hj.
  - exact (conv_Refl typing Σ Γ D (tSort sa) (conv_boundary_vass_typ hj)).
  - exact (conv_Refl typing Σ _ B (tSort sb) hB).
  - exact converted.
  - exact (conv_Refl typing Σ Γ a D ha).
Qed.
Lemma unfold_head_sound t Γ A : typing Σ Γ t A ->
  forall raw, unfold_head declarations (trans t) = Some raw ->
  ∑ u, trans u = raw × typing Σ Γ u A × convSpec0 typing Σ Γ t u A.
Proof.
  revert Γ A. induction t; intros Γ result typed raw executed;
    try solve [cbn [trans unfold_head] in executed; discriminate].
  - (* Lift annotations erase, but the source witness retains the lift. *)
    destruct (inversion_tUp typed) as [inside [target_sort ordered]].
    destruct (IHt _ _ inside _ executed) as [next [erased [checked converted]]].
    pose proof (conv_Up typing Σ Γ t next s s' s s'
      (typing_wf_sort wfΣ inside) target_sort (typing_wf_sort wfΣ inside) target_sort
      (eq_sort_refl s) (eq_sort_refl s') ordered ordered converted) as lifted.
    pose proof (conversion_retype wfΣ lifted typed) as whole.
    exists (tUp s s' next). split; [exact erased|].
    split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole].
  - (* Applied source terms retain all their original annotations. *)
    cbn [trans] in executed. rewrite unfold_head_mkApps in executed.
    destruct (unfold_head declarations (trans t3)) as [rawf|] eqn:step; [|discriminate].
    injection executed as <-.
    destruct (IHt3 _ _ (annotated_app_head typed) _ eq_refl)
      as [f' [erased [checked converted]]].
    pose proof (converted_application_head typed converted) as whole.
    exists (tApp na sA sB t1 t2 f' t4). split; [cbn [trans]; now rewrite erased|].
    split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole].
  - (* Constant bodies are translated by the same environment lookup. *)
    destruct (inversion_Const_parts typed) as [decl [declared instance]].
    cbn [trans unfold_head] in executed. rewrite (fst constants _ _ declared) in executed.
    cbn in executed. destruct (cst_body decl) as [body|] eqn:body_eq; [|discriminate].
    injection executed as <-.
    pose proof (type_Const Σ Γ _ _ decl (typing_wf_local typed) declared instance) as principal.
    pose proof (conv_delta typing Σ Γ k decl body declared ui principal body_eq) as delta.
    pose proof (conversion_retype wfΣ delta typed) as converted.
    exists (subst_instance ui body). split; [apply trans_subst_instance|].
    split; [exact (snd (conv_typing wfΣ _ _ _ _ converted))|exact converted].
  - (* Fully applied inductive and constructor nodes never have constant heads. *)
    cbn [trans] in executed. rewrite unfold_head_mkApps in executed. discriminate.
  - cbn [trans] in executed. rewrite unfold_head_mkApps in executed. discriminate.
  - (* Primitive values cannot expose a constant head. *)
    match goal with v : PCUICAst.prim_val |- _ => destruct v as [tag payload] end.
    destruct tag; destruct payload; cbn [trans trans_prim unfold_head] in executed; discriminate.
Qed.
End Soundness.

Lemma trans_nonlambda_source t :
  (match t with tLambda _ _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
  Ast.isLambda (trans t) = false.
Proof.
  destruct t; intro allowed; try contradiction; cbn [trans]; try reflexivity.
  - apply mkApps_nonlambda.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - match goal with v : PCUICAst.prim_val |- _ => destruct v as [tag payload] end.
    destruct tag; destruct payload; reflexivity.
Qed.
Section BetaSoundness.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ).
Lemma application_beta_sound {Γ na sa sb D B nl slA slB DL BL body a A} :
  typing Σ Γ (tApp na sa sb D B (tLambda nl slA slB DL BL body) a) A ->
  typing Σ Γ (body{0 := a}) A ×
  convSpec0 typing Σ Γ (tApp na sa sb D B (tLambda nl slA slB DL BL body) a) (body{0 := a}) A.
Proof.
  apply (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads).
  apply PCUICDeepNormal.dn_beta.
Qed.
Lemma beta_apply_single_sound {Γ na sa sb D B f a A} :
  typing Σ Γ (tApp na sa sb D B f a) A ->
  ∑ u, trans u = beta_apply (trans f) [trans a] × typing Σ Γ u A ×
    convSpec0 typing Σ Γ (tApp na sa sb D B f a) u A.
Proof.
  intro typed. destruct f;
    try solve [match type of typed with
    | typing _ _ (PCUICAst.tApp ?n ?s ?r ?d ?b ?head ?arg) _ =>
      exists (PCUICAst.tApp n s r d b head arg); split;
      [change (Ast.mkApps (trans head) [trans arg] = beta_apply (trans head) [trans arg]);
       symmetry; apply beta_apply_nonlambda; apply trans_nonlambda_source; exact I
      |split; [exact typed|now apply conv_Refl]]
    end].
  - exfalso. pose proof (annotated_app_head typed) as hf.
    destruct (inversion_tUp hf) as [hX [w l]].
    pose proof (ch := typing_unique wfΣ _ _ _ _ hf (type_Up _ _ _ _ _ hX w l)).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hr].
    pose proof (la := chain_lagree wfΣ hNorm hInj hr
      ltac:(apply TypingCertificates.dn_whnf_prod) ltac:(apply TypingCertificates.dn_whnf_sort) ch).
    depelim la. cbn in *. discriminate.
  - destruct (application_beta_sound typed) as [checked converted].
    match type of checked with typing _ _ ?target _ => exists target end.
    split; [unfold PCUICAst.subst1; rewrite trans_subst; reflexivity|].
    split; assumption.
Qed.
Lemma expose_beta_sound t Γ A : typing Σ Γ t A ->
  ∑ u, trans u = expose_beta (trans t) × typing Σ Γ u A × convSpec0 typing Σ Γ t u A.
Proof.
  revert Γ A. induction t; intros Γ result typed;
    try solve [match type of typed with typing _ _ ?source _ =>
      exists source; split; [reflexivity|split; [exact typed|now apply conv_Refl]] end].
  - destruct (inversion_tUp typed) as [inside [target_sort ordered]].
    destruct (IHt _ _ inside) as [next [erased [checked converted]]].
    pose proof (conv_Up typing Σ Γ t next s s' s s'
      (typing_wf_sort wfΣ inside) target_sort (typing_wf_sort wfΣ inside) target_sort
      (eq_sort_refl s) (eq_sort_refl s') ordered ordered converted) as lifted.
    pose proof (conversion_retype wfΣ lifted typed) as whole.
    exists (tUp s s' next). split; [exact erased|].
    split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole].
  - destruct (IHt3 _ _ (annotated_app_head typed)) as [f' [erased [checked converted]]].
    pose proof (converted_application_head wfΣ typed converted) as first.
    pose proof (snd (conv_typing wfΣ _ _ _ _ first)) as middle.
    destruct (beta_apply_single_sound middle) as [last [elast [typedlast step]]].
    exists last. split.
    + cbn [trans]. rewrite expose_beta_mkApps. now rewrite <- erased.
    + split; [exact typedlast|].
      eapply conv_Trans; [exact (typing_closed_context typed)|exact first|exact step].
  - match type of typed with typing _ _ ?source _ => exists source end. split.
    + cbn [trans]. rewrite expose_beta_mkApps, beta_apply_nonlambda; reflexivity.
    + split; [exact typed|now apply conv_Refl].
  - match type of typed with typing _ _ ?source _ => exists source end. split.
    + cbn [trans]. rewrite expose_beta_mkApps, beta_apply_nonlambda; reflexivity.
    + split; [exact typed|now apply conv_Refl].
  - match type of typed with typing _ _ ?source _ => exists source end.
    split; [|split; [exact typed|now apply conv_Refl]].
    match goal with v : PCUICAst.prim_val |- _ => destruct v as [tag payload] end.
    destruct tag; destruct payload; reflexivity.
Qed.
End BetaSoundness.

Section PrefixSoundness.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (constants : template_constants_translated Σ declarations).
Definition rewrites Γ A t raw :=
  ∑ u, trans u = raw × typing Σ Γ u A × convSpec0 typing Σ Γ t u A.
Lemma rewrites_refl Γ A t : typing Σ Γ t A -> rewrites Γ A t (trans t).
Proof. intro typed. exists t. split; [reflexivity|split; [exact typed|now apply conv_Refl]]. Qed.
Lemma rewrites_trans {Γ A t middle raw} : convSpec0 typing Σ Γ t middle A ->
  rewrites Γ A middle raw -> rewrites Γ A t raw.
Proof.
  intros first [last [erased [typed step]]]. exists last. split; [exact erased|].
  split; [exact typed|]. eapply conv_Trans;
    [exact (typing_closed_context (fst (conv_typing wfΣ _ _ _ _ first)))|exact first|exact step].
Qed.
Lemma unfold_beta_sound t Γ A : typing Σ Γ t A -> forall raw,
  unfold_head declarations (trans t) = Some raw -> rewrites Γ A t (expose_beta raw).
Proof.
  intros typed raw computed.
  destruct (unfold_head_sound wfΣ constants _ _ _ typed _ computed)
    as [middle [erased [checked first]]].
  destruct (expose_beta_sound wfΣ hNorm hInj hHeads _ _ _ checked)
    as [last [elast [tlast final]]].
  eapply rewrites_trans; [exact first|]. exists last. split;
    [now rewrite <- erased|split; assumption].
Qed.
Lemma next_sound t u Γ A B : typing Σ Γ t A -> typing Σ Γ u B ->
  forall q, next declarations (trans t,trans u) = Some q ->
  rewrites Γ A t q.1 × rewrites Γ B u q.2.
Proof.
  intros left right. apply next_preserves.
  - now apply rewrites_refl.
  - now apply rewrites_refl.
  - now apply unfold_beta_sound.
  - now apply unfold_beta_sound.
Qed.
Lemma steps_sound p q (path : steps declarations p q) :
  forall t u Γ A B, p = (trans t,trans u) -> typing Σ Γ t A -> typing Σ Γ u B ->
  rewrites Γ A t q.1 × rewrites Γ B u q.2.
Proof.
  induction path as [p q step|p r q step rest IH]; intros t u Γ A B erased left right; subst p.
  - exact (next_sound t u Γ A B left right _ step).
  - destruct (next_sound t u Γ A B left right _ step)
      as [[t1 [et1 [ct1 dt1]]] [u1 [eu1 [cu1 du1]]]].
    assert (at_r : r = (trans t1,trans u1)) by (rewrite et1, eu1; now destruct r).
    destruct (IH t1 u1 Γ A B at_r ct1 cu1) as [tailL tailR].
    split; eapply rewrites_trans; eassumption.
Qed.
Theorem schedule_sound t u Γ A B : typing Σ Γ t A -> typing Σ Γ u B ->
  forall q, schedule declarations (trans t,trans u) = Some q ->
  rewrites Γ A t q.1 × rewrites Γ B u q.2.
Proof.
  intros left right q computed.
  exact (steps_sound _ _ (schedule_steps _ _ _ computed) t u Γ A B eq_refl left right).
Qed.
End PrefixSoundness.
