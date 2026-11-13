(* Distributed under the terms of the MIT license. *)
(** One-head unfolding preserves typed conversion, regardless of the hints. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICNormalCertificate
  PCUICNormalInjectivity PCUICDeepNormal PCUICComputationalNormalCertification PCUICChainCollapse PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalValueInjectivity.
From MetaRocq.SafeChecker Require TemplateConversionSimulations.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionDeltaHeights.
From MetaRocq.SafeChecker Require TemplateConversionSimulations.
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
  - (* An arity lift erases as a sort lift does; the source witness retains it. *)
    destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eT & inside & _).
    destruct (IHt2 _ _ inside _ executed) as [next [erased [checked converted]]].
    pose proof (ComputationalSoundness.upA_step_comparison_sound wfΣ typed
      (fun U hU => conversion_retype wfΣ converted hU)) as whole.
    match type of typed with typing _ _ (tUpA ?T ?l _) _ => exists (tUpA T l next) end.
    split; [exact erased|].
    split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole].
Qed.
End Soundness.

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
  (* The head is read below its lifts, as the translation erases them: a
     lambda below an arity lift contracts, the lift moving to the reduct by
     [conv_upA_beta] ([source_beta_sound]). *)
  intro typed.
  pose proof (TemplateConversionSimulations.TemplateConversionReduction.source_beta_core f a) as core.
  pose proof (TemplateConversionSimulations.TemplateConversionReduction.template_trans_isLambda f) as shape.
  pose proof (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core_trans f)
    as erased.
  revert core shape erased.
  destruct (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core f);
    intros core shape erased;
    try solve [exists (tApp na sa sb D B f a); split;
      [change (Ast.mkApps (trans f) [trans a] = beta_apply (trans f) [trans a]);
       symmetry; exact (beta_apply_nonlambda _ _ shape)
      |split; [exact typed|now apply conv_Refl]]].
  destruct core as [u [computed eu]].
  pose proof (TemplateConversionSimulations.TemplateConversionReduction.source_beta_sound
    wfΣ hInj hNorm f _ _ _ _ _ _ _ _ _ typed computed) as converted.
  exists u. split.
  - rewrite eu, <- erased. rewrite trans_subst. reflexivity.
  - split; [exact (snd (conv_typing wfΣ _ _ _ _ converted))|exact converted].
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
  - (* The redex is exposed below an arity lift, which the witness retains. *)
    destruct (ComputationalSoundness.inversion_tUpA_parts typed)
      as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eT & inside & _).
    destruct (IHt2 _ _ inside) as [next [erased [checked converted]]].
    pose proof (ComputationalSoundness.upA_step_comparison_sound wfΣ typed
      (fun U hU => conversion_retype wfΣ converted hU)) as whole.
    match type of typed with typing _ _ (tUpA ?T ?l _) _ => exists (tUpA T l next) end.
    split; [exact erased|].
    split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole].
Qed.
Lemma projection_source_sound {Γ p u pars s c A v rawargs raw}
 (typed : typing Σ Γ (tProj p u pars s c) A)
 (head : AstUtils.decompose_app (trans c) = (Ast.tConstruct p.(proj_ind) 0 v,rawargs))
 (field : nth_error rawargs (p.(proj_npars) + p.(proj_arg)) = Some raw) :
 ∑ target, trans target = raw × typing Σ Γ target A ×
   convSpec0 typing Σ Γ (tProj p u pars s c) target A.
Proof.
 destruct (annotated_projection_inversion typed) as [md [id [cd [pd [decl [valid [scrutinee rest]]]]]]].
 destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_constructor_inv
   wfΣ hInj hNorm scrutinee head) as [args [source translated]].
 subst c. rewrite <- translated, nth_error_map in field.
 destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|] eqn:selected;
   cbn in field; [|discriminate]. injection field as <-.
 assert (instances : normal_form_eqb Σ (normal_instance u) (normal_instance v) = true).
 { apply normal_instance_eqb_spec.
   destruct (constructor_principal_type scrutinee)
     as [md0 [id0 [cd0 [constructor [principal path]]]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) principal) as [s0 sortedPrincipal].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) scrutinee) as [s1 sortedScrutinee].
   destruct (chain_ind_collapse wfΣ hNorm hInj sortedScrutinee (PCUICConversionChain.chain_sym path))
     as [converted|movable].
   2:{ exfalso. exact (var_nodes_projection_absurd wfΣ decl movable). }
   destruct (type_ctor_inj_ind_injective hInj _ _ _ _ _ _ _ _ _
     sortedScrutinee sortedPrincipal converted)
     as [[md1 [id1 [declared1 [_ [_ [compared arguments]]]]]]
        |[md1 [id1 [variance [declared1 [movable [_ [_ [compared arguments]]]]]]]]].
   - exact compared.
   - exfalso. eapply (var_nodes_projection_absurd wfΣ decl).
     exists p.(proj_ind), u, v, pars,
       (constructor_result_arguments p.(proj_ind) md0 cd0 v args), md1, id1, variance.
     exact (eq_refl, (eq_refl, (declared1, (movable, (compared, arguments))))). }
 assert (step : PCUICDeepNormal.whred1 Σ Γ
   (tProj p u pars s (tConstruct p.(proj_ind) 0 v args)) arg).
 { apply PCUICDeepNormal.dn_proj; assumption. }
 destruct (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads step typed)
   as [checked converted]. exists arg. repeat split; assumption || reflexivity.
Qed.
Lemma prepare_zeta_sound t Γ A : typing Σ Γ t A ->
  ∑ u, trans u = prepare_zeta (trans t) × typing Σ Γ u A × convSpec0 typing Σ Γ t u A.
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
 - match type of typed with
   | typing _ _ (PCUICAst.tLetIn ?na ?s ?v ?D ?body ?T) _ =>
     assert (step : PCUICDeepNormal.whred1 Σ Γ
       (PCUICAst.tLetIn na s v D body T) (body{0:=v})) by apply PCUICDeepNormal.dn_zeta;
     destruct (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads step typed)
       as [checked converted];
     exists (body{0:=v})
   end.
   split; [cbn [trans prepare_zeta]; unfold PCUICAst.subst1; now rewrite trans_subst|].
   split; assumption.
 - match type of typed with typing _ _ ?source _ => exists source end.
   split; [cbn [trans]; now rewrite prepare_zeta_mkApps|split; [exact typed|now apply conv_Refl]].
 - exists (tInd ind ui args). split; [destruct args; reflexivity|split; [exact typed|now apply conv_Refl]].
 - exists (tConstruct ind n ui args). split; [destruct args; reflexivity|split; [exact typed|now apply conv_Refl]].
 - match type of typed with
   | typing _ _ (PCUICAst.tProj ?proj ?inst ?params ?sort ?scrutinee) _ =>
     destruct (projection_field proj (trans scrutinee)) as [field|] eqn:found;
     [|exists (PCUICAst.tProj proj inst params sort scrutinee);
       split; [cbn [trans prepare_zeta]; now rewrite found|split; [exact typed|now apply conv_Refl]]]
   end.
   cbn [trans prepare_zeta]. rewrite found.
   unfold projection_field in found.
   destruct (AstUtils.decompose_app (trans t)) as [head args] eqn:decomposed.
   destruct head; cbn beta iota zeta in found; try discriminate.
   match type of decomposed with
   | _ = (Ast.tConstruct _ ?index _,_) => destruct index
   end; cbn beta iota zeta in found; [|discriminate].
   match type of found with
   | context [eqb ?owner ?expected] => destruct (eqb owner expected) eqn:matches
   end; [|discriminate].
   apply eqb_eq in matches. rewrite matches in decomposed.
   exact (projection_source_sound typed decomposed found).
 - exists (tPrim prim). split; [|split; [exact typed|now apply conv_Refl]].
   destruct prim as [tag payload]; destruct tag; destruct payload; reflexivity.
 - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eT & inside & _).
   destruct (IHt2 _ _ inside) as [next [erased [checked converted]]].
   pose proof (ComputationalSoundness.upA_step_comparison_sound wfΣ typed
     (fun U hU => conversion_retype wfΣ converted hU)) as whole.
   match type of typed with typing _ _ (tUpA ?T ?l _) _ => exists (tUpA T l next) end.
   split; [exact erased|].
   split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole].
Qed.
Lemma prepare_head_sound t Γ A : typing Σ Γ t A ->
 ∑ u, trans u = prepare_head (trans t) × typing Σ Γ u A × convSpec0 typing Σ Γ t u A.
Proof.
 intro typed. unfold prepare_head. destruct (head_needs_preparation (trans t));
 [|exists t; split; [reflexivity|split; [exact typed|now apply conv_Refl]]].
 destruct (prepare_zeta_sound t Γ A typed) as [middle [erased [checked first]]].
 destruct (expose_beta_sound middle Γ A checked) as [last [erasedLast [checkedLast final]]].
 exists last. split; [now rewrite <- erased|]. split; [exact checkedLast|].
 eapply conv_Trans; [exact (typing_closed_context typed)|exact first|exact final].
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
Lemma unfold_prepared_sound t Γ A : typing Σ Γ t A -> forall raw,
  unfold_head declarations (trans t) = Some raw -> rewrites Γ A t (prepare_head raw).
Proof.
  intros typed raw computed.
  destruct (unfold_head_sound wfΣ constants _ _ _ typed _ computed)
    as [middle [erased [checked first]]].
  destruct (prepare_head_sound wfΣ hNorm hInj hHeads _ _ _ checked)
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
  - now apply unfold_prepared_sound.
  - now apply unfold_prepared_sound.
Qed.
Lemma steps_sound p q (path : steps declarations p q) :
  forall t u Γ A B, p = (trans t,trans u) -> typing Σ Γ t A -> typing Σ Γ u B ->
  rewrites Γ A t q.1 × rewrites Γ B u q.2.
Proof.
  induction path as [p|p q step|p r q step rest IH]; intros t u Γ A B erased left right; subst p.
  - split; now apply rewrites_refl.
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
  assert (ready : forall source T, typing Σ Γ source T ->
    rewrites Γ T source (prepare_head (trans source))).
  { intros source T typed. now apply prepare_head_sound. }
  destruct (ready t A left) as [t' [erasedL [typedL prefixL]]].
  destruct (ready u B right) as [u' [erasedR [typedR prefixR]]].
  pose proof (path := schedule_steps _ _ _ computed).
  assert (erased : (prepare_head (trans t),prepare_head (trans u)) = (trans t',trans u'))
    by now rewrite erasedL, erasedR.
  destruct (steps_sound _ _ path t' u' Γ A B erased typedL typedR) as [endL endR].
  split; eapply rewrites_trans; eassumption.
Qed.
End PrefixSoundness.
