(* Distributed under the terms of the MIT license. *)
(** Typed lifting of a focused unfolding through elimination contexts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses
  PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICComputationalNormalSound PCUICNormalInjectivity PCUICDeepNormal
 PCUICNormalCertificate.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFocus TemplateConversionDeltaHeights
  TemplateConversionDeltaHeightSoundness.
Import ListNotations TemplateDeltaHeights TemplateConversionFoundations.TemplateConversionTranslation
 TemplateConversionFoundations.TemplateConversionEnvironment.
Local Open Scope type_scope.
Module TemplateDeltaFocusSource.

Inductive context :=
| hole
| function_context (na : aname) (sa sb : sort) (A B : term)
    (inside : context) (argument : term)
| argument_context (na : aname) (sa sb : sort) (A B function : term)
    (inside : context)
| projection_context (p : projection) (u : Instance.t) (pars : list term)
    (s : sort) (inside : context)
| case_context (ci : case_info) (p : predicate term) (inside : context)
    (branches : list (branch term))
| lift_context (s s' : sort) (inside : context)
| arity_lift_context (stored_type : term) (s : sort) (inside : context).

Fixpoint fill (inside : context) (subject : term) : term :=
 match inside with
 | hole => subject
 | function_context na sa sb A B inside a => tApp na sa sb A B (fill inside subject) a
 | argument_context na sa sb A B f inside => tApp na sa sb A B f (fill inside subject)
 | projection_context p u pars s inside => tProj p u pars s (fill inside subject)
 | case_context ci p inside brs => tCase ci p (fill inside subject) brs
 | lift_context s s' inside => tUp s s' (fill inside subject)
 | arity_lift_context T s inside => tUpA T s (fill inside subject)
 end.

Fixpoint erase (inside : context) : TemplateDeltaFocus.delta_context :=
 match inside with
 | hole => TemplateDeltaFocus.dc_hole
 | function_context _ _ _ _ _ inside a =>
   TemplateDeltaFocus.dc_application (erase inside) [trans a]
 | argument_context _ _ _ _ _ f inside =>
   TemplateDeltaFocus.dc_argument (trans f) [] (erase inside) []
 | projection_context p _ _ _ inside => TemplateDeltaFocus.dc_projection p (erase inside)
 | case_context ci p inside brs =>
   TemplateDeltaFocus.dc_case ci
    {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
       Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn);
       Ast.pinvert := Some (map trans p.(pindices)) |} (erase inside)
    (map (fun b => {| Ast.bcontext := map decl_name b.(bcontext);
                     Ast.bbody := trans b.(bbody) |}) brs)
 | lift_context _ _ inside => erase inside
 | arity_lift_context _ _ inside => erase inside
 end.

Lemma erase_fill inside subject :
 trans (fill inside subject) = TemplateDeltaFocus.plug (erase inside) (trans subject).
Proof. induction inside; cbn [fill erase trans TemplateDeltaFocus.plug]; now rewrite ?IHinside. Qed.

Section Soundness.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma hole_typed inside Γ subject A : typing Σ Γ (fill inside subject) A ->
 {B : term & typing Σ Γ subject B}.
Proof.
 induction inside in Γ, subject, A |- *; intro typed; cbn [fill] in typed.
 - now exists A.
 - eapply IHinside. exact (annotated_app_head typed).
 - eapply IHinside. exact (annotated_app_argument typed).
 - destruct (annotated_projection_inversion typed)
    as [md [id [cd [pd [hd [cu [checked rest]]]]]]].
   exact (IHinside _ _ _ checked).
 - destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [id [hd [hp [checked rest]]]]]].
   exact (IHinside _ _ _ checked).
 - destruct (PCUICConversionBoundary.inversion_tUp typed) as [checked rest].
   exact (IHinside _ _ _ checked).
 - destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na & sa & sb & D & C & k & sT & sU & shape & checked & rest).
   exact (IHinside _ _ _ checked).
Qed.

Lemma fill_conversion inside Γ subject replacement :
 (forall B, typing Σ Γ subject B -> convSpec0 typing Σ Γ subject replacement B) ->
 forall A, typing Σ Γ (fill inside subject) A ->
 convSpec0 typing Σ Γ (fill inside subject) (fill inside replacement) A.
Proof.
 intro converted. induction inside; intros T typed; cbn [fill] in typed |- *.
 - exact (converted T typed).
 - apply (ComputationalSoundness.app_head_comparison_sound wfΣ typed).
   exact (IHinside _ (annotated_app_head typed)).
 - apply (ComputationalSoundness.app_argument_comparison_sound wfΣ typed).
   exact (IHinside _ (annotated_app_argument typed)).
 - apply (ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ typed).
   exact IHinside.
 - apply (ComputationalSoundness.case_scrutinee_comparison_sound wfΣ typed).
   exact IHinside.
 - destruct (PCUICConversionBoundary.inversion_tUp typed) as [checked [ws' leq]].
   pose proof (ws := PCUICWfUniverses.typing_wf_sort wfΣ checked).
   eapply (PCUICNormalSound.conversion_retype wfΣ); [|exact typed].
   exact (conv_Up typing Σ Γ _ _ s s' s s' ws ws' ws ws'
     (Universes.eq_sort_refl _) (Universes.eq_sort_refl _) leq leq
     (IHinside _ checked)).
 - apply (ComputationalSoundness.upA_step_comparison_sound wfΣ typed).
   exact IHinside.
Qed.

(** The raw focus and the annotated context agree after spine flattening.
    Keeping this relation explicit permits erased universe lifts and caches. *)
Definition origin (source : term) (constant : Ast.term)
 (inside : TemplateDeltaFocus.delta_context) :=
 {annotated : context & {subject : term &
   (fill annotated subject = source) * (trans subject = constant) *
   (forall raw, TemplateDeltaFocus.plug (erase annotated) raw =
                TemplateDeltaFocus.plug inside raw)}}.

Lemma focus_origin {declarations} source : forall constant inside,
 TemplateDeltaFocus.focus declarations (trans source) = Some (constant,inside) ->
 origin source constant inside.
Proof.
 induction source; intros constant inside computed;
   try solve [cbn [trans TemplateDeltaFocus.focus] in computed; discriminate].
 - (* Erased lifts remain present in the annotated reconstruction. *)
   destruct (IHsource _ _ computed) as [annotated [subject [[rebuild erased] compatible]]].
   exists (lift_context s s' annotated), subject.
   split; [split; [cbn [fill]; now rewrite rebuild|exact erased]|exact compatible].
 - (* The final source argument may lie in a flattened raw spine. *)
   cbn [trans] in computed.
   destruct (TemplateDeltaFocus.focus_application_inv _ _ _ _ _ computed)
     as [[original [found plugged]]|[argument [found plugged]]].
   + destruct (IHsource3 _ _ found) as [annotated [subject [[rebuild erased] compatible]]].
     exists (function_context na sA sB source1 source2 annotated source4), subject.
     split; [split; [cbn [fill]; now rewrite rebuild|exact erased]|].
     intro raw. cbn [erase TemplateDeltaFocus.plug]. rewrite compatible. symmetry. apply plugged.
   + destruct (IHsource4 _ _ found) as [annotated [subject [[rebuild erased] compatible]]].
     exists (argument_context na sA sB source1 source2 source3 annotated), subject.
     split; [split; [cbn [fill]; now rewrite rebuild|exact erased]|].
     intro raw. cbn [erase TemplateDeltaFocus.plug]. rewrite compatible. symmetry. apply plugged.
 - cbn [trans TemplateDeltaFocus.focus] in computed. injection computed as <- <-.
   exists hole, (tConst k ui). repeat split; reflexivity.
 - destruct args; cbn [trans Ast.mkApps TemplateDeltaFocus.focus TemplateDeltaFocus.selected_index] in computed; discriminate.
 - destruct args; cbn [trans Ast.mkApps TemplateDeltaFocus.focus TemplateDeltaFocus.selected_index] in computed; discriminate.
 - cbn [trans TemplateDeltaFocus.focus] in computed.
   destruct (TemplateDeltaFocus.focus declarations (trans source)) as [[head path]|] eqn:found; [|discriminate].
   injection computed as <- <-.
   destruct (IHsource _ _ eq_refl) as [annotated [subject [[rebuild erased] compatible]]].
   exists (case_context indn p annotated brs), subject.
   split; [split; [cbn [fill]; now rewrite rebuild|exact erased]|].
   intro raw. cbn [erase TemplateDeltaFocus.plug]. now rewrite compatible.
 - cbn [trans TemplateDeltaFocus.focus] in computed.
   destruct (TemplateDeltaFocus.focus declarations (trans source)) as [[head path]|] eqn:found; [|discriminate].
   injection computed as <- <-.
   destruct (IHsource _ _ eq_refl) as [annotated [subject [[rebuild erased] compatible]]].
   exists (projection_context p ui params s annotated), subject.
   split; [split; [cbn [fill]; now rewrite rebuild|exact erased]|].
   intro raw. cbn [erase TemplateDeltaFocus.plug]. now rewrite compatible.
 - destruct prim as [tag payload]. destruct tag; destruct payload;
     cbn [trans trans_prim TemplateDeltaFocus.focus] in computed; discriminate.
 - destruct (IHsource2 _ _ computed) as [annotated [subject [[rebuild erased] compatible]]].
   match goal with
   | |- origin (tUpA _ ?target _) _ _ =>
       exists (arity_lift_context source1 target annotated), subject
   end.
   split; [split; [cbn [fill]; now rewrite rebuild|exact erased]|exact compatible].
Qed.

Lemma unfold_origin_sound {declarations}
 (constants : template_constants_translated Σ declarations)
 source Γ A constant inside raw :
 typing Σ Γ source A -> origin source constant inside ->
 TemplateDeltaHeights.unfold_head declarations constant = Some raw ->
 {target : term &
   (trans target = TemplateDeltaFocus.plug inside raw) ×
   (typing Σ Γ target A) × convSpec0 typing Σ Γ source target A}.
Proof.
 intros typed [annotated [subject [[rebuild erased] compatible]]] unfolded.
 subst source.
 destruct (hole_typed annotated Γ subject A typed) as [B checked].
 rewrite <- erased in unfolded.
 destruct (unfold_head_sound wfΣ constants _ _ _ checked _ unfolded)
    as [replacement [erasedReplacement [checkedReplacement converted]]].
 exists (fill annotated replacement).
 assert (result : convSpec0 typing Σ Γ (fill annotated subject)
    (fill annotated replacement) A).
 { apply fill_conversion; [|exact typed]. intros T typedAtT.
   exact (PCUICNormalSound.conversion_retype wfΣ converted typedAtT). }
 split.
 - rewrite erase_fill, erasedReplacement. apply compatible.
 - split; [exact (snd (conv_typing wfΣ _ _ _ _ result))|exact result].
Qed.
Lemma unfold_focus_sound {declarations}
 (constants : template_constants_translated Σ declarations)
 source Γ A : typing Σ Γ source A -> forall raw,
 TemplateDeltaFocus.unfold_focus declarations (trans source) = Some raw ->
 {target : term &
   (trans target = raw) × (typing Σ Γ target A) ×
   convSpec0 typing Σ Γ source target A}.
Proof.
 intros typed raw computed. unfold TemplateDeltaFocus.unfold_focus in computed.
 destruct (TemplateDeltaFocus.focus declarations (trans source)) as [[constant inside]|] eqn:focused;
   [|discriminate].
 destruct (TemplateDeltaHeights.unfold_head declarations constant) as [body|] eqn:unfolded;
   [|discriminate].
 injection computed as <-.
 exact (unfold_origin_sound constants source Γ A constant inside body typed
   (focus_origin source constant inside focused) unfolded).
Qed.

End Soundness.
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
Lemma unfold_focused_prepared_sound t Γ A : typing Σ Γ t A -> forall raw,
  TemplateDeltaFocus.unfold_focus declarations (trans t) = Some raw -> rewrites Γ A t (prepare_head raw).
Proof.
  intros typed raw computed.
  destruct (unfold_focus_sound wfΣ constants _ _ _ typed _ computed)
    as [middle [erased [checked first]]].
  destruct (prepare_head_sound wfΣ hNorm hInj hHeads _ _ _ checked)
    as [last [elast [tlast final]]].
  eapply rewrites_trans; [exact first|]. exists last. split;
    [now rewrite <- erased|split; assumption].
Qed.
Lemma next_sound t u Γ A B : typing Σ Γ t A -> typing Σ Γ u B ->
  forall q, TemplateDeltaFocus.next declarations (trans t,trans u) = Some q ->
  rewrites Γ A t q.1 × rewrites Γ B u q.2.
Proof.
  intros left right. apply TemplateDeltaFocus.next_preserves.
  - now apply rewrites_refl.
  - now apply rewrites_refl.
  - now apply unfold_focused_prepared_sound.
  - now apply unfold_focused_prepared_sound.
Qed.
Lemma steps_sound p q (path : TemplateDeltaFocus.steps declarations p q) :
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
  forall q, TemplateDeltaFocus.schedule declarations (trans t,trans u) = Some q ->
  rewrites Γ A t q.1 × rewrites Γ B u q.2.
Proof.
  intros left right q computed.
  assert (ready : forall source T, typing Σ Γ source T ->
    rewrites Γ T source (prepare_head (trans source))).
  { intros source T typed. now apply prepare_head_sound. }
  destruct (ready t A left) as [t' [erasedL [typedL prefixL]]].
  destruct (ready u B right) as [u' [erasedR [typedR prefixR]]].
  pose proof (path := TemplateDeltaFocus.schedule_steps _ _ _ computed).
  assert (erased : (prepare_head (trans t),prepare_head (trans u)) = (trans t',trans u'))
    by now rewrite erasedL, erasedR.
  destruct (steps_sound _ _ path t' u' Γ A B erased typedL typedR) as [endL endR].
  split; eapply rewrites_trans; eassumption.
Qed.
End PrefixSoundness.

End TemplateDeltaFocusSource.
