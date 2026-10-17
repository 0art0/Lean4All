(* Distributed under the terms of the MIT license. *)
(** Reduction simulation for the direct Template checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound
  PCUICNormalInjectivity.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionEnvironment TemplateConversionCorrectness TemplateSyntaxEquality.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_flat_application (t : Ast.term) : Prop :=
  match t with
  | Ast.tApp h args => Ast.isApp h = false /\ args <> []
  | _ => True
  end.

Lemma template_flat_mkApps f args :
  template_flat_application f -> template_flat_application (Ast.mkApps f args).
Proof.
  intros flat. destruct args as [|a args]; [exact flat|].
  destruct f; cbn [Ast.mkApps template_flat_application Ast.isApp];
    try (split; [reflexivity|discriminate]).
  destruct flat as [head prefix]. split; [exact head|].
  intros empty. apply app_eq_nil in empty as [_ empty]. discriminate.
Qed.

Lemma template_flat_trans t : template_flat_application (trans t).
Proof.
  induction t using term_forall_list_ind; cbn [trans]; try exact I;
    try (apply template_flat_mkApps; exact I).
  - apply template_flat_mkApps. exact IHt3.
  - destruct p as [tag value]. destruct value; exact I.
Qed.

Lemma template_surface_append f a :
  template_flat_application f -> Ast.isLambda f = false ->
  template_surface_step (Ast.mkApps f [a]) =
    option_map (fun f' => Ast.mkApps f' [a]) (template_surface_step f).
Proof.
  intros flat not_lambda. destruct f; try reflexivity; try discriminate not_lambda.
  destruct flat as [flat nonempty]. destruct args as [|b args]; [contradiction|].
  change (template_surface_step (Ast.tApp f ((b :: args) ++ [a])) =
    option_map (fun f' => Ast.mkApps f' [a]) (template_surface_step (Ast.tApp f (b :: args)))).
  destruct f; try reflexivity; try discriminate flat.
  all: cbn [template_surface_step option_map app];
    f_equal; symmetry; apply AstUtils.mkApps_app.
Qed.

Fixpoint template_source_surface_step (t : term) : option term :=
  match t with
  | tLetIn _ _ b _ body _ => Some (subst0 [b] body)
  | tApp na sa sb A B f a =>
    match f with
    | tLambda _ _ _ _ _ body => Some (subst0 [a] body)
    | _ => option_map (fun f' => tApp na sa sb A B f' a) (template_source_surface_step f)
    end
  | _ => None
  end.

Lemma template_source_surface_step_app na sa sb A B f a : isLambda f = false ->
  template_source_surface_step (tApp na sa sb A B f a) =
    option_map (fun f' => tApp na sa sb A B f' a) (template_source_surface_step f).
Proof. destruct f; try reflexivity. discriminate. Qed.

Lemma template_trans_isLambda t : Ast.isLambda (trans t) = isLambda t.
Proof.
  destruct t; try reflexivity.
  - cbn [trans Ast.mkApps]. destruct (trans t3); reflexivity.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - match goal with primitive : P.prim_val |- _ =>
      destruct primitive as [tag value]; destruct value; reflexivity end.
Qed.

Lemma template_surface_step_trans t :
  template_surface_step (trans t) = option_map trans (template_source_surface_step t).
Proof.
  induction t using term_forall_list_ind; try reflexivity.
  - cbn [trans template_surface_step template_source_surface_step option_map]. now rw trans_subst.
  - destruct (isLambda t3) eqn:head.
    + destruct t3; try discriminate head.
      cbn [trans template_surface_step template_source_surface_step Ast.mkApps option_map]. now rw trans_subst.
    + change (template_surface_step (Ast.mkApps (trans t3) [trans t4]) =
        option_map trans (template_source_surface_step (tApp n sA sB t1 t2 t3 t4))).
      assert (raw_head : Ast.isLambda (trans t3) = false) by now rw template_trans_isLambda.
      rw (template_surface_append _ _ (template_flat_trans t3) raw_head).
      rw IHt3 (template_source_surface_step_app _ _ _ _ _ _ _ head).
      destruct (template_source_surface_step t3); reflexivity.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - match goal with primitive : P.prim_val |- _ =>
      destruct primitive as [tag value]; destruct value; reflexivity end.
Qed.

Section SurfaceSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Theorem template_source_surface_step_sound t :
  forall Γ A (typed : typing Σ Γ t A) u,
  template_source_surface_step t = Some u -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  induction t using term_forall_list_ind; intros Γ T typed u0 computed;
    try (cbn [template_source_surface_step] in computed; discriminate).
  - cbn [template_source_surface_step] in computed. injection computed as <-.
    exact (ComputationalSoundness.let_step_comparison_sound wfΣ typed).
  - destruct (isLambda t3) eqn:head.
    + destruct t3; try discriminate head.
      cbn [template_source_surface_step] in computed. injection computed as <-.
      exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hInj typed).
    + rw (template_source_surface_step_app _ _ _ _ _ _ _ head) in computed.
      destruct (template_source_surface_step t3) as [f'|] eqn:stepped; [|discriminate].
      injection computed as <-.
      apply (ComputationalSoundness.app_head_comparison_sound wfΣ typed).
      exact (IHt3 Γ _ (annotated_app_head typed) f' eq_refl).
Qed.

(** Every successful raw surface step from an erased typed term has a
    source witness, including contractions inside flattened applications. *)
Theorem template_surface_step_sound {Γ t A raw}
  (typed : typing Σ Γ t A) (computed : template_surface_step (trans t) = Some raw) :
  {u : term & (trans u = raw) * cumulSpec0 typing Σ Γ Conv t u A}.
Proof.
  rw template_surface_step_trans in computed.
  destruct (template_source_surface_step t) as [u|] eqn:stepped; [|discriminate].
  cbn in computed. injection computed as <-. exists u. split; [reflexivity|].
  exact (template_source_surface_step_sound t Γ A typed u stepped).
Qed.
End SurfaceSoundness.

(** Finite surface traces contain computation equations only. *)
Inductive template_surface_steps : Ast.term -> Ast.term -> Type :=
| template_surface_refl t : template_surface_steps t t
| template_surface_cons t u v :
    template_surface_step t = Some u -> template_surface_steps u v ->
    template_surface_steps t v.

Section SurfaceTraces.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Theorem template_surface_steps_sound raw result (steps : template_surface_steps raw result) :
  forall Γ t A (typed : typing Σ Γ t A), trans t = raw ->
  {u : term & (trans u = result) * cumulSpec0 typing Σ Γ Conv t u A}.
Proof.
  induction steps as [raw|raw middle result step steps ih]; intros Γ t A typed erased.
  - exists t. split; [exact erased|now apply cumul_Refl].
  - rw -erased in step.
    destruct (template_surface_step_sound wfΣ hInj typed step) as [middle_source [at_middle first]].
    destruct (ih Γ middle_source A (cumul_typing wfΣ _ Conv _ _ _ first).2 at_middle)
      as [last [at_last rest]].
    exists last. split; [exact at_last|]. eapply cumul_Trans.
    + exact (typing_closed_context (wfΣ := wfΣ) typed).
    + exact first.
    + exact rest.
Qed.
End SurfaceTraces.

Lemma template_syntax_equal_step_left fuel t t' u :
  template_surface_step t = Some t' ->
  TemplateSyntacticComparison.template_syntax_equal fuel t' u = true ->
  TemplateSyntacticComparison.template_syntax_equal (S fuel) t u = true.
Proof.
  intros stepped agrees.
  cbn [TemplateSyntacticComparison.template_syntax_equal].
  destruct (eqb_template_term t u); [reflexivity|]. now rw stepped.
Qed.

Lemma template_surface_steps_accepted raw result (steps : template_surface_steps raw result) :
  {bound : nat & forall fuel, bound <= fuel ->
    TemplateSyntacticComparison.template_syntax_equal fuel raw result = true}.
Proof.
  induction steps as [raw|raw middle result step steps [bound ih]].
  - exists 0. intros fuel enough. apply template_syntax_equal_refl.
  - exists (S bound). intros [|fuel] enough; [lia|].
    eapply template_syntax_equal_step_left; [exact step|]. apply ih. lia.
Qed.

Lemma template_syntax_equal_step_right fuel t u u' :
  template_surface_step t = None -> template_surface_step u = Some u' ->
  TemplateSyntacticComparison.template_syntax_equal fuel t u' = true ->
  TemplateSyntacticComparison.template_syntax_equal (S fuel) t u = true.
Proof.
  intros stopped stepped agrees.
  cbn [TemplateSyntacticComparison.template_syntax_equal].
  destruct (eqb_template_term t u); [reflexivity|]. now rw stopped stepped.
Qed.

Lemma template_surface_steps_accepted_right raw result
  (steps : template_surface_steps raw result) (stopped : template_surface_step result = None) :
  {bound : nat & forall fuel, bound <= fuel ->
    TemplateSyntacticComparison.template_syntax_equal fuel result raw = true}.
Proof.
  induction steps as [raw|raw middle result step steps ih].
  - exists 0. intros fuel enough. apply template_syntax_equal_refl.
  - destruct (ih stopped) as [bound complete].
    exists (S bound). intros [|fuel] enough; [lia|].
    eapply template_syntax_equal_step_right; [exact stopped|exact step|]. apply complete; lia.
Qed.

(** Left-prioritized reduction needs a common endpoint with no further
    surface step. No symmetry or monotonicity of the evaluator is assumed. *)
Theorem template_surface_join_accepted raw other result
  (left : template_surface_steps raw result) (right : template_surface_steps other result)
  (stopped : template_surface_step result = None) :
  {bound : nat & forall fuel, bound <= fuel ->
    TemplateSyntacticComparison.template_syntax_equal fuel raw other = true}.
Proof.
  induction left as [raw|raw middle result step steps ih].
  - exact (template_surface_steps_accepted_right _ _ right stopped).
  - destruct (ih right stopped) as [bound complete].
    exists (S bound). intros [|fuel] enough; [lia|].
    eapply template_syntax_equal_step_left; [exact step|]. apply complete; lia.
Qed.
