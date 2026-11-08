(* Distributed under the terms of the MIT license. *)
(** Typed source accessibility supplies normal forms for selected head reduction
    and recursive product/lambda traversal. In Prop mode the existing kernel
    normalization and comparison hypotheses supply that accessibility.
    Original abstractions have positive instantiated residuals at these normal
    forms. Inductive arguments are not traversed by this normalization relation;
    this is therefore weaker than full abstraction-source normality. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction
 PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
 PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICPositivityTypedReduction TemplateDirectPositivity
 TemplateDirectPositivityReflection TemplateDirectPositivityReduction
 TemplateNestedPositivityNormalization PCUICNestedPositivitySourceNormalization
 PCUICNestedPositivityBinderNormalization PCUICNestedPositivityBinderTyping PCUICNestedPositivityBinderResidual PCUICPositivityReduce.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require PCUICAstUtils.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Inductive nested_binder_normal {cf:checker_flags}(Σ:global_env_ext) : term -> Prop :=
| nbn_product na sa sb A B : nested_binder_normal Σ A -> nested_binder_normal Σ B ->
 nested_binder_normal Σ(tProd na sa sb A B)
| nbn_lambda na sa sb A B b : nested_binder_normal Σ A -> nested_binder_normal Σ b ->
 nested_binder_normal Σ(tLambda na sa sb A B b)
| nbn_atomic t : (match t with tProd _ _ _ _ _ | tLambda _ _ _ _ _ _ => False | _ => True end) ->
 (forall Γ next, positivity_step Σ Γ t next -> False) -> nested_binder_normal Σ t.
Lemma nested_mkApps_fix_not_up m i l s s' A : mkApps (tFix m i) l <> tUp s s' A.
Proof. induction l as [|x l _] using rev_ind; [discriminate|rewrite MetaRocq.PCUIC.utils.PCUICAstUtils.mkApps_app; discriminate]. Qed.
Lemma nested_up_no_step {cf:checker_flags}(Σ:global_env_ext) Γ s s' A next :
 positivity_step Σ Γ (tUp s s' A) next -> False.
Proof.
 intro step. remember (tUp s s' A) as lifted eqn:e. destruct step; try discriminate.
 all: match goal with e: _ |- _ => solve[eapply nested_mkApps_fix_not_up; first[exact e|exact (eq_sym e)]] end.
Qed.
Section Existence.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations).
Theorem nested_accessible_binder_normal_form Γ t
 (accessible:Acc(nested_source_descent Σ)(Γ,t)) :
 forall T, typing Σ Γ t T ->
 ∥ ∑ target, nested_binder_reduction Σ Γ t target * nested_binder_normal Σ target ∥.
Proof.
 remember(Γ,t) as state eqn:state_eq in accessible. revert Γ t state_eq.
 induction accessible as [state children ih]. intros Γ t state_eq T typed. subst state.
 assert(root:(match t with tUp _ _ _ => False | _ => True end) + {s & {s' & {A & t = tUp s s' A}}})
   by (destruct t; first [right; do 3 eexists; reflexivity|left; exact I]).
 destruct root as [root|[s[s'[A ->]]]]; cycle 1.
 { apply sq. eexists; split; [apply nbr_head,pos_red_refl|apply nbn_atomic; [exact I|]].
   intros Δ next step. exact(nested_up_no_step _ _ _ _ _ _ step). }
 destruct(direct_positivity_reduct declarations(trans t)) as [raw|] eqn:reduct.
 - destruct(direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ typed (typed_root_unlifted wfΣ hInj hNorm typed ltac:(clear -root; destruct t; try exact I; destruct root)) reduct)
     as [[next [step erased]]].
   pose proof(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1 as typed_next.
   destruct(ih (Γ,next) (nsd_reduction _ _ _ _ step) Γ next eq_refl _ typed_next)
     as [[target [reduced normal]]].
   apply sq. exists target. split; [|exact normal].
   eapply nbr_trans; [apply nbr_head; eapply pos_red_step; [exact step|apply pos_red_refl]|exact reduced].
 - assert(stopped:forall Δ next, positivity_step Σ Δ t next -> False).
   { intros Δ next step.
     pose proof(positivity_step_context Σ Δ Γ _ _ step) as in_context.
     pose proof(direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ in_context _ typed) as simulated.
     rw reduct in simulated. discriminate. }
   destruct t; try solve [apply sq; eexists; split; [apply nbr_head,pos_red_refl|apply nbn_atomic; [exact I|exact stopped]]].
   + match type of typed with
     | typing _ _ (tProd ?na ?sa ?sb _ _) _ =>
       pose(binder:=na); pose(domain_sort:=sa); pose(codomain_sort:=sb)
     end.
     destruct(ih (Γ,t1) (ltac:(constructor)) Γ t1 eq_refl _ (unlift_TypUniv(annotated_prod_decl typed)))
       as [[domain [domain_steps domain_normal]]].
     destruct(ih (vass binder domain_sort t1::Γ,t2) (ltac:(constructor)) _ t2 eq_refl _ (inversion_Prod_codom typed))
       as [[body [body_steps body_normal]]].
     apply sq. exists(tProd binder domain_sort codomain_sort domain body). split; [now apply nbr_product|now apply nbn_product].
   + match type of typed with
     | typing _ _ (tLambda ?na ?sa ?sb _ _ _) _ =>
       pose(binder:=na); pose(domain_sort:=sa); pose(codomain_sort:=sb)
     end.
     destruct(ComputationalSoundness.annotated_lambda_parts typed) as [domain_typed [codomain_typed body_typed]].
     destruct(ih (Γ,t1) (ltac:(constructor)) Γ t1 eq_refl _ (unlift_TypUniv domain_typed))
       as [[domain [domain_steps domain_normal]]].
     destruct(ih (vass binder domain_sort t1::Γ,t3) (ltac:(constructor)) _ t3 eq_refl _ body_typed)
       as [[body [body_steps body_normal]]].
     apply sq. exists(tLambda binder domain_sort codomain_sort domain t2 body). split; [now apply nbr_lambda|now apply nbn_lambda].
Qed.
Corollary nested_typed_prop_binder_normal_form
 (hCompare:DeclarativeComparisonInjectivity Σ)
 (prop_mode:use_sprop=false) Γ t T (typed:typing Σ Γ t T) :
 ∥ ∑ target, nested_binder_reduction Σ Γ t target * nested_binder_normal Σ target ∥.
Proof.
 eapply nested_accessible_binder_normal_form; [|exact typed].
 exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop_mode _ _ _ typed).
Qed.
End Existence.
Section Abstraction.
Context {cf:checker_flags}(Σ:global_env_ext).
Lemma nested_binder_normal_no_step t (normal:nested_binder_normal Σ t) Γ next :
 positivity_step Σ Γ t next -> False.
Proof. destruct normal as [na sa sb A B left right|na sa sb A B b left right|t shape stopped]; intro step; try exact(@step_shape Σ Γ _ _ step). exact(stopped Γ next step). Qed.
Lemma nested_binder_normal_product_parts na sa sb A B :
 nested_binder_normal Σ(tProd na sa sb A B) -> nested_binder_normal Σ A /\ nested_binder_normal Σ B.
Proof. intro normal. inversion normal; subst; try contradiction. now split. Qed.
Lemma nested_binder_normal_lambda_parts na sa sb A B b :
 nested_binder_normal Σ(tLambda na sa sb A B b) -> nested_binder_normal Σ A /\ nested_binder_normal Σ b.
Proof. intro normal. inversion normal; subst; try contradiction. now split. Qed.
Lemma nested_binder_normal_inductive ind u args : nested_binder_normal Σ(tInd ind u args).
Proof. apply nbn_atomic; [exact I|]. intros Γ next step. exact(@step_shape Σ Γ _ _ step). Qed.
Theorem nested_abstraction_binder_normal (owner marker:inductive)(u:Instance.t)(nrec:nat) :
 forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 nested_binder_normal Σ source -> nested_binder_normal Σ output.
Proof.
 fix preserve 5. intros parameters Γ source output abstraction normal.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sa sb A B Aout Bout domain body
 |parameters Γ na sa sb A B b Aout bout domain body
 |parameters Γ source middle output reduction rest
 |parameters Γ s s' A A' inner].
 - exact normal.
 - apply nested_binder_normal_inductive.
 - apply nested_binder_normal_inductive.
 - destruct(nested_binder_normal_product_parts _ _ _ _ _ normal) as [left right].
   apply nbn_product; [exact(preserve _ _ _ _ domain left)|exact(preserve _ _ _ _ body right)].
 - destruct(nested_binder_normal_lambda_parts _ _ _ _ _ _ normal) as [left right].
   apply nbn_lambda; [exact(preserve _ _ _ _ domain left)|exact(preserve _ _ _ _ body right)].
 - change(positivity_reduction Σ Γ source middle) in reduction.
   destruct reduction as [source|source middle target step steps].
   + exact(preserve _ _ _ _ rest normal).
   + exfalso. exact(nested_binder_normal_no_step _ normal _ _ step).
 - apply nbn_atomic; [exact I|]. intros Δ next step. exact(nested_up_no_step _ _ _ _ _ _ step).
Qed.
End Abstraction.
Section PositiveNormalForms.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(name:kername)(md:mutual_inductive_body)
 (fresh:lookup_env Σ name=None)(staged:wf(arities_env Σ name md))
 (injectivity:Property1(arities_env Σ name md))
 (normalization:TypingCertificates.DeepNormalizationIn(arities_env Σ name md))
 (comparison:DeclarativeComparisonInjectivity(arities_env Σ name md))
 (prop_mode:use_sprop=false)
 {declarations:Ast.Env.global_declarations}
 (view:template_environment_view(arities_env Σ name md)declarations)
 (completed:global_env_ext)(wfCompleted:wf completed)(extension:extends Σ.1 completed.1).
Theorem nested_original_positive_binder_normal_form marker u nrec parameters Γ source output T
 (abstraction:abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ source output)
 (typed:typing(arities_env Σ name md)Γ source T)
 instance actual Δ current block heads head head_instance
 (fresh_current:lookup_env completed current=None)
 (positive:nested_positive_container completed current block heads Δ head head_instance
   (nested_constructor_instance instance actual output)) :
 ∥ ∑ source_normal output_normal,
 nested_binder_reduction(arities_env Σ name md)Γ source source_normal *
 (nested_binder_normal(arities_env Σ name md)source_normal *
 (nested_binder_normal(arities_env Σ name md)output_normal *
 (abstract_nested_constructor(arities_env Σ name md)(mkInd name 0)marker u nrec parameters Γ source_normal output_normal *
 nested_positive_container completed current block heads Δ head head_instance
   (nested_constructor_instance instance actual output_normal)))) ∥.
Proof.
 destruct(nested_typed_prop_binder_normal_form staged injectivity (comparison_neutral_injectivity comparison) normalization view comparison prop_mode _ _ _ typed)
   as [[source_normal [reduced normal]]].
 destruct(nested_original_instantiated_positive_binder_residual valid name md fresh staged injectivity (comparison_neutral_injectivity comparison) normalization
   completed wfCompleted extension marker u nrec parameters Γ source output T source_normal
   abstraction typed reduced instance actual Δ current block heads head head_instance fresh_current positive)
   as [output_normal [residual output_positive]].
 apply sq. exists source_normal,output_normal. split; [exact reduced|].
 split; [exact normal|]. split.
 - exact(nested_abstraction_binder_normal _ _ _ _ _ _ _ _ _ residual normal).
 - split; assumption.
Qed.
End PositiveNormalForms.
