(* Distributed under the terms of the MIT license. *)
(** Reflect successful raw constructor abstraction to PCUIC. Original
    constructor types and parameter arguments must be typed in the source
    environment; the abstracted marker need not be declared there. *)
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity
 PCUICTelescopeWf PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations
 TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateDirectPositivityReflection TemplateDirectPositivityReduction PCUICPositivityTypedReduction
 TemplateNestedPositivityAbstraction TemplateNestedPositivityUniformReflection
 TemplateNestedPositivity TemplateNestedPositivityUniform.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require Export TemplateDirectPositivityReduction.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.

Lemma nested_trans_lambda_inv t na A body :
 match t with tUp _ _ _ => False | _ => True end -> trans t = Ast.tLambda na A body ->
 ∑ sa sb C D b, (t = tLambda na sa sb C D b) * (trans C = A) * (trans b = body).
Proof.
 intros root. destruct t; cbn [trans]; try discriminate; try contradiction.
 - intros [= names domains bodies]. exists sA, sB, t1, t2, t3.
   repeat split; try assumption. now rewrite names.
 - cbn [Ast.mkApps]. destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma nested_all_uncons {A} {P : A -> Type} {a args} :
 All P (a :: args) -> P a * All P args.
Proof. intro checked. inversion checked; subst; split; assumption. Qed.

Section TypedInputs.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Lemma nested_ctx_inst_terms Γ args Δ : ctx_inst (typing Σ) Γ args Δ ->
 All (fun t => ∑ T, typing Σ Γ t T) args.
Proof.
 intro checked. induction checked.
 - constructor.
 - constructor; [eexists; eassumption|assumption].
 - assumption.
Qed.
End TypedInputs.
Section TypedInputInversions.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Lemma nested_inductive_arguments {Γ ind u args T} : typing Σ Γ (tInd ind u args) T ->
 All (fun t => ∑ T, typing Σ Γ t T) args.
Proof. intro checked. depind checked; eauto using nested_ctx_inst_terms. Qed.
Lemma nested_lambda_inputs {Γ na sa sb A B b T} :
 typing Σ Γ (tLambda na sa sb A B b) T ->
 lift_typing typing Σ Γ (j_vass_s na A sa) * typing Σ (vass na sa A :: Γ) b B.
Proof. intro checked. depind checked; eauto. Qed.
End TypedInputInversions.

Lemma nested_raw_lift_variables variables :
 map (Ast.lift 1 0) (map Ast.tRel variables) = map Ast.tRel (map S variables).
Proof. induction variables; cbn; congruence. Qed.
Lemma nested_lift_variables variables :
 map (lift 1 0) (map tRel variables) = map tRel (map S variables).
Proof. induction variables; cbn; congruence. Qed.

Section TypedAbstraction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations} (view : template_positivity_view Σ declarations)
 (owner marker : inductive) (u : Instance.t) (nrec : nat).

Lemma nested_surface_core_unlifted t :
 match t with tUp _ _ _ => False | _ => True end -> source_surface_core t = t.
Proof. destruct t; cbn; tauto. Qed.

(** Root lifts are erased by [trans]; the abstraction keeps them ([anc_up]). *)
Lemma nested_abstraction_peel parameters Γ source output
 (unlifted : forall t T, typing Σ Γ t T -> trans t = source ->
   match t with tUp _ _ _ => False | _ => True end ->
   ∥ ∑ result, abstract_nested_constructor Σ owner marker u nrec parameters Γ t result *
       (trans result = output) ∥) :
 forall t T, typing Σ Γ t T -> trans t = source ->
 ∥ ∑ result, abstract_nested_constructor Σ owner marker u nrec parameters Γ t result *
       (trans result = output) ∥.
Proof.
 intros t. induction t; intros T typed erased; try exact (unlifted _ _ typed erased I).
 match goal with ih : forall T : term, _ |- _ =>
   destruct (ih _ (PCUICConversionBoundary.inversion_tUp typed).1 erased) as [[result [abstracted same]]] end.
 apply sq. exists (tUp s s' result). split; [now apply anc_up|exact same].
Qed.

Theorem nested_raw_abstraction_reflect : forall parameters source output,
 nested_raw_abstraction declarations owner marker u nrec parameters source output ->
 forall variables, parameters = map Ast.tRel variables ->
 forall Γ t T, typing Σ Γ t T -> trans t = source ->
 ∥ ∑ result, abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ t result *
       (trans result = output) ∥.
Proof.
 fix reflect 4. intros parameters source output abstracted.
 destruct abstracted as
 [parameters raw absent
 |parameters raw args decomposed uniform absent
 |parameters raw ind v args output decomposed different fields
 |parameters na A B A' B' domain body
 |parameters na A B A' B' domain body
 |parameters raw next output step rest];
 intros variables formal Γ; apply nested_abstraction_peel; intros original T typed erased root.
 - apply sq. exists original. split; [apply anc_closed|exact erased].
   rewrite <- no_ind_occ_trans, erased. exact absent.
 - rewrite <- erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm typed decomposed)
     as [inputs [shape arguments]]. rewrite nested_surface_core_unlifted in shape; [exact root|]. subst original args parameters.
   rewrite firstn_map in uniform.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   pose proof (nested_template_uniform_complete declarations owner.(inductive_mind) u []
      _ _ uniform) as execution.
   destruct (nested_uniform_parameters_sound wfΣ hInj hHeads hNorm view owner.(inductive_mind) u []
     Γ (firstn nrec inputs) variables (All_firstn typed_inputs) execution) as [reductions].
   pose proof (All_map_inv _ _ _ (forallb_All_box _ _ absent)) as free.
   apply sq. exists (tInd marker u (skipn nrec inputs)). split.
   + apply anc_recursive; [exact reductions|].
     eapply All_impl; [exact free|]. intros t absent_t.
     rewrite <- no_ind_occ_trans. exact absent_t.
   + cbn [trans]. rewrite skipn_map. reflexivity.
 - rewrite <- erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm typed decomposed)
     as [inputs [shape arguments]]. rewrite nested_surface_core_unlifted in shape; [exact root|]. subst original.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (converted : ∥ ∑ outputs,
       All2 (abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ) inputs outputs *
       (map trans outputs = output) ∥).
   { clear typed erased decomposed.
     revert inputs typed_inputs arguments.
     revert args output fields. fix list_reflect 3.
     intros args output fields. destruct fields as [|a b args output first remaining].
     - intros [|t inputs] checked equal; [|discriminate].
       apply sq. exists []. split; [constructor|reflexivity].
     - intros [|t inputs] checked equal; [discriminate|].
       cbn in equal. injection equal as head tail.
       destruct (nested_all_uncons checked) as [[U typed_t] premises].
       destruct (reflect _ _ _ first variables formal Γ t U typed_t head)
         as [[result [abstracted_result erased_result]]].
       destruct (list_reflect _ _ remaining inputs premises tail)
         as [[results [abstracted_results erased_results]]].
       apply sq. exists (result :: results). split.
       + constructor; assumption.
       + cbn. rewrite erased_result. now rewrite erased_results. }
   destruct converted as [[outputs [abstracted_outputs erased_outputs]]].
   apply sq. exists (tInd ind v outputs). split.
   + eapply anc_inductive; eassumption.
   + cbn [trans]. now rewrite erased_outputs.
 - destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A0 [B0 [[shape left] right]]]]].
   rewrite nested_surface_core_unlifted in shape; [exact root|]. subst original.
   destruct (reflect _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv (annotated_prod_decl typed)) left) as [[A1 [abstractA erasedA]]].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rewrite formal. now rewrite nested_raw_lift_variables. }
   destruct (reflect _ _ _ body (map S variables) lifted _ B0 _
     (inversion_Prod_codom typed) right) as [[B1 [abstractB erasedB]]].
   apply sq. exists (tProd na sa sb A1 B1). split.
   + apply anc_product; [exact abstractA|]. now rewrite nested_lift_variables.
   + cbn [trans]. rewrite erasedA. now rewrite erasedB.
 - destruct (nested_trans_lambda_inv _ _ _ _ root erased)
     as [sa [sb [A0 [B0 [b0 [[shape left] right]]]]]]. subst original.
   destruct (nested_lambda_inputs typed) as [domain_typed body_typed].
   destruct (reflect _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv domain_typed) left) as [[A1 [abstractA erasedA]]].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rewrite formal. now rewrite nested_raw_lift_variables. }
   destruct (reflect _ _ _ body (map S variables) lifted _ b0 _ body_typed right)
     as [[b1 [abstractB erasedB]]].
   apply sq. exists (tLambda na sa sb A1 B0 b1). split.
   + apply anc_lambda; [exact abstractA|]. now rewrite nested_lift_variables.
   + cbn [trans]. rewrite erasedA. now rewrite erasedB.
 - destruct (direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ typed
     (typed_root_unlifted wfΣ hInj hNorm typed root) ltac:(now rewrite erased)) as [[next_term [reduced next_erased]]].
   destruct (reflect _ _ _ rest variables formal Γ next_term T
     (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ reduced _ typed).1 next_erased)
     as [[result [abstract_result result_erased]]].
   apply sq. exists result. split; [|exact result_erased].
   eapply anc_reduction; [eapply pos_red_step; [exact reduced|apply pos_red_refl]|exact abstract_result].
Qed.
(** Successful execution is reflected to the actual declarative PCUIC
    abstraction relation, with the original source annotations retained. *)
Theorem nested_template_abstraction_typed_sound kn instance arities variables Γ t T output :
 typing Σ Γ t T ->
 graph (nested_template_body declarations kn instance arities)
   (nt_abstract owner marker u nrec (map Ast.tRel variables) (trans t)) (Some output) ->
 ∥ ∑ result, abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ t result *
       (trans result = output) ∥.
Proof.
 intros typed execution.
 destruct (nested_template_abstraction_sound declarations kn instance arities
   owner marker u nrec _ _ _ execution) as [abstracted].
 eapply nested_raw_abstraction_reflect;
   [exact abstracted|reflexivity|exact typed|reflexivity].
Qed.
End TypedAbstraction.
