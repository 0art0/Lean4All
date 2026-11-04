From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Typed readers reflect declaration checking into marker-independent
    uniformity certificates, including every mutual member. SProp proofs
    remain opaque. Reader contracts support pending arities as well as
    completed environments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary
 PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts
 TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectKernelCore TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel
 TemplateNestedPositivityTypedUniform TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedCandidates PartialFixpointGraph TemplateNestedPositivityAbstractionReflection
 PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityTypedAbstraction TemplateDirectPositivityReflection TemplateDirectPositivityReduction
 PCUICPositivityTypedReduction.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
From MetaRocq.PCUIC Require Import PCUICUniformParameters.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformity TemplateDeclarationUniformitySpec TemplateNestedPositivityTypedReflection.

Definition declaration_uniform_certificate {cf:checker_flags}{gc:GuardChecker}
 Σ owner u members nrec :=
 declaration_source Σ owner.(inductive_mind) u
   (fun ind => Box (ind.(inductive_mind) = owner.(inductive_mind) /\ ind.(inductive_ind) < members))
   (nested_comparison_nonproof (cumulSpec0 typing) Σ)
   (nested_comparison_proof (cumulSpec0 typing) Σ)
   (fun Γ arg formal => ∑ A, cumulSpec0 typing Σ Γ Conv arg formal A) nrec.

(** Reader contracts cover both completed environments and pending mutual
    arities. They describe successful typed reads without reducing proof bodies. *)
Record declaration_uniform_reader_contract {cf:checker_flags}{gc:GuardChecker}
 (Σ:global_env_ext) (run:forall q,partial(template_split_response q)) : Prop := {
 declaration_source_classification : forall Γ t T, typing Σ Γ t T ->
   ∥∑ A s, typing Σ Γ t A * typing Σ Γ A (tSort s) *
     (nested_source_sort_with run (trans_local Γ) (trans t) ↦ Some s)∥;
 declaration_parameter_comparison : forall Γ args parameters,
   All(fun t=>∑ A,typing Σ Γ t A)args ->
   All(fun t=>∑ A,typing Σ Γ t A)parameters ->
   exists answer,
     nested_typed_uniform_with run (trans_local Γ) (map trans args) (map trans parameters) ↦ Some answer /\
     (answer=true <-> ∥All2(fun arg formal=>∑ A,typing Σ Γ arg A * cumulSpec0 typing Σ Γ Conv arg formal A) args parameters∥)
}.
Arguments declaration_source_classification {_ _ _ _} _ _ _ _ _.
Arguments declaration_parameter_comparison {_ _ _ _} _ _ _ _ _ _.

Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ) (hInj:Property1 Σ)
 (hComparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_positivity_view Σ declarations)
 (run:forall q,partial(template_split_response q))
 (reader:declaration_uniform_reader_contract Σ run).

Lemma declaration_source_nonproof Γ t T s (typed:typing Σ Γ t T)
 (classified:nested_source_sort_with run (trans_local Γ) (trans t) ↦ Some s)
 (nonproof:s<>sSProp) : ∥nested_typed_nonproof Σ Γ t∥.
Proof.
 destruct(declaration_source_classification reader Γ t T typed)as[[A[r[[inferred sorted]computed]]]].
 pose proof(nested_partial_result_unique _ _ _ computed classified)as same.
 injection same as same. subst r. apply sq. exists A,s. split;[split;assumption|exact nonproof].
Qed.

Lemma declaration_parameters_reflect Γ args parameters
 (left:All(fun t=>∑ A,typing Σ Γ t A)args)
 (right:All(fun t=>∑ A,typing Σ Γ t A)parameters)
 (execution:nested_typed_uniform_with run (trans_local Γ) (map trans args) (map trans parameters) ↦ Some true):
 ∥nested_typed_uniform_parameters Σ Γ args parameters∥.
Proof.
 destruct(declaration_parameter_comparison reader Γ args parameters left right)as[answer[computed correct]].
 pose proof(nested_partial_result_unique _ _ _ computed execution)as same.
 injection same as same. subst answer. destruct(proj1 correct eq_refl)as[converted].
 apply sq. eapply All2_impl;[exact converted|]. intros a b[A[typed compared]]. exists A. exact compared.
Qed.
Context (owner marker:inductive)(u:Instance.t)(members nrec:nat).

Theorem declaration_uniform_reflect : forall rawΓ parameters source output,
 declaration_uniform_raw declarations run owner marker u members nrec rawΓ parameters source output ->
 forall variables, parameters = map Ast.tRel variables ->
 forall Γ t T, typing Σ Γ t T -> trans t = source -> rawΓ = trans_local Γ ->
 All (fun a => ∑ A, typing Σ Γ a A) (map tRel variables) ->
 ∥ declaration_uniform_certificate Σ owner u members nrec (map tRel variables) Γ t ∥.
Proof.
 fix reflect 5. intros rawΓ parameters source output abstracted.
 destruct abstracted as
 [rawΓ parameters raw classified
 |rawΓ parameters raw s classified absent
 |rawΓ parameters raw ind args s classified nonproof decomposed same_block member uniform absent
 |rawΓ parameters raw ind v args output s classified nonproof decomposed different fields
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters raw next output s classified nonproof step rest];
 intros variables formal Γ original T typed erased ctx params; subst rawΓ.
 all: try (assert (notproof : ∥ nested_typed_nonproof Σ Γ original ∥) by
   (eapply declaration_source_nonproof; try eassumption; now rw erased);
   destruct notproof as [notproof]).
 - destruct(declaration_source_classification reader Γ original T typed)as[[A[s[[typedA sortA] computed]]]].
   rw erased in computed.
   pose proof(nested_partial_result_unique _ _ _ computed classified)as equal.
   inversion equal;subst s. apply sq,dus_proof. exists A. split;apply cumul_Refl;assumption.
 - apply sq, dus_closed. rw -no_ind_occ_trans erased. exact absent.
 - rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj typed decomposed)
     as [inputs [shape arguments]]. subst original args parameters.
   rw firstn_map in uniform.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (uniform' : nested_typed_uniform_with run (trans_local Γ) (map trans (firstn nrec inputs))
      (map trans (map tRel variables)) ↦ Some true).
   { rw map_map. exact uniform. }
   assert (converted : ∥ nested_typed_uniform_parameters Σ Γ (firstn nrec inputs) (map tRel variables) ∥).
   { eapply declaration_parameters_reflect; try eassumption. exact (All_firstn typed_inputs). }
   destruct converted as [conversions].
   pose proof (All_map_inv _ _ _ (forallb_All _ _ absent)) as free.
   apply sq, dus_recursive.
   + exact (box (conj same_block member)).
   + now apply nested_typed_nonproof_to_comparison.
   + exact conversions.
   + eapply All_impl; [exact free|]. intros t missing. constructor.
     rw -no_ind_occ_trans. exact missing.
 - rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj typed decomposed)
     as [inputs [shape arguments]]. subst original.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (converted : ∥ All (declaration_uniform_certificate Σ owner u members nrec
     (map tRel variables) Γ) inputs ∥).
   { clear typed erased decomposed classified nonproof notproof.
     revert inputs typed_inputs arguments. revert args output fields. fix list_reflect 3.
     intros args output fields. destruct fields as [|a b args output first remaining].
     - intros [|t inputs] checked equal; [|discriminate]. apply sq. constructor.
     - intros [|t inputs] checked equal; [discriminate|].
       cbn in equal. injection equal as head tail.
       destruct (nested_all_uncons checked) as [[U typed_t] premises].
       destruct (reflect _ _ _ _ first variables formal Γ t U typed_t head eq_refl params) as [one].
       destruct (list_reflect _ _ remaining inputs premises tail) as [others].
       apply sq. constructor; assumption. }
   destruct converted as [children]. apply sq, dus_inductive.
   + now apply nested_typed_nonproof_to_comparison.
   + exact different.
   + exact children.
 - destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A0 [B0 [[shape left] right]]]]]. subst original.
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv (annotated_prod_decl typed)) left eq_refl params) as [abstractA].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ B0 _
     (inversion_Prod_codom typed) right ltac:(change (TemplateBasicAst.mkdecl na None A :: trans_local Γ =
       TemplateBasicAst.mkdecl na None (trans A0) :: trans_local Γ); now rw left)
     ltac:(rw -nested_lift_variables; apply nested_typed_parameters_weaken;
       [exact wfΣ|exact (typing_wf_local (inversion_Prod_codom typed))|exact params])) as [abstractB].
   apply sq, dus_product.
   + now apply nested_typed_nonproof_to_comparison.
   + exact abstractA.
   + now rw nested_lift_variables.
 - destruct (nested_trans_lambda_inv _ _ _ _ erased)
     as [sa [sb [A0 [B0 [b0 [[shape left] right]]]]]]. subst original.
   destruct (nested_lambda_inputs typed) as [domain_typed body_typed].
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv domain_typed) left eq_refl params) as [abstractA].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ b0 _ body_typed right
     ltac:(change (TemplateBasicAst.mkdecl na None A :: trans_local Γ =
       TemplateBasicAst.mkdecl na None (trans A0) :: trans_local Γ); now rw left)
     ltac:(rw -nested_lift_variables; apply nested_typed_parameters_weaken;
       [exact wfΣ|exact (typing_wf_local body_typed)|exact params])) as [abstractB].
   apply sq, dus_lambda.
   + now apply nested_typed_nonproof_to_comparison.
   + exact abstractA.
   + now rw nested_lift_variables.
 - destruct (direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed
     ltac:(now rw erased)) as [[next_term [reduced next_erased]]].
   destruct (reflect _ _ _ _ rest variables formal Γ next_term T
     (positivity_step_typing wfΣ hInj (comparison_neutral_injectivity hComparison) _ _ _ reduced _ typed).1
     next_erased eq_refl params) as [certificate].
   apply sq. eapply dus_reduction.
   + now apply nested_typed_nonproof_to_comparison.
   + eapply pos_red_step; [exact reduced|apply pos_red_refl].
   + exact certificate.
Qed.

Corollary declaration_uniform_execution_reflect Γ variables t T output
 (typed : typing Σ Γ t T)
 (parameters : All (fun a => ∑ A, typing Σ Γ a A) (map tRel variables))
 (execution : declaration_uniform_abstraction declarations run owner marker u members nrec
   (trans_local Γ) (map Ast.tRel variables) (trans t) ↦ Some output) :
 ∥ declaration_uniform_certificate Σ owner u members nrec (map tRel variables) Γ t ∥.
Proof.
 destruct (declaration_uniform_sound declarations run owner marker u members nrec
   _ _ _ _ execution) as [checked].
 exact (declaration_uniform_reflect _ _ _ _ checked variables eq_refl Γ t T
   typed eq_refl eq_refl parameters).
Qed.
End Reflection.
