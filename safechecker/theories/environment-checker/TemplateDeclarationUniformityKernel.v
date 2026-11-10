(* Distributed under the terms of the MIT license. *)

(** * TemplateDeclarationUniformityReflection *)

From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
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
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel TemplateNestedPositivityTypedChecker.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectPositivity PCUICNestedPositivitySpec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require PCUICWfUniverses PCUICUniformParameters PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICComparisonPositivity PCUICLiftSubst PCUICUniformDeclaration.
From MetaRocq.SafeChecker Require TemplateDeclarationUniformity TemplateNestedPositivitySoundness TemplateStaged TemplateNestedPositivityChecker PCUICNestedPositivityNormalization TemplateDirectPositivity.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateNestedPositivityTermination TemplateUniformityPrimitives.
From MetaRocq.Template Require Ast AstUtils.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import PCUICUniformParameters.
Import TemplateDeclarationUniformity TemplateNestedPositivitySoundness.

Definition declaration_uniform_certificate {cf:checker_flags}{gc:GuardChecker}
 Σ owner u members nrec :=
 declaration_source Σ owner.(inductive_mind) u
   (fun ind => Box (ind.(inductive_mind) = owner.(inductive_mind) /\ ind.(inductive_ind) < members))
   (nested_comparison_nonproof (convSpec0 typing) Σ)
   (nested_comparison_proof (convSpec0 typing) Σ)
   (fun Γ arg formal => ∑ A, convSpec0 typing Σ Γ  arg formal A) nrec.

(** Reader contracts cover both completed environments and pending mutual
    arities. They describe successful typed reads without reducing proof bodies. *)
Record declaration_uniform_reader_contract {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 (Σ:global_env_ext) (run:nested_typed_reader) : Prop := {
 declaration_source_classification : forall Γ t T, typing Σ Γ t T ->
   ∥∑ A s r, typing Σ Γ t A * typing Σ Γ A (tSort s) *
     (nested_source_sort_with run (trans_local Γ) (trans t) ↦ Some r) *
     (Sort.is_sprop r = Sort.is_sprop s)∥;
 declaration_parameter_comparison : forall Γ args parameters,
   nested_uniform_typed Σ Γ args parameters ->
   exists answer,
     nested_typed_uniform_with run (trans_local Γ) (map trans args) (map trans parameters) ↦ Some answer /\
     (answer=true <-> ∥All2(fun arg formal=>∑ A,typing Σ Γ arg A * convSpec0 typing Σ Γ  arg formal A) args parameters∥)
}.
Arguments declaration_source_classification {_ _ _ _ _ _} _ _ _ _ _.
Arguments declaration_parameter_comparison {_ _ _ _ _ _} _ _ _ _ _.

Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ) (hInj:DeepTypeCtorInjStatement Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_positivity_view Σ declarations)
 (run:nested_typed_reader)
 (reader:declaration_uniform_reader_contract Σ run).

Lemma declaration_source_nonproof Γ t T s (typed:typing Σ Γ t T)
 (classified:nested_source_sort_with run (trans_local Γ) (trans t) ↦ Some s)
 (nonproof:s<>sSProp) : ∥nested_typed_nonproof Σ Γ t∥.
Proof.
 destruct(declaration_source_classification reader Γ t T typed)as[[A[s0[r[[[inferred sorted]computed]sprop]]]]].
 pose proof(nested_partial_result_unique _ _ _ computed classified)as same.
 injection same as same. subst r. apply sq. exists A,s0. split;[split;assumption|].
 intros ->. apply nonproof. destruct s; cbn in sprop; congruence.
Qed.

Lemma declaration_parameters_reflect Γ args parameters
 (uniform:nested_uniform_typed Σ Γ args parameters)
 (execution:nested_typed_uniform_with run (trans_local Γ) (map trans args) (map trans parameters) ↦ Some true):
 ∥nested_typed_uniform_parameters Σ Γ args parameters∥.
Proof.
 destruct(declaration_parameter_comparison reader Γ args parameters uniform)as[answer[computed correct]].
 pose proof(nested_partial_result_unique _ _ _ computed execution)as same.
 injection same as same. subst answer. destruct(proj1 correct eq_refl)as[converted].
 apply sq. eapply All2_impl;[exact converted|]. intros a b[A[typed compared]]. exists A. exact compared.
Qed.
Context (owner marker:inductive)(u:Instance.t)(members nrec:nat).

(** Erasure drops lifts: a certificate for the lift core of a typed
    non-proof source certifies the source itself, one [dus_up] per lift. *)
Lemma declaration_peel_lifts parameters Γ : forall t T,
 typing Σ Γ t T -> nested_typed_nonproof Σ Γ t ->
 (forall U, typing Σ Γ (source_surface_core t) U -> nested_typed_nonproof Σ Γ (source_surface_core t) ->
   ∥ declaration_uniform_certificate Σ owner u members nrec parameters Γ (source_surface_core t) ∥) ->
 ∥ declaration_uniform_certificate Σ owner u members nrec parameters Γ t ∥.
Proof.
 intro t. induction t; intros T typed nonproof core; try exact (core T typed nonproof).
 - match goal with |- ∥ declaration_uniform_certificate _ _ _ _ _ _ _ (tUp ?a ?b ?c) ∥ =>
     rename a into u0, b into u1, c into t end.
   match goal with IH: forall T, typing _ _ t T -> _ |- _ => rename IH into IHt end.
   cbn [source_surface_core] in core.
   destruct (PCUICConversionBoundary.inversion_tUp typed) as [typedA _].
   assert (nonproofA : nested_typed_nonproof Σ Γ t).
   { exists (tSort u0), (Sort.super u0). split; [split; [exact typedA|]|].
     - apply type_Sort; [exact (typing_wf_local typedA)|exact (PCUICWfUniverses.typing_wf_sort wfΣ typedA)].
     - destruct u0; cbn; discriminate. }
   destruct (IHt _ typedA nonproofA core) as [certificate].
   apply sq, dus_up; [now apply nested_typed_nonproof_to_comparison|exact certificate].
 - (* An arity lift is peeled the same way, by [dus_upA]
      (TO_REVIEW note 108). *)
   match goal with |- ∥ declaration_uniform_certificate _ _ _ _ _ _ _ (tUpA ?a ?b ?c) ∥ =>
     rename a into upT, b into ups, c into upf end.
   match goal with IH: forall T, typing _ _ upf T -> _ |- _ => rename IH into IHf end.
   cbn [source_surface_core] in core.
   destruct (upA_body_typed_nonproof wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm _ _ _ _ _ typed) as [sT body_nonproof].
   assert (nonproof_f : nested_typed_nonproof Σ Γ upf) by (exists upT, sT; exact body_nonproof).
   destruct (IHf _ (nested_typed_upA_body typed) nonproof_f core) as [certificate].
   apply sq, dus_upA; [now apply nested_typed_nonproof_to_comparison|exact certificate].
Qed.

Theorem declaration_uniform_reflect : forall rawΓ parameters source output,
 declaration_uniform_raw declarations run owner marker u members nrec rawΓ parameters source output ->
 forall variables, parameters = map Ast.tRel variables ->
 forall Γ t T, typing Σ Γ t T -> trans t = source -> rawΓ = trans_local Γ ->
 (forall j, j < members ->
   nested_parameter_instance (Σ:=Σ) (mkInd owner.(inductive_mind) j) u Γ (map tRel variables)) ->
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
 - destruct(declaration_source_classification reader Γ original T typed)as[[A[s[r[[[typedA sortA] computed] sprop]]]]].
   rw erased in computed.
   pose proof(nested_partial_result_unique _ _ _ computed classified)as equal.
   inversion equal;subst r.
   assert (s = sSProp) as -> by (destruct s; cbn in sprop; congruence). apply sq,dus_proof. exists A. split;apply conv_Refl;assumption.
 - apply sq, dus_closed. rw -no_ind_occ_trans erased. exact absent.
 - rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm typed decomposed)
     as [inputs [shape arguments]]. subst args parameters.
   apply (declaration_peel_lifts _ Γ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   rw firstn_map in uniform.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (uniform' : nested_typed_uniform_with run (trans_local Γ) (map trans (firstn nrec inputs))
      (map trans (map tRel variables)) ↦ Some true).
   { rw map_map. exact uniform. }
   assert (converted : ∥ nested_typed_uniform_parameters Σ Γ (firstn nrec inputs) (map tRel variables) ∥).
   { assert (instance : nested_parameter_instance (Σ:=Σ) ind u Γ (map tRel variables)).
     { destruct ind as [mind j]. cbn in same_block, member. rw same_block. exact (params j member). }
     eapply declaration_parameters_reflect; [|exact uniform'].
     exact (nested_parameter_instance_uniform_typed wfΣ _ _ Γ nrec inputs _ T instance typed). }
   destruct converted as [conversions].
   pose proof (All_map_inv _ _ _ (forallb_All _ _ absent)) as free.
   apply sq, dus_recursive.
   + exact (box (conj same_block member)).
   + now apply nested_typed_nonproof_to_comparison.
   + exact conversions.
   + eapply All_impl; [exact free|]. intros t missing. constructor.
     rw -no_ind_occ_trans. exact missing.
 - rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm typed decomposed)
     as [inputs [shape arguments]].
   apply (declaration_peel_lifts _ Γ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (converted : ∥ All (declaration_uniform_certificate Σ owner u members nrec
     (map tRel variables) Γ) inputs ∥).
   { clear typed erased decomposed classified nonproof notproof shape.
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
     as [sa [sb [A0 [B0 [[shape left] right]]]]].
   apply (declaration_peel_lifts _ Γ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv (annotated_prod_decl typed)) left eq_refl params) as [abstractA].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ B0 _
     (inversion_Prod_codom typed) right ltac:(change (TemplateBasicAst.mkdecl na None A :: trans_local Γ =
       TemplateBasicAst.mkdecl na None (trans A0) :: trans_local Γ); now rw left)
     ltac:(intros j hj; rw -nested_lift_variables;
       exact (nested_parameter_instance_lift _ _ _ _ _ (params j hj)))) as [abstractB].
   apply sq, dus_product.
   + now apply nested_typed_nonproof_to_comparison.
   + exact abstractA.
   + now rw nested_lift_variables.
 - destruct (nested_trans_lambda_inv (source_surface_core original) _ _ _ (source_surface_core_not_lift original)
       (eq_trans (template_trans_source_surface_core original) erased))
     as [sa [sb [A0 [B0 [b0 [[shape left] right]]]]]].
   apply (declaration_peel_lifts _ Γ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   destruct (nested_lambda_inputs typed) as [domain_typed body_typed].
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv domain_typed) left eq_refl params) as [abstractA].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ b0 _ body_typed right
     ltac:(change (TemplateBasicAst.mkdecl na None A :: trans_local Γ =
       TemplateBasicAst.mkdecl na None (trans A0) :: trans_local Γ); now rw left)
     ltac:(intros j hj; rw -nested_lift_variables;
       exact (nested_parameter_instance_lift _ _ _ _ _ (params j hj)))) as [abstractB].
   apply sq, dus_lambda.
   + now apply nested_typed_nonproof_to_comparison.
   + exact abstractA.
   + now rw nested_lift_variables.
 - refine (direct_positivity_reduct_real_ind wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm view Γ
     (fun x => nested_typed_nonproof Σ Γ x ->
        ∥ declaration_uniform_certificate Σ owner u members nrec (map tRel variables) Γ x ∥)
     _ _ step _ _ _ original T erased typed notproof).
   + intros s0 s1 A0 X typed_up inner notproof_up.
     destruct (inner (nested_up_body_nonproof wfΣ _ _ _ _ _ typed_up)) as [certificate].
     apply sq, dus_up; [now apply nested_typed_nonproof_to_comparison|exact certificate].
   + intros x y X typed_x silent inner notproof_x.
     destruct (inner (nested_step_nonproof wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm _ _ _ silent notproof_x))
       as [certificate].
     apply sq. eapply dus_reduction.
     * now apply nested_typed_nonproof_to_comparison.
     * eapply pos_red_step; [exact silent|apply pos_red_refl].
     * exact certificate.
   + intros x y X typed_x real erased_y notproof_x.
     destruct (reflect _ _ _ _ rest variables formal Γ y X
       (positivity_step_typing wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm _ _ _ real _ typed_x).1
       erased_y eq_refl params) as [certificate].
     apply sq. eapply dus_reduction.
     * now apply nested_typed_nonproof_to_comparison.
     * eapply pos_red_step; [exact real|apply pos_red_refl].
     * exact certificate.
Qed.

Corollary declaration_uniform_execution_reflect Γ variables t T output
 (typed : typing Σ Γ t T)
 (parameters : forall j, j < members ->
   nested_parameter_instance (Σ:=Σ) (mkInd owner.(inductive_mind) j) u Γ (map tRel variables))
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

(** * TemplateDeclarationUniformityReaders *)

Import PCUICPrimitiveFree.
(** Typed readers reflect declaration checking into marker-independent
    uniformity certificates, including every mutual member. SProp proofs
    remain opaque. Reader contracts support pending arities as well as
    completed environments. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
Import PCUICWeakeningTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel TemplateNestedPositivityTypedChecker PartialFixpoint TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectPositivity PCUICNestedPositivitySpec.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import TemplateNestedPositivitySoundness TemplateNestedPositivityTypedChecker TemplateStaged TemplateDirectConversionModel PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Readers.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}
 (hInj:DeepTypeCtorInjStatement Σ)(hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:DeclarativeComparisonInjectivity Σ).

Lemma declaration_completed_reader declarations
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations):
 declaration_uniform_reader_contract Σ
   (nested_completed_reader declarations (template_universes Σ)).
Proof.
 constructor.
 - intros Γ t T typed. exact(nested_source_sort_total wfΣ hInj hNorm hComparison translated Γ t T typed).
 - intros Γ args parameters uniform.
   exact(nested_typed_uniform_total wfΣ
     (completed_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison)
       hNorm hComparison declarations translated) Γ args parameters uniform).
Qed.

Lemma declaration_staged_reader ds
 (translated:staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds):
 declaration_uniform_reader_contract Σ (nested_staged_reader ds (template_universes Σ)).
Proof.
 constructor.
 - intros Γ t T typed.
   destruct(staged_reader_total wfΣ hInj (comparison_neutral_injectivity hComparison)
     hNorm hComparison ds translated t Γ T typed)as[t'[X[[[_ inferred]raised]read]]].
   destruct(annotated_typing_boundary(wfΣ:=wfΣ)inferred)as[k sortedX].
   destruct(staged_sort_total wfΣ hInj (comparison_neutral_injectivity hComparison)
     hNorm hComparison ds translated sortedX)as[X'[r[[[_ sortedX']below]readX]]].
   destruct(annotated_typing_boundary(wfΣ:=wfΣ)typed)as[s sortedT].
   apply sq. exists T,s,r. split;[split;[split;assumption|]|].
   + unfold nested_source_sort_with. eapply hasdef_bind.
     * exact(staged_split_graph_value ds (template_universes Σ) _ _ read).
     * exact(staged_split_graph_value ds (template_universes Σ) _ _ readX).
   + transitivity (Sort.is_sprop k).
     * exact(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(leq_relevance_eq below)).
     * eapply nested_raise_sprop; eassumption.
 - intros Γ args parameters uniform.
   exact(nested_typed_uniform_total wfΣ
     (staged_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison)
       hNorm hComparison ds translated) Γ args parameters uniform).
Qed.
End Readers.

(** * TemplateDeclarationUniformityTotal *)

Import PCUICPrimitiveFree.
(** Totality of typed preferred abstraction and exhaustive candidate generation
    on typed original sources. SProp leaves do not traverse proof bodies. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateNestedPositivityReflection PCUICNestedPositivityNormalization PCUICNestedPositivityAbstraction PCUICNestedPositivitySpec TemplateDirectInductiveCorrectness TemplateDirectPositivity TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateConversionTwoContexts TemplateDirectConversionModel PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import TemplateDeclarationUniformity TemplateNestedPositivityTermination.
Section RawTotal.
Context(declarations:Ast.Env.global_declarations)
 (run:nested_typed_reader)(owner marker:inductive)(u:Instance.t)(members nrec:nat).
Let preferred:=declaration_uniform_body declarations run owner marker u members nrec.
Lemma declaration_uniform_arguments_total Γ ps args:
 All(fun t=>exists result,graph preferred(Γ,(ps,t))result)args->
 exists result,orec_returns preferred(nested_typed_abstraction_args Γ ps args)result.
Proof.
 intro ready. induction ready as[|a args[first checked]ready[rest tail]].
 - exists(Some []). constructor.
 - cbn[nested_typed_abstraction_args]. destruct first as[first|].
   + eexists. eapply returns_call;[exact checked|]. eapply orec_returns_bind;[exact tail|constructor].
   + exists None. eapply returns_call;[exact checked|constructor].
Qed.
Lemma declaration_uniform_nonproof_total Γ ps t
 (children:forall q,nested_typed_call_descent declarations q(Γ,(ps,t))->exists result,graph preferred q result)
 (uniform:forall ind args,AstUtils.decompose_app t=(Ast.tInd ind u,args)->
   ind.(inductive_mind)=owner.(inductive_mind)->ind.(inductive_ind)<members->
   exists answer,nested_typed_uniform_with run Γ(firstn nrec args)ps ↦ Some answer):
 exists result,orec_returns preferred(declaration_uniform_nonproof declarations run owner marker u members nrec Γ ps t)result.
Proof.
 unfold declaration_uniform_nonproof.
 destruct(template_no_ind_occ owner.(inductive_mind) t)eqn:closed;[eexists;constructor|].
 assert(reduce:exists result,orec_returns preferred
   (match direct_positivity_reduct declarations t with
    |Some next=>nested_typed_abstraction_call Γ ps next o_ret
    |None=>o_ret (if template_no_ind_occ owner.(inductive_mind)t then Some t else None) end)result).
 { destruct(direct_positivity_reduct declarations t)as[next|]eqn:step.
   - destruct(children _ (ntcd_reduction _ _ _ _ _ step))as[result checked].
     eexists. eapply returns_call;[exact checked|constructor].
   - eexists. constructor. }
 assert(fallback:exists result,orec_returns preferred
  (let '(head,args):=AstUtils.decompose_app t in
   match head with
   |Ast.tInd ind v=>
     if eqb ind.(inductive_mind)owner.(inductive_mind)then
       if Nat.ltb ind.(inductive_ind) members && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
         orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)ps))(fun answer=>
           o_ret(match answer with|Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))|_=>None end))
       else o_ret None
     else orec_bind(nested_typed_abstraction_args Γ ps args)
       (fun results=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))results))
   |_=>match direct_positivity_reduct declarations t with
     |Some next=>nested_typed_abstraction_call Γ ps next o_ret
     |None=>o_ret (if template_no_ind_occ owner.(inductive_mind)t then Some t else None) end end)result).
 { destruct(AstUtils.decompose_app t)as[head args]eqn:shape.
   destruct head;try exact reduce.
   destruct(eqb ind.(inductive_mind)owner.(inductive_mind)) eqn:g0.
   - destruct(Nat.ltb ind.(inductive_ind) members && eqb u0 u && forallb(template_no_ind_occ owner.(inductive_mind))args) eqn:guard.
     + apply andb_true_iff in guard as [guard _]. apply andb_true_iff in guard as [g1 g2].
       apply eqb_eq in g0. apply Nat.ltb_lt in g1. apply eqb_eq in g2. subst u0.
       destruct(uniform _ _ eq_refl g0 g1)as[answer checked]. eexists.
       eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact checked|constructor].
     + eexists. constructor.
   - assert(ready:All(fun a=>exists result,graph preferred(Γ,(ps,a))result)args).
     { apply In_All. intros a member. apply children. eapply ntcd_argument;eassumption. }
     destruct(declaration_uniform_arguments_total _ _ _ ready)as[result checked].
     eexists. eapply orec_returns_bind;[exact checked|constructor]. }
 rw closed in fallback. destruct t;try exact fallback.
 all: destruct(children _ (ltac:(apply ntcd_product_domain||apply ntcd_lambda_domain)))as[[left|]checked].
  all: try(exists None;eapply returns_call;[exact checked|constructor]).
  all: destruct(children _ (ltac:(apply ntcd_product_body||apply ntcd_lambda_body)))as[right checked_right].
  all: eexists;eapply returns_call;[exact checked|];eapply returns_call;[exact checked_right|constructor].
Qed.
End RawTotal.
Section Typed.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(injectivity:DeepTypeCtorInjStatement Σ)
 (normalization:TypingCertificates.DeepNormalizationIn Σ)(comparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_positivity_view Σ declarations)
 (run:nested_typed_reader)
 (reader:declaration_uniform_reader_contract Σ run).
Lemma declaration_uniform_call_reflect_core q parent(step:nested_typed_call_descent declarations q parent):
 forall Γ ps source T,typing Σ Γ source T->nested_typed_nonproof Σ Γ source->
 match source with tUp _ _ _|tUpA _ _ _=>False|_=>True end->All(fun p=>∑ U,typing Σ Γ p U)ps->
 parent=(trans_local Γ,(map trans ps,trans source))->
 ∥∑ Δ child U formals,Relation_Operators.clos_trans _ (nested_typed_source_descent Σ)(Δ,child)(Γ,source)*
   (typing Σ Δ child U*(All(fun p=>∑ V,typing Σ Δ p V)formals*
     ((forall owner u,nested_parameter_instance (Σ:=Σ) owner u Γ ps->nested_parameter_instance (Σ:=Σ) owner u Δ formals)*
     (q=(trans_local Δ,(map trans formals,trans child))))))∥.
Proof.
 destruct step as[rawΓ rawps na A B|rawΓ rawps na A B|
   rawΓ rawps na A B|rawΓ rawps na A B|rawΓ rawps t ind u args a shape member|
   rawΓ rawps t next step];intros Γ ps source T typed nonproof root parameters erased;
   assert(plain:source_surface_core source=source) by (destruct source; first[reflexivity|contradiction]);
   injection erased as ctx params source_eq;subst rawΓ rawps.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[shape left]right]]]]]. rw plain in shape. subst source.
   apply sq. exists Γ,domain,(tSort sa),ps. split;[apply Relation_Operators.t_step; split;[constructor|exact(sq nonproof)]|]. split.
   + exact(unlift_TypUniv(annotated_prod_decl typed)).
   + split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw left.
 - destruct(template_trans_product_inv _ _ _ _ (eq_sym source_eq))as[sa[sb[domain[body[[shape left]right]]]]]. rw plain in shape. subst source.
   pose proof(inversion_Prod_codom typed)as body_typed.
   apply sq. exists(vass na sa domain::Γ),body,(tSort sb),(map(lift 1 0)ps). split;[apply Relation_Operators.t_step; split;[constructor|exact(sq nonproof)]|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + split;[exact(fun o v i=>nested_parameter_instance_lift o v Γ ps _ i)|].
     rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - destruct(nested_trans_lambda_inv source _ _ _ root (eq_sym source_eq))as[sa[sb[domain[cache[body[[shape left]right]]]]]]. subst source.
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists Γ,domain,(tSort sa),ps. split;[apply Relation_Operators.t_step; split;[constructor|exact(sq nonproof)]|]. split.
   + exact(unlift_TypUniv domain_typed).
   + split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw left.
 - destruct(nested_trans_lambda_inv source _ _ _ root (eq_sym source_eq))as[sa[sb[domain[cache[body[[shape left]right]]]]]]. subst source.
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   apply sq. exists(vass na sa domain::Γ),body,cache,(map(lift 1 0)ps). split;[apply Relation_Operators.t_step; split;[constructor|exact(sq nonproof)]|]. split;[exact body_typed|]. split.
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + split;[exact(fun o v i=>nested_parameter_instance_lift o v Γ ps _ i)|].
     rw nested_trans_lifted_parameters. rw -left -right. reflexivity.
 - subst t. destruct(template_trans_inductive_inv valid injectivity normalization typed shape)as[actual[core arguments]]. rw plain in core. subst source.
   rw -arguments in member. apply in_map_iff in member. destruct member as[child[same member]].
   destruct(All_In _ _ _ member(nested_inductive_arguments typed))as[[U checked]].
   apply sq. exists Γ,child,U,ps. split;[apply Relation_Operators.t_step; split;[now constructor|exact(sq nonproof)]|]. split;[exact checked|]. split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw same.
 - subst t.
   assert (chain : nested_typed_nonproof Σ Γ source ->
     ∥∑ child U, Relation_Operators.clos_trans _ (nested_typed_source_descent Σ)(Γ,child)(Γ,source) *
        typing Σ Γ child U * (trans child = next)∥).
   { refine (direct_positivity_reduct_real_ind valid injectivity (comparison_neutral_injectivity comparison) normalization view Γ
       (fun x => nested_typed_nonproof Σ Γ x ->
          ∥∑ child U, Relation_Operators.clos_trans _ (nested_typed_source_descent Σ)(Γ,child)(Γ,x) *
             typing Σ Γ child U * (trans child = next)∥)
       _ _ step _ _ _ source T eq_refl typed).
     - intros s0 s1 A0 X typed_up inner notproof.
       destruct (inner (nested_up_body_nonproof valid _ _ _ _ _ typed_up)) as [[child [U [[edge typed_child] erased_child]]]].
       apply sq. exists child, U. split; [split; [|exact typed_child]|exact erased_child].
       eapply Relation_Operators.t_trans; [exact edge|].
       apply Relation_Operators.t_step. split; [apply nsd_up|exact (sq notproof)].
     - intros x y X typed_x silent inner notproof.
       destruct (inner (nested_step_nonproof valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ silent notproof))
         as [[child [U [[edge typed_child] erased_child]]]].
       apply sq. exists child, U. split; [split; [|exact typed_child]|exact erased_child].
       eapply Relation_Operators.t_trans; [exact edge|].
       apply Relation_Operators.t_step. split; [apply nsd_reduction; exact silent|exact (sq notproof)].
     - intros x y X typed_x real erased_y notproof.
       apply sq. exists y, X. split; [split|exact erased_y].
       + apply Relation_Operators.t_step. split; [apply nsd_reduction; exact real|exact (sq notproof)].
       + exact (positivity_step_typing valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ real _ typed_x).1. }
   destruct (chain nonproof) as [[child [U [[edge typed_child] erased_child]]]].
   apply sq. exists Γ,child,U,ps. split;[exact edge|]. split;[exact typed_child|].
   split;[exact parameters|]. split;[exact(fun _ _ i=>i)|]. now rw erased_child.
Qed.
Lemma declaration_uniform_call_reflect q parent(step:nested_typed_call_descent declarations q parent):
 forall Γ ps source T,typing Σ Γ source T->nested_typed_nonproof Σ Γ source->All(fun p=>∑ U,typing Σ Γ p U)ps->
 parent=(trans_local Γ,(map trans ps,trans source))->
 ∥∑ Δ child U formals,Relation_Operators.clos_trans _ (nested_typed_source_descent Σ)(Δ,child)(Γ,source)*
   (typing Σ Δ child U*(All(fun p=>∑ V,typing Σ Δ p V)formals*
     ((forall owner u,nested_parameter_instance (Σ:=Σ) owner u Γ ps->nested_parameter_instance (Σ:=Σ) owner u Δ formals)*
     (q=(trans_local Δ,(map trans formals,trans child))))))∥.
Proof.
 intros Γ ps source T typed nonproof parameters erased.
 destruct(nested_core_typed _ _ _ typed) as [Uc typedc].
 rw -(template_trans_source_surface_core source) in erased.
 destruct(declaration_uniform_call_reflect_core q parent step Γ ps _ Uc typedc
   (nested_core_nonproof valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ typed nonproof)
   (source_surface_core_not_lift source) parameters erased)
   as [[Δ[child[U[formals[edge rest]]]]]].
 apply sq. exists Δ,child,U,formals. split;[|exact rest].
 exact(nested_typed_core_descent valid injectivity normalization comparison Γ source T typed nonproof _ edge).
Qed.

Context(owner marker:inductive)(u:Instance.t)(members nrec:nat).
Let preferred:=declaration_uniform_body declarations run owner marker u members nrec.
Theorem declaration_uniform_accessible Γ t
 (accessible:Acc(nested_typed_source_descent Σ)(Γ,t)):
 forall T ps,typing Σ Γ t T->All(fun p=>∑ U,typing Σ Γ p U)ps->
 (forall j, j < members -> nested_parameter_instance (Σ:=Σ) (mkInd owner.(inductive_mind) j) u Γ ps)->
 exists result,graph preferred(trans_local Γ,(map trans ps,trans t))result.
Proof.
 apply Transitive_Closure.Acc_clos_trans in accessible.
 remember(Γ,t)as state eqn:same in accessible. revert Γ t same.
 induction accessible as[state smaller ih]. intros Γ t same T ps typed parameters instances. subst state.
 destruct(declaration_source_classification reader Γ t T typed)
   as[[A[s[r[[[inferred sorted]classified]sprop]]]]].
 assert(nonproof:s<>sSProp->nested_typed_nonproof Σ Γ t).
 { intro relevant. exists A,s. split;[split;assumption|exact relevant]. }
 assert(ready: s<>sSProp->forall q,
   nested_typed_call_descent declarations q(trans_local Γ,(map trans ps,trans t))->
   exists result,graph preferred q result).
 { intros relevant q edge.
   destruct(declaration_uniform_call_reflect _ _ edge Γ ps t T typed (nonproof relevant) parameters eq_refl)
     as[[Δ[child[U[formals[step[checked[params[inst erased]]]]]]]]].
   subst q. eapply(ih(Δ,child));[exact step|reflexivity|exact checked|exact params|].
   intros j hj. exact(inst _ _ (instances j hj)). }
 assert(uniform:forall ind args,AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args)->
   ind.(inductive_mind)=owner.(inductive_mind)->ind.(inductive_ind)<members->
   exists answer,nested_typed_uniform_with run(trans_local Γ)(firstn nrec args)(map trans ps) ↦ Some answer).
 { intros ind args shape same_block member.
   destruct(template_trans_inductive_inv valid injectivity normalization typed shape)as[actual[shapeT shapeArgs]].
   destruct(nested_core_typed _ _ _ typed) as [Uc typedc]. rw shapeT in typedc.
   rw -shapeArgs firstn_map.
   assert (instance : nested_parameter_instance (Σ:=Σ) ind u Γ ps).
   { destruct ind as [mind j]. cbn in same_block, member. rw same_block. exact (instances j member). }
   destruct(declaration_parameter_comparison reader Γ(firstn nrec actual)ps
     (nested_parameter_instance_uniform_typed valid _ _ Γ nrec actual _ Uc instance typedc))
     as[answer[computed correct]]. exists answer. exact computed. }
 destruct r.
 - eexists. apply orec_returns_graph. cbn[preferred declaration_uniform_body].
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|constructor].
 - destruct(declaration_uniform_nonproof_total declarations run owner marker u members nrec _ _ _
     (ready (ltac:(intros ->; cbn in sprop; discriminate)))uniform)as[result executed].
   exists result. apply orec_returns_graph. cbn[preferred declaration_uniform_body].
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
 - destruct(declaration_uniform_nonproof_total declarations run owner marker u members nrec _ _ _
     (ready (ltac:(intros ->; cbn in sprop; discriminate)))uniform)as[result executed].
   exists result. apply orec_returns_graph. cbn[preferred declaration_uniform_body].
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact classified|exact executed].
Qed.

Theorem declaration_uniform_total Γ t T ps (typed:typing Σ Γ t T)
 (parameters:All(fun p=>∑ U,typing Σ Γ p U)ps)
 (instances:forall j, j < members -> nested_parameter_instance (Σ:=Σ) (mkInd owner.(inductive_mind) j) u Γ ps):
 exists result,declaration_uniform_abstraction declarations run owner marker u members nrec
   (trans_local Γ)(map trans ps)(trans t) ↦ result.
Proof.
 destruct(declaration_uniform_accessible Γ t
   (nested_typed_source_accessible valid injectivity normalization comparison _ _ _ typed)
   T ps typed parameters instances)as[result executed].
 exists result. now apply computational_pfix_graph_iff.
Qed.

(** ** Completeness of the declaration check

    Every certified source is accepted by a completed execution. Classification
    is total on typed sources, so a proof certificate cannot be classified as
    a non-proof. The checker's reduction is the translation of the deterministic
    positivity step, and products, abstractions and inductive applications have
    no steps, so the reductions of a certificate are exactly those the checker
    performs. *)
Lemma declaration_uniform_nonproof_reduct Γ ps t next
 (step:direct_positivity_reduct declarations t=Some next):
 declaration_uniform_nonproof declarations run owner marker u members nrec Γ ps t =
 if template_no_ind_occ owner.(inductive_mind) t then o_ret(Some t)
 else nested_typed_abstraction_call Γ ps next o_ret.
Proof.
 unfold declaration_uniform_nonproof. destruct(template_no_ind_occ _ t);[reflexivity|].
 destruct t; try discriminate step; cbn[AstUtils.decompose_app]; try now rw step.
 destruct t. all: try (now rw step). all: discriminate step.
Qed.

Lemma declaration_uniform_nonproof_inductive Γ ps t ind v args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind v,args)):
 declaration_uniform_nonproof declarations run owner marker u members nrec Γ ps t =
 if template_no_ind_occ owner.(inductive_mind) t then o_ret(Some t) else
 (if eqb ind.(inductive_mind)owner.(inductive_mind)then
   if Nat.ltb ind.(inductive_ind) members && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
     orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)ps))(fun uniform=>
       o_ret(match uniform with Some true=>Some(Ast.mkApps(Ast.tInd marker u)(skipn nrec args))|_=>None end))
   else o_ret None
 else orec_bind(nested_typed_abstraction_args Γ ps args)(fun args=>o_ret(option_map(Ast.mkApps(Ast.tInd ind v))args))).
Proof.
 unfold declaration_uniform_nonproof. destruct(template_no_ind_occ _ t);[reflexivity|].
 destruct t; cbn[AstUtils.decompose_app]in shape; try discriminate; inversion shape; subst; reflexivity.
Qed.

Lemma declaration_uniform_node Γ ps t T result
 (typed:typing Σ Γ t T)
 (execution:graph preferred(trans_local Γ,(map trans ps,trans t))result):
 result=Some(trans t) \/
 (∥nested_typed_nonproof Σ Γ t∥ /\
  orec_returns preferred(declaration_uniform_nonproof declarations run owner marker u members nrec
    (trans_local Γ)(map trans ps)(trans t))result).
Proof.
 destruct(declaration_source_classification reader Γ t T typed)as[[A[s[r[[[inferred sorted]classified]sprop]]]]].
 apply orec_graph_returns in execution. cbn[preferred declaration_uniform_body]in execution.
 apply orec_returns_bind_inv in execution as [observed [read returned]].
 apply nested_candidate_lift_inv in read.
 pose proof(nested_partial_result_unique _ _ _ read classified)as same. subst observed.
 destruct r.
 - left. apply orec_returns_ret_inv in returned. now symmetry.
 - right. split;[|exact returned]. apply sq. exists A,s. split;[split;assumption|intros ->; cbn in sprop; discriminate].
 - right. split;[|exact returned]. apply sq. exists A,s. split;[split;assumption|intros ->; cbn in sprop; discriminate].
Qed.

Theorem declaration_uniform_complete : forall ps Γ t,
 declaration_uniform_certificate Σ owner u members nrec ps Γ t ->
 forall T, typing Σ Γ t T -> All(fun p=>∑ U,typing Σ Γ p U)ps ->
 (forall j, j < members -> nested_parameter_instance (Σ:=Σ) (mkInd owner.(inductive_mind) j) u Γ ps) ->
 forall result, graph preferred(trans_local Γ,(map trans ps,trans t))result -> result<>None.
Proof.
 fix complete 4. intros ps Γ t certificate T typed parameters instances result execution.
 destruct certificate as [ps Γ t opaque|ps Γ t absent|ps Γ ind args head relevant same absent|
   ps Γ ind v args relevant foreign children|ps Γ na sA sB A B relevant domain codomain|
   ps Γ na sA sB A B b relevant domain body|ps Γ t reduct relevant reduced rest|ps Γ s s' A nonproofA inner|ps Γ upT ups upf nonproofA inner].
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[[nonproof] _]];[discriminate|].
   exfalso. destruct opaque as[P[self prop]].
   exact(nested_typed_nonproof_excludes_proof valid injectivity normalization Γ t P nonproof
     (conv_typing valid Γ  t t P self).1 (conv_typing valid Γ  P P (tSort sSProp) prop).1).
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   unfold declaration_uniform_nonproof in returned. rw no_ind_occ_trans absent in returned.
   apply orec_returns_ret_inv in returned. now subst.
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   assert(shape:AstUtils.decompose_app(trans(tInd ind u args))=(Ast.tInd ind u,map trans args)).
   { cbn[trans]. apply AstUtils.decompose_app_mkApps. reflexivity. }
   rw(declaration_uniform_nonproof_inductive _ _ _ _ _ _ shape)in returned.
   destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
   destruct head as [[same_mind member]].
   assert(free:forallb(template_no_ind_occ owner.(inductive_mind))(map trans args)=true).
   { clear -absent. induction absent as [|a args [h] rest ih];[reflexivity|]. cbn. now rw no_ind_occ_trans h ih. }
   rw same_mind !eqb_refl (proj2 (Nat.ltb_lt _ _) member) free in returned. cbn[andb] in returned.
   apply orec_returns_bind_inv in returned as [answer [compared returned]].
   apply nested_candidate_lift_inv in compared. rw firstn_map in compared.
   destruct(declaration_parameter_comparison reader Γ (firstn nrec args) ps
     (nested_parameter_instance_uniform_typed valid _ _ Γ nrec args _ T
       ltac:(destruct ind as [mind j]; cbn in same_mind, member; rw same_mind; exact (instances j member)) typed))
     as [b [computed correct]].
   assert(b=true) as ->.
   { apply correct. apply sq. eapply All2_impl;[exact same|]. intros a f [A c]. exists A.
     split;[exact(conv_typing valid Γ  a f A c).1|exact c]. }
   pose proof(nested_partial_result_unique _ _ _ compared computed) as ->.
   apply orec_returns_ret_inv in returned. now subst.
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   assert(shape:AstUtils.decompose_app(trans(tInd ind v args))=(Ast.tInd ind v,map trans args)).
   { cbn[trans]. apply AstUtils.decompose_app_mkApps. reflexivity. }
   rw(declaration_uniform_nonproof_inductive _ _ _ _ _ _ shape)in returned.
   destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
   destruct(eqb_spec ind.(inductive_mind) owner.(inductive_mind));[contradiction|].
   apply orec_returns_bind_inv in returned as [outputs [fields returned]].
   apply orec_returns_ret_inv in returned. subst result.
   enough(outputs<>None) by (destruct outputs;[discriminate|contradiction]).
   pose proof(nested_inductive_arguments typed)as typed_args.
   clear shape typed execution relevant foreign.
   revert args children typed_args outputs fields. fix traverse 2.
   intros args children typed_args outputs fields.
   destruct children as [|a args head tail].
   + cbn in fields. apply orec_returns_ret_inv in fields. now subst.
   + cbn[map nested_typed_abstraction_args] in fields.
     apply orec_returns_call_inv in fields as [first [first_exec continuation]].
     destruct(nested_all_uncons typed_args) as [[U typed_a] remaining].
     destruct first as [o|];[|exfalso; exact(complete _ _ _ head _ typed_a parameters instances _ first_exec eq_refl)].
     apply orec_returns_bind_inv in continuation as [others [others_exec returned]].
     apply orec_returns_ret_inv in returned. subst outputs.
     destruct others as [others|];[discriminate|exact(traverse _ tail remaining _ others_exec)].
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   cbn[trans] in returned. unfold declaration_uniform_nonproof in returned.
   destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
   apply orec_returns_call_inv in returned as [left [left_exec continuation]].
   destruct left as [left|];
     [|exfalso;exact(complete _ _ _ domain _ (unlift_TypUniv(annotated_prod_decl typed)) parameters instances _ left_exec eq_refl)].
   apply orec_returns_call_inv in continuation as [right [right_exec returned]].
   apply orec_returns_ret_inv in returned. subst result.
   destruct right as [right|];[discriminate|exfalso].
   refine(complete _ _ _ codomain _ (inversion_Prod_codom typed) _ _ _ _ eq_refl).
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local(inversion_Prod_codom typed))|exact parameters].
   + intros j hj. exact (nested_parameter_instance_lift _ _ _ _ _ (instances j hj)).
   + rw nested_trans_lifted_parameters. exact right_exec.
 - destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
   destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   cbn[trans] in returned. unfold declaration_uniform_nonproof in returned.
   destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
   apply orec_returns_call_inv in returned as [left [left_exec continuation]].
   destruct left as [left|];
     [|exfalso;exact(complete _ _ _ domain _ (unlift_TypUniv domain_typed) parameters instances _ left_exec eq_refl)].
   apply orec_returns_call_inv in continuation as [right [right_exec returned]].
   apply orec_returns_ret_inv in returned. subst result.
   destruct right as [right|];[discriminate|exfalso].
   refine(complete _ _ _ body _ body_typed _ _ _ _ eq_refl).
   + apply(nested_typed_parameters_weaken valid);[exact(typing_wf_local body_typed)|exact parameters].
   + intros j hj. exact (nested_parameter_instance_lift _ _ _ _ _ (instances j hj)).
   + rw nested_trans_lifted_parameters. exact right_exec.
 - pose proof(complete _ _ _ rest) as following. clear relevant.
   change(positivity_reduction Σ Γ t reduct)in reduced. clear rest.
   revert following T typed result execution.
   induction reduced as [t|t t1 t2 step reduced ih]; intros following T typed result execution.
   + exact(following _ typed parameters instances _ execution).
   + pose proof(direct_positivity_step_trans valid injectivity normalization view _ _ _ step _ typed) as reduct.
     pose proof(positivity_step_typing valid injectivity (comparison_neutral_injectivity comparison) normalization _ _ _ step _ typed).1 as typed_next.
     destruct(positivity_drop step).
     { revert result execution. rewrite <- reduct. intros result execution.
       exact(ih following _ typed_next _ execution). }
     destruct(declaration_uniform_node _ _ _ _ _ typed execution)as[->|[_ returned]];[discriminate|].
     rw(declaration_uniform_nonproof_reduct _ _ _ _ reduct)in returned.
     destruct(template_no_ind_occ _ _);[apply orec_returns_ret_inv in returned;now subst|].
     apply orec_returns_call_inv in returned as [next [next_exec returned]].
     apply orec_returns_ret_inv in returned. subst next.
     exact(ih following _ typed_next _ next_exec).
 - cbn[trans] in execution. destruct (PCUICConversionBoundary.inversion_tUp typed) as [typedA _].
   exact (complete _ _ _ inner _ typedA parameters instances _ execution). - cbn[trans] in execution.
   exact (complete _ _ _ inner _ (nested_typed_upA_body typed) parameters instances _ execution).
Qed.

Corollary declaration_uniform_abstraction_complete Γ ps t T result
 (certificate:declaration_uniform_certificate Σ owner u members nrec ps Γ t)
 (typed:typing Σ Γ t T)(parameters:All(fun p=>∑ U,typing Σ Γ p U)ps)
 (instances:forall j, j < members -> nested_parameter_instance (Σ:=Σ) (mkInd owner.(inductive_mind) j) u Γ ps)
 (execution:declaration_uniform_abstraction declarations run owner marker u members nrec
   (trans_local Γ)(map trans ps)(trans t) ↦ result):
 result<>None.
Proof.
 exact(declaration_uniform_complete ps Γ t certificate T typed parameters instances result
   (proj2(computational_pfix_graph_iff _ _ _)execution)).
Qed.
End Typed.

(** * TemplateDeclarationUniformityChecked *)

Import PCUICPrimitiveFree.
(** Typed readers reflect declaration checking into marker-independent
    uniformity certificates, including every mutual member. SProp proofs
    remain opaque. Reader contracts support pending arities as well as
    completed environments. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
Import PCUICWeakeningTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectInductiveCorrectness TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel TemplateNestedPositivityTypedChecker PartialFixpoint TemplateNestedPositivityReflection PCUICNestedPositivityAbstraction TemplateDirectPositivity PCUICNestedPositivitySpec.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICUniformParameters PCUICGuardSpecification PCUICTelescopeWf PCUICComparisonPositivity PCUICLiftSubst.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateUniformityPrimitives TemplateDeclarationUniformity TemplateStaged TemplateNestedPositivityReflection TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma declaration_uniform_checked_setup (Σ:global_env) declarations kn md raw i body cd
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations)
 (block:trans_minductive_body kn md=Some raw):
 declaration_uniform_constructor declarations (nested_positivity_environment_of Σ) kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) =
 if Nat.leb md.(ind_npars_rec) md.(ind_npars) then
 let staged:=stage_arities declarations kn (trans_mutual_signature md) in
 p_bind (declaration_uniform_abstraction (staged_completed_view staged)
   (nested_staged_reader staged (template_universes (arities_env (Σ,md.(ind_universes)) kn md)))
   (mkInd kn i) (mkInd kn i) (abstract_ind_instance md) #|md.(ind_bodies)| md.(ind_npars_rec)
   (trans_local (smash_context [] md.(ind_params)))
   (map Ast.tRel (firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars)))))
   (trans (uniform_constructor_source kn md i body cd)))
   (fun result=>p_ret(match result with Some _=>true|None=>false end))
 else p_ret false.
Proof.
 destruct(nested_translated_block_data _ _ _ block)as[params[instance count]].
 destruct(declaration_uniform_translated_metadata _ _ _ block)as[recursive_count members].
 assert(universes:raw.(Ast.Env.ind_universes)=md.(ind_universes)).
 { unfold trans_minductive_body in block. destruct(map_option_out _);cbn in block;
   inversion block;reflexivity. }
 unfold declaration_uniform_constructor.
 rw (completed_mutual_signature_trans _ _ _ block) recursive_count count params instance members universes
   nested_typed_parameter_context_trans firstn_map
   (declaration_uniform_source_trans kn md i body cd raw block).
 rw (staged_quot_names_translated _ _ (stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix)).
 reflexivity.
Qed.

Section CheckedConstructors.
Context {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}{gcc:GuardCheckerCorrect}
 (Σ:global_env) declarations kn md raw
 (prefix:trans_global_decls Σ.(PCUICEnvironment.declarations)=Some declarations)
 (block:trans_minductive_body kn md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars)).
Let stagedΣ := arities_env (Σ,md.(ind_universes)) kn md.
Context (formed:wf stagedΣ){hretroW:RetroknowledgeWellformed stagedΣ}
 (injectivity:DeepTypeCtorInjStatement stagedΣ)(normalization:TypingCertificates.DeepNormalizationIn stagedΣ)
 (comparison:DeclarativeComparisonInjectivity stagedΣ).
Let staged := stage_arities declarations kn (trans_mutual_signature md).
Let translated := stage_arities_translation (Σ,md.(ind_universes)) declarations kn md prefix.
Let run := nested_staged_reader staged (template_universes stagedΣ).
Let reader := declaration_staged_reader formed injectivity normalization comparison staged translated.
Let view := template_environment_positivity_view (staged_environment_view formed staged translated).
Let variables := firstn md.(ind_npars_rec) (List.rev (seq 0 md.(ind_npars))).

(** Every member of the staged block receives the formal parameter
    instance, which the lift-aware parameter comparison needs. *)
Lemma declaration_checked_member_instances
 (local:wf_local stagedΣ (smash_context [] md.(ind_params))) :
 forall j, j < #|md.(ind_bodies)| ->
 nested_parameter_instance (Σ:=stagedΣ) (mkInd kn j) (abstract_ind_instance md)
   (smash_context [] md.(ind_params)) (map tRel variables).
Proof.
 intros j hj. destruct (nth_error md.(ind_bodies) j) as [b|] eqn:e;
   [|apply nth_error_None in e; lia].
 assert(declared:declared_inductive stagedΣ.1 (mkInd kn j) (arities_decl md) (arities_body b)).
 { split; [left; reflexivity|cbn; rw nth_error_map e; reflexivity]. }
 exact(TemplateNestedPositivitySoundness.nested_formal_parameter_instance_at (Σ:=stagedΣ) formed
   (arities_decl md) (mkInd kn j) (arities_body b) md.(ind_npars_rec) declared count local).
Qed.

Lemma declaration_checked_constructor_sound i body cd levels
 (checked:on_constructor (lift_typing typing) (Σ,md.(ind_universes)) kn md i body body.(ind_indices) cd levels)
 (execution:declaration_uniform_constructor declarations (nested_positivity_environment_of Σ) kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ true):
 ∥constructor_uniform (convSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type)∥.
Proof.
 rw (declaration_uniform_checked_setup Σ declarations kn md raw i body cd prefix block) in execution.
 destruct(Nat.leb md.(ind_npars_rec) md.(ind_npars));
   [|apply uniform_return_observation in execution;discriminate].
 apply uniform_bind_observation in execution as [[output|][computed returned]];
   [|apply uniform_return_observation in returned;discriminate].
 destruct(declaration_uniform_source_typed _ _ _ _ _ _ _ formed checked)as[T typed].
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local typed))as parameters.
 rw smash_context_length /= count in parameters.
 destruct(declaration_uniform_execution_reflect formed injectivity normalization comparison view run reader
   (mkInd kn i)(mkInd kn i)(abstract_ind_instance md)#|md.(ind_bodies)|md.(ind_npars_rec)
   _ variables _ T output typed
   (declaration_checked_member_instances (typing_wf_local typed)) computed)as[certificate].
 apply sq. exists (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort)(cstr_concl kn md i cd)),
   (it_sort_of_prod cd.(cstr_args) body.(ind_sort)). split.
 - constructor. exact(cstr_eq checked).
 - unfold constructor_uniform_source.
   rw (nested_constructor_formal_parameters _ _ _ count). exact certificate.
Qed.

Lemma declaration_checked_constructor_total i body cd levels
 (checked:on_constructor (lift_typing typing) (Σ,md.(ind_universes)) kn md i body body.(ind_indices) cd levels):
 exists answer,declaration_uniform_constructor declarations (nested_positivity_environment_of Σ) kn raw i
   (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) cd) ↦ answer.
Proof.
 rw (declaration_uniform_checked_setup Σ declarations kn md raw i body cd prefix block).
 destruct(Nat.leb md.(ind_npars_rec) md.(ind_npars));[|exists false;apply hasdef_ret].
 destruct(declaration_uniform_source_typed _ _ _ _ _ _ _ formed checked)as[T typed].
 pose proof(nested_formal_prefix_typed _ md.(ind_npars_rec)(typing_wf_local typed))as parameters.
 rw smash_context_length /= count in parameters.
 destruct(declaration_uniform_total formed injectivity normalization comparison view run reader
   (mkInd kn i)(mkInd kn i)(abstract_ind_instance md)#|md.(ind_bodies)|md.(ind_npars_rec)
   _ _ T (map tRel variables) typed parameters
   (declaration_checked_member_instances (typing_wf_local typed)))as[result computed].
 exists(match result with Some _=>true|None=>false end).
 eapply hasdef_bind;[|apply hasdef_ret].
 rw map_map in computed. exact computed.
Qed.

Lemma declaration_checked_block_sound
 (checked:on_inductive (lift_typing typing) (Σ,md.(ind_universes)) kn md)
 (execution:declaration_uniform_block declarations (nested_positivity_environment_of Σ) kn raw ↦ true):
 forall i body,nth_error md.(ind_bodies) i=Some body ->
 forall cd,In cd body.(ind_ctors) ->
 ∥constructor_uniform (convSpec0 typing) (Σ,md.(ind_universes)) kn md cd.(cstr_type)∥.
Proof.
 unfold declaration_uniform_block in execution.
 destruct(Nat.leb _ _);[|apply uniform_return_observation in execution;discriminate].
 intros i body member cd present.
 destruct(All2_nth_error_Some i body (declaration_uniform_translated_bodies _ _ _ block) member)
   as[rawbody[rawmember related]].
 pose proof(declaration_uniform_bodies_observed _ _ _ _ _ _ execution i rawbody rawmember)as body_run.
 cbn in body_run.
 rw(declaration_uniform_translated_constructors _ _ _ _ _ _ related)in body_run.
 pose proof(declaration_uniform_constructors_observations _ _ _ _ _ _ body_run
   _ (in_map _ _ _ present))as constructor_run.
 pose proof(Alli_nth_error _ _ _ _ _ _ (onInductives checked) member)as typed_body.
 cbn in typed_body.
 destruct(All2_In _ _ _ cd present (onConstructors typed_body))as[[levels constructor]].
 exact(declaration_checked_constructor_sound _ _ _ _ constructor constructor_run).
Qed.

Lemma declaration_checked_block_total
 (checked:on_inductive (lift_typing typing) (Σ,md.(ind_universes)) kn md):
 exists answer,declaration_uniform_block declarations (nested_positivity_environment_of Σ) kn raw ↦ answer.
Proof.
 unfold declaration_uniform_block.
 destruct(Nat.leb _ _);[|exists false;apply hasdef_ret].
 apply declaration_uniform_bodies_total.
 intros i rawbody member rawcd present.
 destruct(All2_nth_error_Some_r i rawbody (declaration_uniform_translated_bodies _ _ _ block) member)
   as[body[bodymember related]].
 rw(declaration_uniform_translated_constructors _ _ _ _ _ _ related)in present.
 apply in_map_iff in present as[cd[<- present]].
 pose proof(Alli_nth_error _ _ _ _ _ _ (onInductives checked) bodymember)as typed_body.
 cbn in typed_body|-*.
 destruct(All2_In _ _ _ cd present (onConstructors typed_body))as[[levels constructor]].
 exact(declaration_checked_constructor_total _ _ _ _ constructor).
Qed.
End CheckedConstructors.
