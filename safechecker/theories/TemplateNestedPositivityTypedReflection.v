From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICWfUniverses.
(* Distributed under the terms of the MIT license. *)
(** Typed readers reflect the preferred abstraction and fallback search into
    annotated PCUIC judgments, with restoration preserving typing/conversion.
    Well-typed SProp proofs take the opaque branch under the existing kernel
    contract. No proof-head accessibility premise is used. Reflection targets
    the comparison abstraction used by production constructor positivity. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary
 PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts
 TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectKernelEnvironment TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel
 TemplateNestedPositivityTypedUniform TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedCandidates PartialFixpointGraph TemplateNestedPositivityAbstractionReflection
 PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityTypedAbstraction TemplateDirectPositivityReflection TemplateDirectPositivityReduction
 PCUICPositivityTypedReduction TemplateConversionAgreements.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(hInj:Property1 Σ)(hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let run:=template_split_run declarations(template_universes Σ).
Lemma nested_sprop_same (r s:sort) (same:Sort.is_sprop r=Sort.is_sprop s): r=sSProp <-> s=sSProp.
Proof. destruct r,s;cbn in *;split;intro e;first[reflexivity|discriminate]. Qed.
(** Note 72: a raise keeps the proof status of its ends. *)
Lemma nested_raise_sprop Γ X T (raised:PCUICArityRaise.Raise Σ Γ X T):
 forall s s':sort,typing Σ Γ X(tSort s)->typing Σ Γ T(tSort s')->Sort.is_sprop s=Sort.is_sprop s'.
Proof.
 induction raised as[Γ X T c|Γ X T a b c c' w l|Γ X T na sD sX D X' na' sD' sA D' A' c cd c' r IH];
   intros s s' hX hT.
 - exact(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c hX hT)).
 - destruct(PCUICArityRaise.chain_target_sorted_any wfΣ c s hX)as[s1 h1].
   destruct(PCUICArityRaise.chain_target_sorted_any wfΣ(PCUICConversionChain.chain_sym c')s' hT)as[s2 h2].
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c hX h1)).
   rw -(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c' h2 hT)).
   pose proof(PCUICConversionBoundary.conv_boundary_Sort_wf h1)as wa.
   pose proof(PCUICConversionBoundary.conv_boundary_Sort_wf h2)as wb.
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICFixArgumentRelevance.sort_relevance_unique wfΣ hInj hNorm h1(type_Sort _ _ _(typing_wf_local h1)wa))).
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICFixArgumentRelevance.sort_relevance_unique wfΣ hInj hNorm h2(type_Sort _ _ _(typing_wf_local h2)wb))).
   now destruct a,b.
 - destruct(PCUICArityRaise.chain_target_sorted_any wfΣ c s hX)as[p hP].
   destruct(PCUICArityRaise.chain_target_sorted_any wfΣ(PCUICConversionChain.chain_sym c')s' hT)as[q hQ].
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c hX hP)).
   rw -(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj c' hQ hT)).
   rw(TemplateConversionAgreements.TemplateConversionPositive.template_product_relevance wfΣ hInj hNorm hP)(TemplateConversionAgreements.TemplateConversionPositive.template_product_relevance wfΣ hInj hNorm hQ).
   pose proof(inversion_Prod_codom hQ)as codA.
   pose proof(typing_wf_local codA)as hw.
   pose proof(weakening Σ Γ [vass na' sD' D'] _ _ wfΣ hw hP)as hl. cbn[lift] in hl.
   pose proof(inversion_Prod_codom hl)as codl.
   pose proof(PCUICNormalSound.chain_weakening_0 wfΣ(Γ':=[vass na' sD' D'])hw cd)as cdl.
   pose proof(PCUICChainCollapse.chain_retype wfΣ cdl(type_Rel Σ _ 0(vass na' sD' D')hw eq_refl))as rel0.
   pose proof(PCUICSubstitution.substitution0 codl rel0)as codX.
   rewrite PCUICArityRaise.rel0_lift_subst in codX. cbn in codX.
   exact(IH _ _ codX codA).
Qed.
Lemma nested_source_sort_total Γ t T(typed:typing Σ Γ t T):
 ∥∑ A s r,typing Σ Γ t A * typing Σ Γ A(tSort s) *
 (nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some r) * (Sort.is_sprop r=Sort.is_sprop s)∥.
Proof.
 destruct(template_split_reader_total wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated _ _ _ typed)
   as[t'[X[[[_ inferred]raised]read]]].
 destruct(annotated_typing_boundary(wfΣ:=wfΣ)inferred)as[k sortedX].
 destruct(template_split_sort_total wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated sortedX)
   as[X'[r[[[_ sortedX']below]readX]]].
 destruct(annotated_typing_boundary(wfΣ:=wfΣ)typed)as[s sortedT].
 apply sq. exists T,s,r. split;[split;[split;assumption|]|].
 - unfold nested_source_sort_with. eapply hasdef_bind.
   + exact(template_split_graph_value _ _ _ _ read).
   + exact(template_split_graph_value _ _ _ _ readX).
 - rw -(nested_raise_sprop _ _ _ raised _ _ sortedX sortedT).
   exact(TemplateConversionAgreements.TemplateConversionPositive.template_is_sprop_relevance _ _(leq_relevance_eq below)).
Qed.
Lemma nested_source_sort_reflect Γ t T s(typed:typing Σ Γ t T)
 (classified:nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some s):
 ∥∑ A s',typing Σ Γ t A * typing Σ Γ A(tSort s') * (Sort.is_sprop s=Sort.is_sprop s')∥.
Proof.
 destruct(nested_source_sort_total Γ t T typed)as[[A[s'[r[[[inferred sorted]execution]same]]]]].
 pose proof(nested_partial_result_unique _ _ _ execution classified)as e.
 injection e as e. subst r. apply sq. exists A,s'. split;[split|];assumption.
Qed.
Lemma nested_source_nonproof_reflect Γ t T s(typed:typing Σ Γ t T)
 (classified:nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some s)(nonproof:s<>sSProp):
 ∥nested_typed_nonproof Σ Γ t∥.
Proof.
 destruct(nested_source_sort_reflect Γ t T s typed classified)as[[A[s'[[inferred sorted]same]]]].
 apply sq. exists A,s'. split;[split;assumption|].
 intro e. apply nonproof. exact(proj2(nested_sprop_same _ _ same) e).
Qed.
Lemma nested_source_proof_classified Γ t P(typed:typing Σ Γ t P)
 (sorted:typing Σ Γ P(tSort sSProp)):
 nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some sSProp.
Proof.
 destruct(nested_source_sort_total Γ t P typed)as[[A[s0[s[[[inferred sortedA]computed]agree]]]]].
 assert(same:s=sSProp).
 { destruct(eqb_specT s sSProp)as[same|different];[exact same|].
   assert(witness:nested_typed_nonproof Σ Γ t).
   { exists A,s0. split;[split;assumption|]. intro e. exact(different(proj2(nested_sprop_same _ _ agree) e)). }
   exfalso. exact(nested_typed_nonproof_excludes_proof wfΣ hInj hNorm Γ t P witness typed sorted). }
 now subst s.
Qed.
Lemma nested_typed_uniform_reflect Γ args parameters
 (typing_uniform:nested_uniform_typed Σ Γ args parameters)
 (execution:nested_typed_uniform_with run(trans_local Γ)(map trans args)(map trans parameters) ↦ Some true):
 ∥nested_typed_uniform_parameters Σ Γ args parameters∥.
Proof.
 destruct(nested_typed_uniform_total wfΣ
   (completed_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison declarations translated)
   Γ args parameters typing_uniform)as[answer[computed correct]].
 pose proof(nested_partial_result_unique _ _ _ computed execution)as same.
 injection same as same. subst answer. destruct(proj1 correct eq_refl)as[converted].
 apply sq. eapply All2_impl;[exact converted|]. intros a b[A[typed same]]. exists A. exact same.
Qed.
Lemma nested_typed_parameters_weaken Γ na s A parameters
 (local:wf_local Σ(vass na s A::Γ))
 (typed:All(fun t=>∑ T,typing Σ Γ t T)parameters):
 All(fun t=>∑ T,typing Σ(vass na s A::Γ)t T)(map(lift 1 0)parameters).
Proof.
 apply All_map. eapply All_impl;[exact typed|]. intros t[T checked].
 exists(lift0 1 T). exact(weakening Σ Γ [vass na s A] t T wfΣ local checked).
Qed.

Lemma nested_formal_variables_typed Γ variables(local:wf_local Σ Γ)
 (bounded:forall index,In index variables->index<#|Γ|):
 All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables).
Proof.
 induction variables as[|index variables ih];cbn;[constructor|]. constructor.
 - destruct(nth_error Γ index)as[decl|]eqn:lookup.
   + eexists. eapply type_Rel;[exact local|exact lookup].
   + apply nth_error_None in lookup. pose proof(bounded index(or_introl eq_refl)). lia.
 - apply ih. intros i member. apply bounded. now right.
Qed.
Lemma nested_formal_prefix_typed Γ count(local:wf_local Σ Γ):
 All(fun a=>∑ A,typing Σ Γ a A)(map tRel(firstn count(List.rev(seq 0 #|Γ|)))).
Proof.
 apply nested_formal_variables_typed;[exact local|]. intros i member.
 assert(whole:In i(List.rev(seq 0 #|Γ|))).
 { rw -(firstn_skipn count(List.rev(seq 0 #|Γ|))). apply in_or_app. now left. }
 pose proof((proj2(in_rev (seq 0 #|Γ|)i))whole)as indexed.
 apply in_seq in indexed. lia.
Qed.
(** Note 71: an occurrence of the owner and the parameter instance give
    the typing the uniformity walk needs. *)
Lemma nested_parameter_instance_uniform_typed owner u Γ nrec inputs parameters T
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ parameters)
 (typed:typing Σ Γ (tInd owner u inputs) T):
 nested_uniform_typed Σ Γ (firstn nrec inputs) parameters.
Proof.
 destruct instance as (mdecl&idecl&Ξp&Ξr&extra&decl&split&inst).
 destruct(PCUICNestedPositivityMarkerRestoration.nested_ind_typing_inversion _ _ _ _ _ typed)as(mdecl'&idecl'&decl'&cons&targs).
 assert(same_decl:mdecl'=mdecl /\ idecl'=idecl).
 { pose proof decl as hd1. pose proof decl' as hd2.
   unshelve eapply declared_inductive_to_gen in hd1; tea.
   unshelve eapply declared_inductive_to_gen in hd2; tea.
   exact (PCUICGlobalEnv.declared_inductive_inj hd1 hd2). }
 destruct same_decl;subst mdecl' idecl'.
 pose proof(typing_wf_local typed)as base.
 specialize(inst [] base). cbn in inst. rw (map_ext _ id) in inst;[intro t;apply PCUICLiftSubst.lift0_id|]. rw map_id in inst.
 destruct(PCUICConversionBoundary.conv_boundary_ind_telescope (Σ:=Σ) (Γ:=Γ) base decl cons)as[tele _].
 assert(prefix:wf_local Σ (Γ ,,, List.rev Ξp)).
 { rw -(List.rev_involutive (ind_telescope mdecl idecl u)) split List.rev_app_distr in tele.
   rw /app_context -app_assoc in tele. exact (All_local_env_app_inv tele).1. }
 rw split -(firstn_skipn nrec inputs) in targs.
 exact(nested_uniform_typed_of_prefixes wfΣ Γ Ξp Ξr _ _ _ extra prefix targs inst).
Qed.

(** Erasure drops lifts: an abstraction of the lift core of a typed
    non-proof source abstracts the source itself, one [tanc_up] per lift. *)
Lemma nested_typed_peel_lifts owner marker u nrec parameters Γ R : forall t T,
 typing Σ Γ t T -> nested_typed_nonproof Σ Γ t ->
 (forall U, typing Σ Γ (source_surface_core t) U -> nested_typed_nonproof Σ Γ (source_surface_core t) ->
   ∥ ∑ result, typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ (source_surface_core t) result *
     (trans result = R) ∥) ->
 ∥ ∑ result, typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ t result *
   (trans result = R) ∥.
Proof.
 intro t. induction t; intros T typed nonproof core; try exact (core T typed nonproof).
 match goal with |- ∥ ∑ _, typed_abstract_nested_constructor _ _ _ _ _ _ _ (tUp ?a ?b ?c) _ * _ ∥ =>
   rename a into u0, b into u1, c into t end.
 match goal with IH: forall T, typing _ _ t T -> _ |- _ => rename IH into IHt end.
 cbn [source_surface_core] in core.
 destruct (PCUICConversionBoundary.inversion_tUp typed) as [typedA _].
 assert (nonproofA : nested_typed_nonproof Σ Γ t).
 { exists (tSort u0), (Sort.super u0). split; [split; [exact typedA|]|].
   - apply type_Sort; [exact (typing_wf_local typedA)|exact (typing_wf_sort wfΣ typedA)].
   - destruct u0; cbn; discriminate. }
 destruct (IHt _ typedA nonproofA core) as [[result [abstracted erased]]].
 apply sq. exists (tUp u0 u1 result). split; [now apply tanc_up|exact erased].
Qed.

Let view:=template_environment_positivity_view(template_completed_environment_view wfΣ declarations translated).
Context(owner marker:inductive)(u:Instance.t)(nrec:nat).
Theorem nested_typed_raw_abstraction_reflect : forall rawΓ parameters source output,
 nested_typed_raw_abstraction declarations run owner marker u nrec rawΓ parameters source output ->
 forall variables, parameters = map Ast.tRel variables ->
 forall Γ t T, typing Σ Γ t T -> trans t = source -> rawΓ=trans_local Γ ->
 All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables) ->
 nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables) ->
 ∥ ∑ result, typed_abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ t result *
       (trans result = output) ∥.
Proof.
 fix reflect 5. intros rawΓ parameters source output abstracted.
 destruct abstracted as
 [rawΓ parameters raw s classified absent
 |rawΓ parameters raw args s classified nonproof decomposed uniform absent
 |rawΓ parameters raw ind v args output s classified nonproof decomposed different fields
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters raw next output s classified nonproof step rest];
 intros variables formal Γ original T typed erased ctx params instance;subst rawΓ.
 - apply sq. exists original. split; [apply tanc_closed|exact erased].
   rw -no_ind_occ_trans erased. exact absent.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm typed decomposed)
     as [inputs [shape arguments]]. subst args parameters.
   apply (nested_typed_peel_lifts _ _ _ _ _ Γ _ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   rw firstn_map in uniform.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert(uniform':nested_typed_uniform_with run(trans_local Γ)(map trans(firstn nrec inputs))
     (map trans(map tRel variables)) ↦ Some true).
   { rw map_map. exact uniform. }
   destruct(nested_typed_uniform_reflect Γ _ _
     (nested_parameter_instance_uniform_typed _ _ Γ nrec inputs _ T instance typed) uniform')as[conversions].
   pose proof (All_map_inv _ _ _ (forallb_All _ _ absent)) as free.
   apply sq. exists (tInd marker u (skipn nrec inputs)). split.
   + apply tanc_recursive; [exact notproof|exact conversions|].
     eapply All_impl; [exact free|]. intros t absent_t. constructor.
     rw -no_ind_occ_trans. exact absent_t.
   + cbn [trans]. rw skipn_map. reflexivity.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj hNorm typed decomposed)
     as [inputs [shape arguments]].
   apply (nested_typed_peel_lifts _ _ _ _ _ Γ _ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (converted : ∥ ∑ outputs,
       All2 (typed_abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ) inputs outputs *
       (map trans outputs = output) ∥).
   { clear typed erased decomposed classified nonproof notproof shape.
     revert inputs typed_inputs arguments.
     revert args output fields. fix list_reflect 3.
     intros args output fields. destruct fields as [|a b args output first remaining].
     - intros [|t inputs] checked equal; [|discriminate].
       apply sq. exists []. split; [constructor|reflexivity].
     - intros [|t inputs] checked equal; [discriminate|].
       cbn in equal. injection equal as head tail.
       destruct (nested_all_uncons checked) as [[U typed_t] premises].
       destruct (reflect _ _ _ _ first variables formal Γ t U typed_t head eq_refl params instance)
         as [[result [abstracted_result erased_result]]].
       destruct (list_reflect _ _ remaining inputs premises tail)
         as [[results [abstracted_results erased_results]]].
       apply sq. exists (result :: results). split.
       + constructor; assumption.
       + cbn. rw erased_result. now rw erased_results. }
   destruct converted as [[outputs [abstracted_outputs erased_outputs]]].
   apply sq. exists (tInd ind v outputs). split.
   + eapply tanc_inductive; eassumption.
   + cbn [trans]. now rw erased_outputs.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A0 [B0 [[shape left] right]]]]].
   apply (nested_typed_peel_lifts _ _ _ _ _ Γ _ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv (annotated_prod_decl typed)) left eq_refl params instance) as [[A1 [abstractA erasedA]]].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ B0 _
     (inversion_Prod_codom typed) right ltac:(change(TemplateBasicAst.mkdecl na None A::trans_local Γ=
       TemplateBasicAst.mkdecl na None(trans A0)::trans_local Γ);now rw left)
     ltac:(rw -nested_lift_variables;apply nested_typed_parameters_weaken;
       [exact(typing_wf_local(inversion_Prod_codom typed))|exact params])
     ltac:(rw -nested_lift_variables;exact(nested_parameter_instance_lift _ _ _ _ _ instance))) as [[B1 [abstractB erasedB]]].
   apply sq. exists (tProd na sa sb A1 B1). split.
   + apply tanc_product; [exact notproof|exact abstractA|]. now rw nested_lift_variables.
   + cbn [trans]. rw erasedA. now rw erasedB.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   destruct (nested_trans_lambda_inv (source_surface_core original) _ _ _ (source_surface_core_not_lift original)
       (eq_trans (template_trans_source_surface_core original) erased))
     as [sa [sb [A0 [B0 [b0 [[shape left] right]]]]]].
   apply (nested_typed_peel_lifts _ _ _ _ _ Γ _ original T typed notproof).
   rw shape. clear typed notproof. intros T' typed notproof. clear T. rename T' into T.
   destruct (nested_lambda_inputs typed) as [domain_typed body_typed].
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv domain_typed) left eq_refl params instance) as [[A1 [abstractA erasedA]]].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ b0 _ body_typed right
     ltac:(change(TemplateBasicAst.mkdecl na None A::trans_local Γ=
       TemplateBasicAst.mkdecl na None(trans A0)::trans_local Γ);now rw left)
     ltac:(rw -nested_lift_variables;apply nested_typed_parameters_weaken;
       [exact(typing_wf_local body_typed)|exact params])
     ltac:(rw -nested_lift_variables;exact(nested_parameter_instance_lift _ _ _ _ _ instance)))
     as [[b1 [abstractB erasedB]]].
   apply sq. exists (tLambda na sa sb A1 B0 b1). split.
   + apply tanc_lambda; [exact notproof|exact abstractA|]. now rw nested_lift_variables.
   + cbn [trans]. rw erasedA. now rw erasedB.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   apply (nested_typed_peel_lifts _ _ _ _ _ Γ _ original T typed notproof).
   intros U typed_core notproof_core.
   destruct (direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ typed_core
     (typed_root_unlifted wfΣ hInj hNorm typed_core (source_surface_core_not_lift original))
     ltac:(now rw template_trans_source_surface_core erased)) as [[next_term [reduced next_erased]]].
   destruct (reflect _ _ _ _ rest variables formal Γ next_term U
     (positivity_step_typing wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm _ _ _ reduced _ typed_core).1 next_erased eq_refl params instance)
     as [[result [abstract_result result_erased]]].
   apply sq. exists result. split; [|exact result_erased].
   eapply tanc_reduction; [exact notproof_core|eapply pos_red_step; [exact reduced|apply pos_red_refl]|exact abstract_result].
Qed.

Theorem nested_typed_abstraction_execution_reflect Γ t T variables output
 (typed:typing Σ Γ t T)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t) ↦ Some output):
 ∥∑ result,typed_abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ t result *
   (trans result=output)∥.
Proof.
 destruct(nested_typed_abstraction_sound declarations run owner marker u nrec _ _ _ _ execution)as[abstracted].
 exact(nested_typed_raw_abstraction_reflect _ _ _ _ abstracted variables eq_refl Γ t T typed eq_refl eq_refl params instance).
Qed.
Theorem nested_typed_abstraction_execution_common Γ t T variables output
 (typed:typing Σ Γ t T)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t) ↦ Some output):
 ∥∑ result,comparison_abstract_nested_constructor(cumulSpec0 typing)
   Σ owner marker u nrec(map tRel variables)Γ t result * (trans result=output)∥.
Proof.
 destruct(nested_typed_abstraction_execution_reflect Γ t T variables output typed params instance execution)
   as[[result[abstracted erased]]].
 apply sq. exists result. split;[eapply nested_typed_abstraction_to_common;exact abstracted|exact erased].
Qed.
Theorem nested_typed_abstraction_execution_restored Γ t T variables output
 (typed:typing Σ Γ t T)(fresh:lookup_env Σ marker.(inductive_mind)=None)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t) ↦ Some output):
 ∥∑ result,(trans result=output) *
   typing Σ Γ(nested_restore_marker marker owner(map tRel variables)result)T *
   cumulSpec0 typing Σ Γ Conv t(nested_restore_marker marker owner(map tRel variables)result)T∥.
Proof.
 destruct(nested_typed_abstraction_execution_reflect Γ t T variables output typed params instance execution)
   as[[result[abstracted erased]]].
 pose proof(nested_fresh_typed_abstraction_restoration wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm owner marker u nrec (map tRel variables) Γ t result T fresh abstracted typed)as converted.
 apply sq. exists result. split;[split;[exact erased|]|exact converted].
 exact(cumul_typing wfΣ _ _ _ _ _ converted).2.
Qed.
Theorem nested_typed_candidate_search_reflect {Q R}(worker:forall q:Q,orec Q R(R q))
 Γ t T variables(check:Ast.term->orec Q R bool)
 (typed:typing Σ Γ t T)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel variables))
 (execution:orec_returns worker(nested_typed_candidate_preferred declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t)check)true):
 ∥∑ result,typed_abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ t result *
   orec_returns worker(check(trans result))true∥.
Proof.
 destruct(nested_typed_candidate_preferred_sound worker declarations run owner marker u nrec _ _ _ check execution)
   as[[output[abstracted accepted]]].
 destruct(nested_typed_raw_abstraction_reflect _ _ _ _ abstracted variables eq_refl Γ t T typed eq_refl eq_refl params instance)
   as[[result[witness erased]]].
 apply sq. exists result. split;[exact witness|now rw erased].
Qed.
Theorem nested_typed_formal_abstraction_restored Γ t T output
 (typed:typing Σ Γ t T)(fresh:lookup_env Σ marker.(inductive_mind)=None)
 (instance:nested_parameter_instance (Σ:=Σ) owner u Γ (map tRel(firstn nrec(List.rev(seq 0 #|Γ|)))))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel(firstn nrec(List.rev(seq 0 #|Γ|))))(trans t) ↦ Some output):
 ∥∑ result,(trans result=output) *
   typing Σ Γ(nested_restore_marker marker owner(map tRel(firstn nrec(List.rev(seq 0 #|Γ|))))result)T *
   cumulSpec0 typing Σ Γ Conv t(nested_restore_marker marker owner(map tRel(firstn nrec(List.rev(seq 0 #|Γ|))))result)T∥.
Proof.
 eapply nested_typed_abstraction_execution_restored;[exact typed|exact fresh| |exact instance|exact execution].
 exact(nested_formal_prefix_typed Γ nrec(typing_wf_local typed)).
Qed.
Theorem nested_typed_proof_abstraction_total Γ t P parameters
 (typed:typing Σ Γ t P)(sorted:typing Σ Γ P(tSort sSProp)):
 nested_typed_abstraction declarations run owner marker u nrec(trans_local Γ)parameters(trans t) ↦
   (if template_no_ind_occ owner.(inductive_mind)(trans t)then Some(trans t)else None).
Proof.
 apply nested_typed_abstraction_proof_leaf.
 exact(nested_source_proof_classified Γ t P typed sorted).
Qed.
End Reflection.



Section Kernel.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
(** Every well-typed SProp proof takes the opaque branch. Only inference and
    normalization of its assigned type are needed; the proof may have no
    selected-head accessibility witness. *)
Theorem nested_kernel_proof_abstraction_total owner marker u nrec Γ t P parameters
 (typed:typing Σ Γ t P)(sorted:typing Σ Γ P(tSort sSProp)):
 nested_typed_abstraction declarations(template_split_run declarations(template_universes Σ))
   owner marker u nrec(trans_local Γ)parameters(trans t) ↦
   (if template_no_ind_occ owner.(inductive_mind)(trans t)then Some(trans t)else None).
Proof.
 destruct(kernel_injectivity assumptions Σ valid)as[injectivity].
 destruct(kernel_normalization assumptions Σ valid)as[normalization].
 destruct(kernel_comparison assumptions Σ valid)as[comparison].
 exact(nested_typed_proof_abstraction_total valid injectivity normalization comparison translated
   owner marker u nrec Γ t P parameters typed sorted).
Qed.
End Kernel.
