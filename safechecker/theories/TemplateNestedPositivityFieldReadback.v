(* Distributed under the terms of the MIT license. *)
(** Readback and local invariants for symbolic positivity fields. Original
    abstraction uses checked source typing; closure, telescope shape and
    saturation handle the resulting fields without typing marker heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosed PCUICCaseInstantiation PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity TemplateNestedPositivityAbstraction
 TemplateNestedPositivityInstantiation TemplateNestedPositivityAbstractionReflection TemplateNestedPositivityDeclared
 TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations
 PCUICNestedPositivitySaturation PCUICNestedPositivitySymbolicSignature PCUICNestedPositivityConstructorShape
 PCUICNestedPositivitySourceTyping.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Lemma nested_trans_let_inv t na b A B :
 match t with tUp _ _ _ => False | _ => True end -> trans t=Ast.tLetIn na b A B ->
 ∑ sa value domain body cache, (t=tLetIn na sa value domain body cache) *
   (trans value=b) * (trans domain=A) * (trans body=B).
Proof.
 destruct t; cbn[trans]; intros root; try discriminate; try contradiction.
 - intros [= names values domains bodies]. subst. repeat eexists; reflexivity.
 - cbn[Ast.mkApps]. destruct(trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.
Lemma nested_telescope_conclusion_readback head t ind u args :
 nested_constructor_telescope head t ->
 AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args) ->
 ∑ actual, (t=tInd ind u actual) * (map trans actual=args).
Proof.
 intros shape erased. destruct shape; cbn[trans] in erased;
  try discriminate erased.
 rw (AstUtils.decompose_app_mkApps (Ast.tInd head u0) (map trans args0) eq_refl) in erased.
 injection erased as <- <- <-. exists args0; split; reflexivity.
Qed.
Lemma nested_field_absent kn Γ t : closedn #|Γ| t -> template_no_ind_occ kn (trans t) -> no_block_occ kn Γ t.
Proof. intros closed absent. unfold no_block_occ. apply andb_and; split; [exact closed|now rw no_ind_occ_trans in absent]. Qed.
Lemma nested_field_arguments_absent kn Γ args : forallb (closedn #|Γ|) args ->
 forallb (nested_template_absent kn #|Γ|) (map trans args) -> All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term)) args.
Proof.
 intros closed absent. apply forallb_All in closed, absent.
 apply All_map_inv in absent. pose proof(All_mix closed absent) as combined.
 eapply All_impl; [exact combined|]. intros t [ct nt]. unfold nested_template_absent in nt.
 apply andb_and in nt as [_ nt]. constructor. now apply nested_field_absent.
Qed.
Section Source.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (declarations:Ast.Env.global_declarations)
 (view:template_environment_view Σ declarations).
Lemma nested_original_abstraction_raw_reflect name md body cd raw marker nrec output T
 (translated:trans_minductive_body name md=Some raw)
 (count:context_assumptions md.(ind_params)=md.(ind_npars))
 (typed:typing Σ (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) T)
 (abstraction:nested_raw_abstraction declarations (mkInd name 0) marker (abstract_ind_instance md) nrec
   (firstn nrec (map Ast.tRel (List.rev(seq 0 raw.(Ast.Env.ind_npars)))))
   (nested_template_source (mkInd name 0) raw
     (trans_constructor_body name 1 #|md.(ind_params)| (abstract_ind_instance md) cd)) output) :
 ∥ ∑ result, abstract_nested_constructor Σ (mkInd name 0) marker (abstract_ind_instance md) nrec
   (firstn nrec (to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) result * (trans result=output) ∥.
Proof.
 destruct(nested_translated_block_data _ _ _ translated) as [_ [_ npars]].
 rw (nested_constructor_source_trans name md body cd raw translated) npars firstn_map in abstraction.
 rw (nested_constructor_formal_parameters _ _ _ count).
 eapply (nested_raw_abstraction_reflect wfΣ hInj hHeads hNorm view); try eassumption; reflexivity.
Qed.
Lemma nested_declared_signature_count signature (models:nested_signature_models Σ signature)
 ind container body (declared:declared_inductive Σ ind container body) :
 signature ind None=Some(ind_realargs body).
Proof.
 pose proof(models.1 ind container body Instance.empty declared) as count.
 unfold ind_telescope,app_context in count.
 rw context_assumptions_rev !context_assumptions_subst_instance context_assumptions_app in count.
 rw (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared).
 rw Nat.add_comm. exact count.
Qed.
Lemma nested_surface_core_closed k t : closedn k t -> closedn k (source_surface_core t).
Proof. induction t; cbn; auto. Qed.
Lemma nested_surface_core_saturated signature t :
 nested_head_saturated signature t -> nested_head_saturated signature (source_surface_core t).
Proof. induction t; cbn; auto. Qed.
Lemma nested_positive_argument_core kn md heads Γ t :
 nested_positive_argument Σ kn md heads Γ (source_surface_core t) -> nested_positive_argument Σ kn md heads Γ t.
Proof. induction t; cbn; auto. intro h. apply npa_up. auto. Qed.
Lemma comparison_positive_argument_core kn md heads Γ t :
 comparison_positive_argument (cumulSpec0 typing) Σ kn md heads Γ (source_surface_core t) -> comparison_positive_argument (cumulSpec0 typing) Σ kn md heads Γ t.
Proof. induction t; cbn; auto. intro h. apply cpa_up. auto. Qed.
End Source.

Lemma nested_raw_inductive_absence kn raw ind u args :
 AstUtils.decompose_app raw=(Ast.tInd ind u,args) ->
 template_no_ind_occ kn raw=(negb(eqb kn ind.(inductive_mind)) && forallb(template_no_ind_occ kn) args).
Proof.
 intro shape. destruct raw; cbn[AstUtils.decompose_app] in shape; try discriminate;
 inversion shape; subst; cbn; now rw ?andb_true_r.
Qed.
Lemma nested_active_head_closed kn Γ t ind u args :
 closedn #|Γ| t -> AstUtils.decompose_app(trans t)=(Ast.tInd ind u,args) ->
 ind.(inductive_mind)<>kn -> forallb(nested_template_absent kn #|Γ|) args -> no_block_occ kn Γ t.
Proof.
 intros closed shape different absent. apply nested_field_absent; [exact closed|].
 rw (nested_raw_inductive_absence _ _ _ _ _ shape). apply andb_and; split.
 - apply ReflectEq.neqb; congruence.
 - apply All_forallb. eapply All_impl; [now apply forallb_All|].
   intros arg ready. unfold nested_template_absent in ready. now apply andb_and in ready as [_ ready].
Qed.
Lemma nested_field_substitution_valid signature (Γ:context) na s b A body T :
 closedn #|Γ| (tLetIn na s b A body T) -> nested_head_saturated signature(tLetIn na s b A body T) ->
 closedn #|Γ| (subst10 b body) * nested_head_saturated signature(subst10 b body).
Proof.
 cbn[closedn nested_head_saturated]. intros closed saturated.
 apply andb_and in closed as [closed vt]. apply andb_and in closed as [closed vbody].
 apply andb_and in closed as [vb va].
 apply andb_and in saturated as [saturated sbody]. apply andb_and in saturated as [sb sa]. split.
 - apply closedn_subst0; cbn; [now rw vb|now rw Nat.add_1_r].
 - apply nested_head_saturated_subst; [exact sbody|cbn;now rw sb].
Qed.
