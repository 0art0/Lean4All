(* Distributed under the terms of the MIT license. *)
(** Acceptance and agreement of comparisons: matches, singletons, recursive blocks, neutrals.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionPositive] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateCheckCompleteness.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
Module TemplateConversionPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for direct comparison wrappers and application spines. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateCheckCompleteness.
Import PCUICFixArgumentRelevance.

(** A binder records the relevance of its domain's sort, so the sort the
    comparison of an argument is given decides proof irrelevance as the
    domain's own sort does. *)
Lemma template_relevance_sort_of (s : sort) :
 Sort.is_sprop (template_relevance_sort (relevance_of_sort s)) = Sort.is_sprop s.
Proof. now destruct s. Qed.

Lemma template_binder_relevance_sort {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ} {na : aname} {A s}
 (binder : lift_typing typing Σ Γ (j_vass_s na A s)) :
 Sort.is_sprop (template_relevance_sort na.(binder_relevance)) = Sort.is_sprop s.
Proof.
 destruct binder as [_ (s0 & _ & [[e relevant]])]. cbn in e. subst s0.
 rw -relevant. apply template_relevance_sort_of.
Qed.

Lemma template_is_sprop_relevance (s r : sort) :
 relevance_of_sort s = relevance_of_sort r -> Sort.is_sprop s = Sort.is_sprop r.
Proof. destruct s, r; cbn in *; first [reflexivity|discriminate|idtac]. all: intro same; discriminate same. Qed.

Lemma template_product_sort_relevance (sa sb : sort) :
 Sort.is_sprop (Sort.sort_of_product sa sb) = Sort.is_sprop sb.
Proof. destruct sa, sb; reflexivity. Qed.

(** A product is a proof exactly when its codomain is. *)
Lemma template_product_relevance {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ) {Γ na sa sb A B s}
 (sorted : typing Σ Γ (tProd na sa sb A B) (tSort s)) : Sort.is_sprop s = Sort.is_sprop sb.
Proof.
 pose proof (parts := inversion_tProd sorted).
 pose proof (principal := type_Prod Σ Γ na A B sa sb parts.1 parts.2).
 rw -(template_product_sort_relevance sa sb).
 exact (template_is_sprop_relevance _ _ (sort_relevance_unique wfΣ hInj hNorm sorted principal)).
Qed.

Import TemplateConversionSimulations.TemplateConversionReadiness.

End TemplateConversionPositive.

(** * [TemplateConversionAgreement] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonSteps.
Module TemplateConversionAgreement.

End TemplateConversionAgreement.

(** * [TemplateConversionCaseTelescope] *)
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
Module TemplateConversionCaseTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** The Template walk of an inductive node's arguments along the declared
    telescope, related to [conv_ctx_inst] in both directions. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICGlobalEnv.
Import PCUICSubstCongr.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionPositive PCUICConversionCongruence.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_inductive_telescope_trans kn md id rawmd rawid inst
  (block : trans_minductive_body kn md = Some rawmd)
  (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  template_inductive_telescope inst rawmd rawid = trans_local (List.rev (ind_telescope md id inst)).
Proof.
  unfold template_inductive_telescope, ind_telescope, trans_local.
  rw (template_translated_parameters _ _ _ block) (template_translated_indices _ _ _ _ _ _ body).
  rw map_rev. f_equal. change (map trans_decl ?x) with (trans_local x).
  rw trans_local_subst_instance. unfold app_context, trans_local. now rw map_app.
Qed.

Section TelescopeWalk.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.

Lemma prefix_head_relevance {Γ Δ tel} {na : aname} {sd T}
  (h : wf_local Σ (Γ ,,, Δ ,,, List.rev (vass na sd T :: tel))) :
  Sort.is_sprop (template_relevance_sort na.(binder_relevance)) = Sort.is_sprop sd.
Proof.
  cbn in h. rw /app_context -app_assoc in h.
  change (wf_local Σ (((Γ ,,, Δ) ,, vass na sd T) ,,, List.rev tel)) in h.
  exact (template_binder_relevance_sort (All_local_env_tip (All_local_env_app_inv h).1).2).
Qed.

End TelescopeWalk.
End TemplateConversionCaseTelescope.

(** * [TemplateConversionCasePositive] *)
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete.
From MetaRocq.PCUIC Require PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst PCUICEquality.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
Module TemplateConversionCasePositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for neutral case comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICUnivSubstitutionConv PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateCheckCompleteness PCUICConversionCongruence PCUICSafeConversionComplete TemplateConversionPositive TemplateConversionCaseTelescope.

Import PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst PCUICEquality.
Import PCUICContextConversionTyp.

Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Section CaseTypes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_translated_sort kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_sort) = id.(ind_sort).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
Qed.

Lemma template_case_motive_term {Γ ci p md id rawmd rawid}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
 template_motive ci rawmd rawid (template_erased_predicate p) =
 Some (trans (case_motive (case_predicate_context ci.(ci_ind) md id p) p)).
Proof.
 unfold template_motive.
 rw (template_predicate_context_source wfΣ declared side block body) /=.
 unfold case_motive. now rw trans_it_mkLambda_or_LetIn.
Qed.

(** A branch's type, computed as the typing rule states it. *)
Lemma template_case_branch_application {Γ ci p md id k cd br rawmd rawid}
 (declared : declared_constructor Σ (ci.(ci_ind), k) md id cd)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)) :
 template_branch_application ci rawmd rawid (template_erased_predicate p)
   (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
   k (map decl_name br.(bcontext)) =
 Some (trans_local (inst_case_branch_context p br),
   trans (case_branch_type ci.(ci_ind) md id p br
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2).
Proof.
 pose proof (parameters := template_case_parameters wfΣ (proj1 declared) side).
 pose proof side as side0.
 destruct side0 as [_ _ consistent _ cache _ _ _ _ _ _ _].
 pose proof (computed := template_branch_application_trans (Σ := Σ) (Γ := Γ) ci md cd rawmd rawid p br k
   _ block consistent parameters shape (template_case_motive_term (proj1 declared) side block body)).
 cbn zeta in computed. rw computed. do 2 f_equal.
 rw case_branch_type_snd trans_mkApps_app_spine; [exact (branch_type_spine_arity wfΣ declared cache)|].
 now rw trans_lift.
Qed.

Lemma template_case_branch_relevance {Γ ci p md id}
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p)) :
 Sort.is_sprop (template_relevance_sort ci.(ci_relevance)) = Sort.is_sprop p.(psort).
Proof.
 destruct side as [_ _ _ _ _ _ elim _ _ _ _ _].
 rw -elim. apply template_relevance_sort_of.
Qed.
End CaseTypes.

End TemplateConversionCasePositive.

(** * [TemplateConversionSingleton] *)
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICAnnotatedBeta PCUICClosed.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Module TemplateConversionSingleton.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Singleton guard and reduct simulation for direct Template conversion. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec PCUICEquality PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICLiftSubst PCUICSigmaCalculus PCUICCtxInst PCUICClosedTyp.
Import PCUICRenameTyp PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICComputationalNormalCertification PCUICComputationalNormalSound PCUICNormalSound PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionComparison TemplateCheckCompleteness TemplateSyntaxEquality PCUICConversionCongruence TemplateConversionCasePositive.
Import PCUICAnnotatedBeta PCUICAnnotatedSpine PCUICGlobalEnv PCUICCaseInstantiation PCUICClosed PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICContextSubst PCUICCtxInst PCUICCases.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.

Lemma template_constructor_proof_fields kn count npars inst cd :
  template_constructor_fields_are_proofs (trans_constructor_body kn count npars inst cd) =
  constructor_fields_are_proofs cd.
Proof.
  unfold template_constructor_fields_are_proofs, trans_constructor_body,
    abstract_block_context, constructor_fields_are_proofs. cbn.
  rw /trans_local mapi_map.
  transitivity (forallb template_field_is_proof
    (mapi (fun _ d => trans_decl d) cd.(cstr_args))).
  - apply All_Forall.forallb_mapi. intros k [na [b|] A s] selected; reflexivity.
  - rw mapi_cst_map forallb_map.
    apply forallb_ext. intros [na [b|] A s]; reflexivity.
Qed.

Lemma template_constructor_field_names kn count npars inst cd :
  map TemplateBasicAst.decl_name
    (trans_constructor_body kn count npars inst cd).(Ast.Env.cstr_args) = map decl_name cd.(cstr_args).
Proof.
  unfold trans_constructor_body, abstract_block_context. cbn.
  rw map_mapi /trans_local mapi_map.
  transitivity (mapi (fun _ d => decl_name d) cd.(cstr_args)).
  - apply mapi_ext. intros i [na body A sd]. reflexivity.
  - apply mapi_cst_map.
Qed.

Lemma template_branch_field_names ind md cd :
  map decl_name (cstr_branch_context ind md cd) = map decl_name cd.(cstr_args).
Proof.
  change (forget_types (cstr_branch_context ind md cd) = forget_types cd.(cstr_args)).
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  now rw !forget_types_fold_context_k.
Qed.

Section SourceData.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ ci p c brs}
  (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

Lemma template_singleton_branch_context : Δ = inst_case_branch_context p d.(D.ic_branch).
Proof.
  unfold Δ, PCUICNormalSyntax.case_branch_result. rw case_branch_type_fst.
  exact (case_branch_context_eq d.(D.ic_branch_context)).
Qed.

Lemma template_singleton_context_trans :
  trans_local (D.ic_context d) = trans_local Δ ++ trans_local Γ.
Proof. unfold D.ic_context, trans_local, app_context. apply map_app. Qed.

Lemma template_singleton_reduct_trans :
  let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl) in
  {values : list term &
    (template_context_values (trans_local Δ)
      (List.rev (template_make_projections ci (template_erased_predicate p) (trans c)
        (map TemplateBasicAst.decl_name rawcd.(Ast.Env.cstr_args)) #|trans_local Δ| (trans_local Δ))) =
      Some (map trans values)) *
    (Ast.subst0 (map trans values) (trans d.(D.ic_branch).(bbody)) = trans (D.ic_reduct d))}.
Proof.
  intro rawcd. unfold rawcd. rw template_constructor_field_names -(template_branch_field_names ci.(ci_ind) d.(D.ic_mdecl) d.(D.ic_cdecl)).
  rw trans_local_length template_make_projections_trans -map_rev.
  assert (arity : #|List.rev (make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
      c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
      (cstr_branch_context ci.(ci_ind) d.(D.ic_mdecl) d.(D.ic_cdecl)) Δ Δ)| =
    (0 + context_assumptions d.(D.ic_branch).(bcontext))%nat).
  { rw List.length_rev make_projections_length template_singleton_branch_context.
    unfold inst_case_branch_context. now rw inst_case_context_assumptions. }
  destruct (template_iota_substitution 0 p d.(D.ic_branch) _ arity) as [values [computed reduct]].
  exists values. split.
  - rw -template_singleton_branch_context in computed. exact computed.
  - exact reduct.
Qed.
End SourceData.

Section GuardSimulation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

(** The runtime computes the motive as a function, as the source rule states
    it. *)
Lemma template_singleton_motive_term {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_motive ci rawmd rawid (template_erased_predicate p) =
  Some (trans (PCUICNormalSyntax.case_predicate_term ci d.(D.ic_mdecl) d.(D.ic_idecl) p)).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  unfold template_motive.
  rw (template_predicate_context_source wfΣ d.(D.ic_declared) side block body) /=.
  unfold PCUICNormalSyntax.case_predicate_term, case_motive. now rw trans_it_mkLambda_or_LetIn.
Qed.

(** The runtime computes the branch's declared type exactly as the source
    rule states it, so the right side of the guard is the type the
    certificate's premise describes. *)
Lemma template_singleton_branch_application {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans (D.ic_right d)).
Proof.
  set (md := d.(D.ic_mdecl)) in *. set (id := d.(D.ic_idecl)) in *. set (cd := d.(D.ic_cdecl)) in *.
  set (br := d.(D.ic_branch)) in *.
  pose proof (declared := d.(D.ic_declared)).
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    declared d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  pose proof (parameters := template_case_parameters wfΣ declared side).
  assert (hd : declared_constructor Σ (ci.(ci_ind), 0) md id cd).
  { split; [exact declared|]. unfold id, cd. now rw d.(D.ic_one_constructor). }
  pose proof side as side0.
  destruct side0 as [eq_npars wf_pred consistent wf_pctx cache _ _ _ _ _ _ _].
  pose proof (computed := template_branch_application_trans (Σ := Σ) (Γ := Γ) ci md cd rawmd rawid p br 0
    _ block consistent parameters d.(D.ic_branch_context) (template_singleton_motive_term typed block body)).
  cbn zeta in computed.
  rw -(template_singleton_branch_context d) in computed.
  rw computed. do 2 f_equal.
  unfold D.ic_right, PCUICNormalSyntax.case_branch_result, PCUICNormalSyntax.case_predicate_term.
  rw case_branch_type_snd trans_mkApps_app_spine; [exact (branch_type_spine_arity wfΣ hd cache)|].
  now rw trans_lift.
Qed.

(** The left side of the guard is the source result type itself, so after
    lifting it is [D.ic_left d]. *)
Lemma template_singleton_motive_application {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans p.(pindices)) (trans c) =
  Some (trans (PCUICNormalSyntax.case_result_type ci d.(D.ic_mdecl) d.(D.ic_idecl) p p.(pindices) c)).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  unfold template_motive_application. rw (template_singleton_motive_term typed block body) /=.
  unfold PCUICNormalSyntax.case_result_type, case_type.
  rw trans_mkApps_app_spine.
  - pose proof (walk := case_predicate_ctx_inst (wfΣ := wfΣ) (typing_wf_local scrutinee)
      d.(D.ic_declared) side scrutinee).
    pose proof (bound := ctx_inst_length walk). now rw context_assumptions_rev in bound.
  - now rw map_app.
Qed.

End GuardSimulation.

Section SingletonComputation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (universes : template_universe_comparison)
  {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

Lemma template_singleton_permission rawid
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  rawid.(Ast.Env.ind_kelim) = IntoAny.
Proof.
  pose proof (allowed := d.(D.ic_elimination) Sort.type0).
  rw (template_translated_elimination _ _ _ _ _ _ body) in allowed.
  destruct rawid.(Ast.Env.ind_kelim); try reflexivity; discriminate allowed.
Qed.

End SingletonComputation.
End TemplateConversionSingleton.

(** * [TemplateConversionCaseSimulation] *)
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
Module TemplateConversionCaseSimulation.

End TemplateConversionCaseSimulation.

(** * [TemplateConversionArgumentTypes] *)
From MetaRocq.PCUIC Require PCUICSubstCongr.
Module TemplateConversionArgumentTypes.
End TemplateConversionArgumentTypes.

(** * [TemplateConversionGlobalPositive] *)
Module TemplateConversionGlobalPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for saturated inductive and constructor heads. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateCheckCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateCheckCompleteness PCUICConversionCongruence.

Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness.

(** The head relation of two global nodes is the instance test of the
    checker itself: masked when the block has a mask (TO_REVIEW note 162). *)
Definition template_global_head_agree {cf : checker_flags} (Σ : global_env_ext) h g : Prop :=
 match h,g with
 | Ast.tInd i u, Ast.tInd j v =>
     i = j /\ template_masked_compare (template_universes Σ) i u v = Some true
 | Ast.tConstruct i k u, Ast.tConstruct j l v =>
     i = j /\ k = l /\ template_masked_compare (template_universes Σ) i u v = Some true
 | _,_ => False
 end.

Section GlobalMetadata.
Context {cf : checker_flags} {Σ : global_env_ext}.
Lemma template_constraint_instance_accepts u v :
 (template_universes Σ).(template_instance_compare) u v = Some true ->
 cmp_universe_instance (compare_universe Σ Conv) u v.
Proof.
 intro computed. rw template_universes_instance_eqb in computed.
 injection computed as accepted. now apply normal_instance_eqb_spec in accepted.
Qed.

Lemma template_blend_instance_refl v u : template_blend_instance v u u = u.
Proof.
 induction u as [|l u ih] in v |- *; [now destruct v as [|[] v]|].
 destruct v as [|[] v]; cbn; try reflexivity; now rw ih.
Qed.

Lemma template_masked_compare_some ind u v :
 exists answer, template_masked_compare (template_universes Σ) ind u v = Some answer.
Proof.
 unfold template_masked_compare.
 destruct (template_instance_mask (template_universes Σ) ind);
   rw template_universes_instance_eqb; eexists; reflexivity.
Qed.

Lemma template_masked_compare_refl ind u :
 template_masked_compare (template_universes Σ) ind u u = Some true.
Proof.
 unfold template_masked_compare.
 destruct (template_instance_mask (template_universes Σ) ind);
   rw ?template_blend_instance_refl template_universes_instance_eqb; f_equal;
   apply normal_instance_eqb_spec, cmp_universe_instance_refl; intro z; reflexivity.
Qed.

Lemma template_global_head_agree_refl h (global : template_global_head h = true) :
 template_global_head_agree Σ h h.
Proof.
 destruct h; try discriminate global; cbn [template_global_head_agree];
   repeat split; try reflexivity; apply template_masked_compare_refl.
Qed.

End GlobalMetadata.

End TemplateConversionGlobalPositive.

(** * [TemplateConversionGlobalAgreement] *)
Module TemplateConversionGlobalAgreement.

End TemplateConversionGlobalAgreement.

(** * [TemplateConversionRecursivePositive] *)
Module TemplateConversionRecursivePositive.

End TemplateConversionRecursivePositive.

(** * [TemplateConversionHeadAgreement] *)
Module TemplateConversionHeadAgreement.
End TemplateConversionHeadAgreement.

(** * [TemplateConversionRecordTelescope] *)
Module TemplateConversionRecordTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Record eta as a walk of the constructor's telescope: the Template walk
    over the parameters and the two sides' projections decides the
    conversion of the two record values. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICCtxInst PCUICGlobalEnv PCUICAnnotatedProjection.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionSimulations.TemplateConversionProjection TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionCase TemplateConversionCaseTelescope PCUICConversionCongruence.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_translated_npars kn md raw
 (translated : trans_minductive_body kn md = Some raw) : raw.(Ast.Env.ind_npars) = md.(ind_npars).
Proof.
 unfold trans_minductive_body in translated. destruct (map_option_out _) as [bodies|]; [|discriminate].
 injection translated as <-. reflexivity.
Qed.

Lemma template_assumptions_map_terms (f : nat -> Ast.term -> Ast.term) ctx start :
 template_assumptions (mapi_rec (fun k d => TemplateBasicAst.map_decl (f k) d) ctx start) =
 template_assumptions ctx.
Proof.
 induction ctx as [|[na [b|] A] ctx ih] in start |- *;
   cbn [mapi_rec TemplateBasicAst.map_decl template_assumptions]; now rw ?ih.
Qed.

Lemma template_translated_eta_record kn ninds npars inst id rawid
 (translated : trans_one_ind_body kn ninds npars inst id = Some rawid) :
 template_eta_record rawid = eta_record id.
Proof.
 unfold trans_one_ind_body in translated.
 destruct id.(ind_kelim); [|discriminate]. injection translated as <-.
 unfold template_eta_record, eta_record.
 cbn. destruct id.(ind_ctors) as [|cd [|cd' ctors]]; try reflexivity.
 destruct id.(ind_indices) as [|d indices]; [|reflexivity].
 change (Nat.eqb #|map trans_projection_body id.(ind_projs)|
   (template_assumptions (abstract_block_context kn ninds npars inst (trans_local cd.(cstr_args)))) =
   Nat.eqb #|id.(ind_projs)| (context_assumptions cd.(cstr_args))).
 rw length_map.
 unfold abstract_block_context, mapi.
 rw template_assumptions_map_terms trans_context_assumptions. reflexivity.
Qed.

Lemma template_constructor_telescope_trans {cf : checker_flags} {Σ : global_env_ext} ind md cd rawmd inst
 (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
 template_constructor_telescope ind inst rawmd
   (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) =
 trans_local (List.rev (cstr_telescope ind md cd inst)).
Proof.
 unfold template_constructor_telescope.
 pose proof (parameters := template_translated_parameters _ _ _ block).
 assert (count : List.length rawmd.(Ast.Env.ind_params) = #|md.(ind_params)|).
 { now rw parameters trans_local_length. }
 rw count (template_constructor_fields_restored ind inst md rawmd cd block consistent).
 rw parameters -trans_local_subst_instance.
 unfold cstr_telescope, app_context, trans_local. now rw map_rev map_app.
Qed.

Lemma template_record_projections_trans ind md id rawmd rawid inst args x kn count npars instance
 (block : trans_minductive_body kn md = Some rawmd)
 (body : trans_one_ind_body kn count npars instance id = Some rawid) :
 map trans (PCUICCumulativitySpec.record_projections ind md id inst args x) =
 template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) (trans x).
Proof.
 unfold record_projections, template_record_projections.
 rw (template_translated_npars _ _ _ block) (template_translated_projections _ _ _ _ _ _ body).
 rw map_mapi mapi_map. apply mapi_ext. reflexivity.
Qed.

End TemplateConversionRecordTelescope.

Export TemplateConversionPositive TemplateConversionAgreement TemplateConversionCaseTelescope TemplateConversionCasePositive TemplateConversionSingleton TemplateConversionCaseSimulation TemplateConversionArgumentTypes TemplateConversionGlobalPositive TemplateConversionGlobalAgreement TemplateConversionRecursivePositive TemplateConversionHeadAgreement TemplateConversionRecordTelescope.
