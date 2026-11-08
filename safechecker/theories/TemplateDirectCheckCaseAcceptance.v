(* Distributed under the terms of the MIT license. *)
(** * Acceptance of dependent cases by the direct checker *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICCtxInst
  PCUICEquality PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionAgreements TemplateBidirectional TemplateCaseTyping TemplateAnnotationSearch
  TemplateDirectCheck TemplateDirectCheckHeads TemplateDirectCheckArguments TemplateDirectCheckAcceptance
  TemplateDirectCheckCaseShape TemplateDirectCheckCase TemplateDirectCheckCaseContext.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma direct_case_names_complete names Γ
    (names_match : Forall2 (fun na d => eq_binder_annot na d.(decl_name)) names Γ) :
  direct_case_names names (trans_local Γ) = true.
Proof.
  induction names_match; [reflexivity|].
  cbn [direct_case_names trans_local map forallb2 trans_decl TemplateBasicAst.decl_name].
  unfold eq_binder_annot in H. rw H eqb_refl. exact IHnames_match.
Qed.

Lemma direct_predicate_names_complete ci md id rawid p s
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
    (shape : wf_predicate md id p) :
  direct_case_names (map decl_name p.(pcontext))
    (Ast.Env.vass (mkBindAnn nAnon rawid.(Ast.Env.ind_relevance)) (Ast.tSort s) :: rawid.(Ast.Env.ind_indices)) = true.
Proof.
  rw (template_translated_indices _ _ _ _ _ _ body)
    (template_translated_relevance _ _ _ _ _ _ body).
  destruct shape as [count names].
  change (direct_case_names (forget_types p.(pcontext))
    (trans_local (vass (mkBindAnn nAnon id.(ind_relevance)) s (tSort s) :: id.(ind_indices))) = true).
  apply direct_case_names_complete. inversion names; subst.
  constructor; assumption.
Qed.

Lemma direct_branch_names_complete ci md cd br
    (shape : wf_branch cd br) :
  direct_case_names (map decl_name br.(bcontext))
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).(Ast.Env.cstr_args) = true.
Proof.
  cbn [trans_constructor_body Ast.Env.cstr_args]. unfold abstract_block_context, mapi.
  rw direct_case_names_map_terms. exact (direct_case_names_complete _ _ shape).
Qed.

Lemma direct_allowed_elimination_conversion {cf : checker_flags} {Σ : global_env_ext} s r allowed
    (same : compare_sort Σ Conv s r) :
  is_allowed_elimination allowed s = is_allowed_elimination allowed r.
Proof.
  destruct s, r; try contradiction; destruct allowed; reflexivity.
Qed.

Section Acceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_case_shape_complete Γ ci md id rawmd rawid p s
    (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (sorts : leq_sort (global_ext_constraints Σ) s p.(psort)) :
  direct_case_shape ci rawmd rawid (template_erased_predicate p) s = true.
Proof.
  destruct side as [npars pred instance wfPred cache elimination rel args finite eta indices ps].
  unfold direct_case_shape.
  rw (template_translated_npars _ _ _ block) npars Nat.eqb_refl.
  cbn [template_erased_predicate Ast.pparams Ast.pcontext].
  rw length_map (proj1 pred) -npars Nat.eqb_refl.
  rw (direct_predicate_names_complete ci md id rawid p s body pred).
  rw (template_translated_elimination _ _ _ _ _ _ body) in elimination.
  change (is_allowed_elimination rawid.(Ast.Env.ind_kelim) p.(psort) = true) in elimination.
  pose proof (allowed := is_allowed_elimination_monotone _ _ _ _ sorts elimination).
  change (is_allowed_elimination rawid.(Ast.Env.ind_kelim) s = true) in allowed.
  rw allowed (leq_relevance_eq sorts) rel eqb_refl.
  rw (direct_translated_finite _ _ _ block) (template_translated_eta_record _ _ _ _ _ _ body) eta.
  destruct md.(ind_finite); try discriminate finite; reflexivity.
Qed.

Lemma direct_case_branches_accepts Γ ci md id rawmd rawid p cds brs inputs k
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
    (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
    (declared : Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd) k cds)
    (shapes : All2 wf_branch cds brs)
    (typed : All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs)
    (accepted : All2 (fun br input => input.1 = template_erased_branch br /\
      direct_check_accepted Σ (Γ ,,, inst_case_branch_context p br) br.(bbody)
        (input.2 (trans_local (Γ ,,, inst_case_branch_context p br)))) brs inputs) :
  direct_case_branches declarations universes (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
    (map (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes)))) cds) k inputs ↦ Some tt.
Proof.
  induction typed as [k|k cd br cds brs [cache [wfBr [typedbr sorted]]] tail ih] in inputs, declared, shapes, accepted |- *.
  - depelim accepted. apply hasdef_ret.
  - depelim accepted. depelim declared. depelim shapes.
    match goal with H : _ /\ _ |- _ => destruct H as [erased acceptedbr] end.
    destruct y as [raw infer]. cbn [fst snd] in erased, acceptedbr. subst raw.
    cbn [direct_case_branches map template_erased_branch fst snd Ast.bcontext].
    rw (direct_branch_names_complete ci md cd br w).
    rw (template_case_branch_application wfΣ d side block body cache).
    rw case_branch_type_fst (case_branch_context_eq (p := p) cache) in typedbr, sorted.
    pose proof (checked := acceptedbr _ _ typedbr sorted).
    rw /trans_local /app_context map_app in checked.
    eapply direct_bind_some; [exact checked|exact (ih _ declared shapes accepted)].
Qed.
Lemma direct_case_accepts valid_instance
    (instance_spec : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
    Γ ci p c brs md id params indices motive scrutinee branches
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (returns : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort p.(psort)))
    (typedc : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (typedbrs : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs)
    (args_ready : All2 (fun a input => trans a = input.1 /\
      direct_check_accepted Σ Γ a input.2) (p.(pparams) ++ p.(pindices)) (params ++ indices))
    (motive_ready : direct_inference_accepts Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (motive (trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p))))
    (scrutinee_ready : direct_inference_accepts Σ Γ c scrutinee)
    (branches_ready : All2 (fun br input => input.1 = template_erased_branch br /\
      direct_check_accepted Σ (Γ ,,, inst_case_branch_context p br) br.(bbody)
        (input.2 (trans_local (Γ ,,, inst_case_branch_context p br)))) brs branches) :
  direct_case declarations universes valid_instance (trans_local Γ) ci (template_erased_predicate p) (trans c)
    params indices motive scrutinee branches ↦
    Some (trans (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
Proof.
  assert (permission : id.(ind_kelim) <> None).
  { intro absent. destruct side. rw absent in allowed_elim. discriminate allowed_elim. }
  destruct (template_view_eliminable _ _
    (@direct_environment_view cf Σ declarations signature_backend translated) _ _ _ declared permission)
    as [rmd [rid [[block body] lookup]]].
  pose proof side as side0.
  destruct side0 as [npars pred consistent wfPred cache elimination rel typedargs finite eta unused unused'].
  pose proof (wfΓ := typing_wf_local typedc).
  assert (valid : valid_instance rmd.(Ast.Env.ind_universes) p.(puinst) = true).
  { rw (direct_translated_universes _ _ _ block). now apply instance_spec. }
  unfold direct_case. cbn [template_erased_predicate Ast.pinvert Ast.pparams Ast.puinst Ast.pcontext].
  rw lookup valid (template_translated_npars _ _ _ block) length_map (proj1 pred) Nat.eqb_refl.
  rw (direct_predicate_names_complete ci md id rid p Sort.type0 body pred). cbn [andb].
  eapply direct_bind_some.
  - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body).
    apply (direct_arguments_accepts wfΣ hInj hHeads hNorm hComparison translated conversion Γ
      (List.rev (ind_telescope md id p.(puinst))) [] (p.(pparams) ++ p.(pindices)) (params ++ indices)).
    + rw subst_telescope_empty List.rev_involutive.
      exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).1.
    + now rw subst_telescope_empty.
    + exact args_ready.
  - change (template_predicate_context ci rmd rid _) with
      (template_predicate_context ci rmd rid (template_erased_predicate p)).
    rw (template_predicate_context_source wfΣ declared side block body).
    destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ returns motive_ready)
      as [s [sorted [same_sort wfs]]].
    eapply direct_bind_some.
    + now rw /trans_local /app_context map_app in sorted.
    + rw (direct_case_shape_complete _ _ _ _ _ _ _ _ block body side same_sort).
      eapply direct_bind_some.
      * pose proof (sortedI := type_Ind Σ Γ ci.(ci_ind) p.(puinst) _ md id wfΓ declared consistent typedargs).
        destruct scrutinee_ready as [Ac [Bc [sBc [[[[typedAc sortedBc] raisedc]] executedc]]]].
        pose proof (raisedI := PCUICArityRaise.raise_chain_right Σ raisedc
          (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typedAc typedc)).
        pose proof (checked := direct_check_raise_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
          Γ Bc _ sBc _ scrutinee sortedBc sortedI raisedI
          (or_introl (sq (PCUICArityRaise.raise_ind_chain wfΣ hNorm hInj sortedI raisedI))) executedc).
        cbn [trans] in checked. now rw map_app in checked.
      * eapply direct_bind_some.
        -- rw (template_translated_inductive_constructors _ _ _ _ _ _ body).
           destruct typedbrs as [shapes typedbrs].
           eapply direct_case_branches_accepts; try eassumption.
           ++ apply forall_nth_error_Alli. intros i cd found. split; assumption.
           ++ apply Forall2_All2. exact shapes.
        -- rw (template_case_motive_application wfΣ declared typedc side block body). apply hasdef_ret.
Qed.
End Acceptance.
