(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICAlphaAdmissible PCUICCases PCUICEquality PCUICAstUtils PCUICPrimitiveFree.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp PCUICRenameTyp PCUICInstTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateConversionAgreements TemplateDirectCheck TemplateDirectCheckApplication TemplateAnnotationSearch TemplateDirectConversionModel TemplateStaged TemplateBidirectional TemplateCaseTyping TemplateDirectCheckEliminations TemplateConversionEnvironmentModel TemplateRecursiveTyping TemplateRecovery TemplateCheckCompleteness.
From Partial Require Util Partial.
From Equations Require Equations.
From Stdlib Require ssreflect ssrbool Lia.

(** * TemplateDirectCheckAcceptance *)
(** * Acceptance of typed inference results

    These compositional lemmas justify the extra premise checks added to a
    reader. Their inference hypotheses are explicit; they do not assert global
    completeness of the structural checker. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICAlphaAdmissible.
Import PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateConversionAgreements TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheck TemplateDirectCheckApplication TemplateAnnotationSearch.
Import TemplateDirectConversionModel TemplateStaged.
Import Util Partial.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_inference_accepts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} Σ Γ t
    (inferred : partial (option Ast.term)) : Prop :=
  exists T, ∥ typing Σ Γ t T ∥ /\ inferred ↦ Some (trans T).

Section Acceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

(** Faithfulness follows from certified self-comparison; recovery and guard
    invariance are not needed for this proof. *)
Lemma direct_erasure_typing Γ t u A B
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (erased : trans t = trans u) : ∥ typing Σ Γ u A ∥.
Proof using All.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sorted].
  pose proof (self := proj2 (direct_model_conversion_iff conversion (sq left) (sq left) (sq sorted))
    (sq (cumul_Refl typing Σ Γ Conv t A left))).
  pose proof (equivalent := direct_model_conversion_iff conversion (sq left) (sq right) (sq sorted)).
  rw -erased in equivalent.
  destruct (proj1 equivalent self) as [converted].
  exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2).
Qed.

Lemma direct_erased_inference_accepts Γ t inferred
    (typed : exists A, ∥ typing Σ Γ t A ∥)
    (successful : exists T, inferred ↦ Some T /\ direct_inference_spec (Σ := Σ) Γ (trans t) (Some T)) :
  direct_inference_accepts Σ Γ t inferred.
Proof using All.
  destruct typed as [A [typed]], successful as [rawT [computed [[u [T [[typedU erased] erasedT]]]]]].
  destruct (direct_erasure_typing _ _ _ _ _ typedU typed erased) as [typedT].
  exists T. split; [exact (sq typedT)|now rw erasedT].
Qed.

Lemma direct_check_accepts Γ t A s inferred
    (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
    (accepted : direct_inference_accepts Σ Γ t inferred) :
  direct_check declarations universes (trans_local Γ) inferred (trans A) ↦ Some tt.
Proof using All.
  destruct accepted as [B [[inferred_type] executed]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred_type) as [r sortedB].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) sortedB) as [sr sortedr].
  pose proof (converted := ComputationalSoundness.typing_types_comparison wfΣ inferred_type typed sortedB).
  pose proof (comparison := proj2 (direct_model_conversion_iff conversion (sq sortedB) (sq sorted) (sq sortedr)) (sq converted)).
  unfold direct_check. eapply direct_bind_some; [exact executed|].
  eapply direct_bind_some; [exact comparison|apply hasdef_ret].
Qed.

Lemma direct_sort_accepts Γ t s inferred
    (typed : typing Σ Γ t (tSort s))
    (accepted : direct_inference_accepts Σ Γ t inferred) :
  exists r, direct_sort declarations universes (trans_local Γ) inferred ↦ Some r /\
    ∥ typing Σ Γ t (tSort r) ∥ /\ compare_sort Σ Conv s r.
Proof using All.
  destruct accepted as [B [[inferred_type] executed]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred_type) as [sb sortedB].
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ B sb sortedB)
    as [H [exposed [[[_ converted] normal]]]].
  pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred_type
    (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
  pose proof (at_sb := conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ Γ Conv _ _ _ types) sortedB).
  assert (sort_to_H : cumulSpec0 typing Σ Γ Conv (tSort s) H (tSort sb)).
  { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|now apply cumul_Sym|exact converted]. }
  destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj normal sort_to_H) as [r [shape same]]. subst H.
  exists r. split.
  - unfold direct_sort, direct_head. eapply direct_bind_some; [exact executed|].
    eapply direct_bind_some; [exact exposed|apply hasdef_ret].
  - split; [|exact same].
    apply sq. eapply type_Cumul; [exact inferred_type|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Lemma direct_arguments_accepts Γ Δ subs args inputs
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (typed : ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ))
    (accepted : All2 (fun arg input => trans arg = input.1 /\
      direct_inference_accepts Σ Γ arg (input.2 tt)) args inputs) :
  direct_arguments declarations universes (trans_local Γ) (trans_local Δ) (map trans subs) inputs ↦ Some tt.
Proof using All.
  induction Δ as [|[na [b|] A sd] Δ ih] in subs, args, inputs, wfΔ, typed, accepted |- *.
  - cbn [subst_telescope] in typed. depelim typed. depelim accepted. apply hasdef_ret.
  - rw subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ. depelim typed.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map].
    rw -trans_subst.
    pose proof (tail := ih (subst0 subs b :: subs) args inputs wfRest
      ltac:(now rw -subst_app_telescope in typed) accepted).
    exact tail.
  - rw subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ. depelim typed. depelim accepted.
    destruct a as [erased accepted_head].
    pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
    pose proof (wfRest := telescope_argument_context wfΣ wfΔ t0).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [i] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map].
    destruct y as [raw infer]. cbn [fst snd] in erased, accepted_head.
    rw -trans_subst. eapply direct_bind_some.
    + exact (direct_check_accepts _ _ _ _ _ t0 sorted accepted_head).
    + pose proof (tail := ih (i :: subs) inst l' wfRest ltac:(now rw -subst_app_telescope in typed) accepted).
      cbn [map] in tail. now rw erased in tail.
Qed.
Context (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst).

Lemma direct_inductive_application_accepts Γ ind inst md id args inputs
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst)))
    (accepted : All2 (fun arg input => trans arg = input.1 /\
      direct_inference_accepts Σ Γ arg (input.2 tt)) args inputs) :
  direct_global_application declarations universes valid_instance (trans_local Γ)
    (Ast.tInd ind inst) inputs ↦ Some (trans (tSort id.(ind_sort)@[inst])).
Proof using All.
  pose proof (lookup := @direct_signature_forward cf Σ declarations signature_backend translated
    ind md id declared).
  cbn [direct_global_application]. rw lookup.
  assert (valid : valid_instance md.(ind_universes) inst = true).
  { now apply valid_instance_spec. }
  rw valid. eapply direct_bind_some.
  - rw direct_signature_telescope_trans.
    pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).1).
    pose proof (checked := direct_arguments_accepts Γ (List.rev (ind_telescope md id inst)) [] args inputs
      ltac:(now rw subst_telescope_empty List.rev_involutive)
      ltac:(now rw subst_telescope_empty) accepted).
    exact checked.
  - apply hasdef_ret.
Qed.

Lemma direct_constructor_application_accepts Γ ind k inst md id cd args inputs
    (wfΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst)))
    (accepted : All2 (fun arg input => trans arg = input.1 /\
      direct_inference_accepts Σ Γ arg (input.2 tt)) args inputs) :
  direct_global_application declarations universes valid_instance (trans_local Γ)
    (Ast.tConstruct ind k inst) inputs ↦ Some (trans (cstr_node_type ind md cd inst args)).
Proof using All.
  destruct (direct_declared_constructor translated _ _ _ _ _ declared) as [rmd [block lookup]].
  cbn [direct_global_application]. rw lookup.
  assert (valid : valid_instance rmd.(Ast.Env.ind_universes) inst = true).
  { rw (direct_translated_universes _ _ _ block). now apply valid_instance_spec. }
  rw valid. eapply direct_bind_some.
  - rw (template_constructor_telescope_trans ind md cd rmd inst block consistent).
    pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
    pose proof (checked := direct_arguments_accepts Γ (List.rev (cstr_telescope ind md cd inst)) [] args inputs
      ltac:(now rw subst_telescope_empty List.rev_involutive)
      ltac:(now rw subst_telescope_empty) accepted).
    exact checked.
  - assert (erased : map trans args = map fst inputs).
    { clear -accepted. induction accepted; [reflexivity|]. cbn [map]. now rw (proj1 r) IHaccepted. }
    rw (template_constructor_telescope_trans ind md cd rmd inst block consistent).
    rw direct_telescope_trans -erased.
    rw (direct_constructor_result_trans ind inst md rmd cd args block consistent).
    apply hasdef_ret.
Qed.
End Acceptance.

(** * TemplateDirectCheckCaseAcceptance *)
Set Default Goal Selector "1".
(** * Acceptance of dependent cases by the direct checker *)
Import utils.
Import config BasicAst Universes Reflect.
Import PCUICAst PCUICTyping PCUICCases PCUICCtxInst PCUICEquality PCUICConversionBoundary PCUICAnnotatedTypingBoundary.
Import PCUICRenameTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBidirectional TemplateCaseTyping TemplateAnnotationSearch TemplateDirectCheck TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectCheckEliminations.
Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
Import Util Partial.
Import Equations.
Import ssreflect ssrbool.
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
    (sorts : compare_sort Σ Conv p.(psort) s) :
  direct_case_shape ci rawmd rawid (template_erased_predicate p) s = true.
Proof.
  destruct side as [npars pred instance wfPred cache elimination rel args finite eta indices ps].
  unfold direct_case_shape.
  rw (template_translated_npars _ _ _ block) npars Nat.eqb_refl.
  cbn [template_erased_predicate Ast.pparams Ast.pcontext].
  rw length_map (proj1 pred) -npars Nat.eqb_refl.
  rw (direct_predicate_names_complete ci md id rawid p s body pred).
  rw -(direct_allowed_elimination_conversion _ _ _ sorts).
  rw (template_translated_elimination _ _ _ _ _ _ body) in elimination.
  change (is_allowed_elimination rawid.(Ast.Env.ind_kelim) p.(psort) = true) in elimination.
  rw elimination -(PCUICConversionBoundary.compare_sort_relevance sorts) rel eqb_refl.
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
      direct_inference_accepts Σ (Γ ,,, inst_case_branch_context p br) br.(bbody)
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
    pose proof (checked := direct_check_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ _
      typedbr sorted acceptedbr).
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
      direct_inference_accepts Σ Γ a (input.2 tt)) (p.(pparams) ++ p.(pindices)) (params ++ indices))
    (motive_ready : direct_inference_accepts Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (motive (trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p))))
    (scrutinee_ready : direct_inference_accepts Σ Γ c scrutinee)
    (branches_ready : All2 (fun br input => input.1 = template_erased_branch br /\
      direct_inference_accepts Σ (Γ ,,, inst_case_branch_context p br) br.(bbody)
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
      as [s [sorted [typedreturn same_sort]]].
    eapply direct_bind_some.
    + now rw /trans_local /app_context map_app in sorted.
    + rw (direct_case_shape_complete _ _ _ _ _ _ _ _ block body side same_sort).
      eapply direct_bind_some.
      * pose proof (checked := direct_check_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ _ typedc
          (type_Ind Σ Γ ci.(ci_ind) p.(puinst) _ md id wfΓ declared consistent typedargs) scrutinee_ready).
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

(** * TemplateDirectCheckAcceptanceHelpers *)
Set Default Goal Selector "1".
(** * Completeness of direct Template inference *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICAlphaAdmissible PCUICCases PCUICEquality.
Import PCUICClosedTyp PCUICInstTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversionEnvironmentModel TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateConversionAgreements TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateAnnotationSearch TemplateRecursiveTyping TemplateRecovery TemplateCheckCompleteness TemplateCheckCompleteness TemplateCheckCompleteness.
Import TemplateDirectConversionModel TemplateStaged.
Import Util Partial.
Import Equations.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma direct_accepted_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ t inferred} :
  direct_inference_accepts Σ Γ t inferred ->
  direct_inference_correct (Σ := Σ) Γ (trans t) inferred.
Proof.
  intros [A [[typed] computed]]. exists (Some (trans A)). split; [exact computed|].
  apply sq. exists t, A. repeat split; try reflexivity; exact typed.
Qed.

Lemma direct_spine_app declarations universes
    `{backend : template_split_backend declarations universes} Γ first last inferred :
  direct_spine declarations universes Γ (first ++ last) inferred =
  direct_spine declarations universes Γ last
    (direct_spine declarations universes Γ first inferred).
Proof. induction first as [|[a infer] rest ih] in inferred |- *; cbn; auto. Qed.

Section Acceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_product_accepts Γ na A B sa sb domain codomain
    (typedA : typing Σ Γ A (tSort sa))
    (typedB : typing Σ (Γ ,, vass na sa A) B (tSort sb))
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (acceptedA : direct_inference_accepts Σ Γ A domain)
    (acceptedB : direct_inference_accepts Σ (Γ ,, vass na sa A) B (codomain tt)) :
  exists T, direct_product declarations universes (trans_local Γ) na (trans A)
    domain codomain ↦ Some T.
Proof using All.
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [typedA' sorts]]].
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedB acceptedB)
    as [sb' [readB rest]].
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw -(PCUICConversionBoundary.compare_sort_relevance sorts) rel eqb_refl. }
  exists (Ast.tSort (Sort.sort_of_product sa' sb')). unfold direct_product.
  eapply direct_bind_some; [exact readA|]. rw relevance.
  eapply direct_bind_some; [exact readB|apply hasdef_ret].
Qed.

Lemma direct_lambda_accepts Γ na A b sa domain body
    (typedA : typing Σ Γ A (tSort sa))
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (acceptedA : direct_inference_accepts Σ Γ A domain)
    (acceptedb : direct_inference_accepts Σ (Γ ,, vass na sa A) b (body tt)) :
  exists T, direct_lambda declarations universes (trans_local Γ) na (trans A)
    domain body ↦ Some T.
Proof using All.
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [typedA' sorts]]].
  destruct acceptedb as [B [typedb readb]].
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw -(PCUICConversionBoundary.compare_sort_relevance sorts) rel eqb_refl. }
  exists (Ast.tProd na (trans A) (trans B)). unfold direct_lambda.
  eapply direct_bind_some; [exact readA|]. rw relevance.
  eapply direct_bind_some; [exact readb|apply hasdef_ret].
Qed.

Lemma direct_let_accepts Γ na b A t sa declared_type bound body
    (typedA : typing Σ Γ A (tSort sa)) (typedb : typing Σ Γ b A)
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (acceptedA : direct_inference_accepts Σ Γ A declared_type)
    (acceptedb : direct_inference_accepts Σ Γ b (bound tt))
    (acceptedt : direct_inference_accepts Σ (Γ ,, vdef na sa b A) t (body tt)) :
  exists T, direct_let declarations universes (trans_local Γ) na (trans b) (trans A)
    declared_type bound body ↦ Some T.
Proof using All.
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [typedA' sorts]]].
  destruct acceptedt as [B [typedt readt]].
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw -(PCUICConversionBoundary.compare_sort_relevance sorts) rel eqb_refl. }
  exists (Ast.subst0 [trans b] (trans B)). unfold direct_let.
  eapply direct_bind_some; [exact readA|]. rw relevance.
  eapply direct_bind_some.
  - exact (direct_check_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ _ typedb typedA acceptedb).
  - eapply direct_bind_some; [exact readt|apply hasdef_ret].
Qed.

Lemma direct_check_all_accepts Γ A s (sorted : typing Σ Γ A (tSort s)) :
  forall xs values,
    All2 (fun x v => typing Σ Γ x A × direct_inference_accepts Σ Γ x (v tt)) xs values ->
    direct_check_all declarations universes (trans_local Γ) values (trans A) ↦ Some tt.
Proof using All.
  intros xs values walk.
  induction walk as [|x v xs values [typed accepted] _ IH]; cbn [direct_check_all].
  - apply hasdef_ret.
  - eapply direct_bind_some; [|exact IH].
    exact (direct_check_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ _ typed sorted accepted).
Qed.

Lemma direct_array_literal_accepts (valid_sort : sort -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ a c cd typeof default values
    (hc : primitive_constant Σ primArray = Some c) (hd : declared_constant Σ c cd)
    (hyps : primitive_typing_hyps typing Σ Γ (primArray; primArrayModel a))
    (acceptedA : direct_inference_accepts Σ Γ a.(array_type) typeof)
    (acceptedd : direct_inference_accepts Σ Γ a.(array_default) (default tt))
    (acceptedxs : All2 (fun x v => direct_inference_accepts Σ Γ x (v tt)) a.(array_value) values) :
  direct_array_literal declarations universes valid_sort (trans_local Γ) a.(array_universe) (trans a.(array_type)) typeof default values
    ↦ Some (trans (prim_type (primArray; primArrayModel a) c)).
Proof using All.
  depelim hyps.
  unfold direct_array_literal.
  try rw template_universes_retroknowledge.
  unfold primitive_constant in hc. cbn in hc. rw hc.
  rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd).
  rw (proj2 (valid_sort_spec (sType a.(array_universe))) wfl).
  eapply direct_bind_some.
  { exact (direct_check_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ (tSort (sType a.(array_universe))) _ _ hty (type_Sort _ _ (sType a.(array_universe)) (typing_wf_local hty) wfl) acceptedA). }
  eapply direct_bind_some.
  { exact (direct_check_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ _ hdef hty acceptedd). }
  eapply direct_bind_some.
  { exact (direct_check_all_accepts _ _ _ hty _ _ (All2_All_mix_left hvalue acceptedxs)). }
  rw prim_type_equation_4. cbn zeta. cbn [trans]. apply hasdef_ret.
Qed.

Lemma direct_apply_accepts Γ na sa sb A B f a inferred argument
    (typedf : typing Σ Γ f (tProd na sa sb A B)) (typeda : typing Σ Γ a A)
    (acceptedf : direct_inference_accepts Σ Γ f inferred)
    (accepteda : direct_inference_accepts Σ Γ a (argument tt)) :
  exists T, direct_apply declarations universes (trans_local Γ) (trans a) inferred argument ↦ Some T.
Proof using All.
  destruct acceptedf as [X [[inferredf] readf]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredf) as [sx sortedX].
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ X sx sortedX)
    as [H [exposed [[[_ converted] normal]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedf) as [sp sortedP].
  pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typedf inferredf sortedP).
  pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
  assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) H (tSort sp)).
  { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typedf)|exact types|exact convertedP]. }
  destruct (property1_product_left hInj Γ Conv na sa sb A B H sp sx sp
    (TypingCertificates.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP
    (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
    as [na' [sa' [sb' [A' [B' [shape [names [sortA [wfA [sortB [wfB [dom cod]]]]]]]]]]]].
  subst H.
  pose proof (typedA' := (cumul_typing wfΣ _ Conv _ _ _ dom.2.2).2).
  assert (typeda' : typing Σ Γ a A').
  { eapply type_Cumul; [exact typeda|exact typedA'|exact dom.2.2]. }
  exists (Ast.subst0 [trans a] (trans B')). unfold direct_apply.
  eapply direct_bind_some; [|apply hasdef_ret]. unfold direct_application.
  eapply direct_bind_some; [exact readf|].
  eapply direct_bind_some; [exact exposed|].
  cbn [trans]. eapply direct_bind_some; [|apply hasdef_ret].
  exact (direct_check_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ _ typeda' typedA' accepteda).
Qed.
Lemma direct_projection_accepts Γ p c u args md id cd pd inferred
    (declared : declared_projection Σ p md id cd pd)
    (typed : typing Σ Γ c (tInd p.(proj_ind) u args))
    (count : #|args| = md.(ind_npars))
    (accepted : direct_inference_accepts Σ Γ c inferred) :
  exists T, direct_projection declarations universes (trans_local Γ) p (trans c) inferred ↦ Some T.
Proof using All.
  destruct accepted as [X [[inferredc] readc]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredc) as [sx sortedX].
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ X sx sortedX)
    as [H [exposed [[[_ converted] normal]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
  pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferredc sortedI).
  pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
  assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd p.(proj_ind) u args) H (tSort si)).
  { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedI]. }
  destruct (property1_ind_left hInj Γ Conv p.(proj_ind) u args H si sx si
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) normal sortedI
    (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
    as [v [bs [md' [id' [shape [declared' [cons [cons' [instances arguments]]]]]]]]].
  subst H.
  assert (count' : #|bs| = md.(ind_npars)).
  { assert (sizes : #|args| = #|bs|) by (clear -arguments; induction arguments; cbn; congruence). lia. }
  exists (trans (subst0 (c :: List.rev bs) pd.(proj_type)@[v])).
  unfold direct_projection. eapply direct_bind_some; [exact readc|].
  eapply direct_bind_some; [exact exposed|].
  rw (direct_projection_result_complete translated _ _ _ _ _ _ _ _ declared count').
  apply hasdef_ret.
Qed.
End Acceptance.

(** Soundness permits rejecting recursive blocks. Completeness additionally
    requires accepting the typed blocks admitted by the kernel guard. *)
Definition direct_recursive_guard_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) : Prop :=
  forall is_cofix Γ ds,
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ->
    (if is_cofix then cofix_guard Σ Γ ds /\ wf_cofixpoint Σ ds
     else fix_guard Σ Γ ds /\ wf_fixpoint Σ ds) ->
    guard is_cofix (trans_local Γ) (map template_erased_definition ds) = true.

Section RecursiveAcceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_recursive_types_accepts Γ inputs ds
    (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (accepted : All2 (fun i d => direct_inference_accepts Σ Γ d.(dtype) (i.2.1 tt)) inputs ds) :
  direct_recursive_types declarations universes (trans_local Γ) inputs ↦ Some tt.
Proof using All.
  induction inputs as [|[raw [infer body]] inputs ih] in ds, same, types, accepted |- *.
  - apply hasdef_ret.
  - depelim same. depelim types. depelim accepted.
    destruct d as [names [erased argument]].
    destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _
      (recursive_declaration_type o) d0) as [s [read [sorted sorts]]].
    cbn [direct_recursive_types]. eapply direct_bind_some; [exact read|].
    rw names -(PCUICConversionBoundary.compare_sort_relevance sorts)
      (recursive_declaration_relevance o) eqb_refl.
    exact (ih _ same types accepted).
Qed.

Lemma direct_recursive_bodies_accepts Γ Ξ inputs ds
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds)
    (accepted : All2 (fun i d => direct_inference_accepts Σ (Γ ,,, Ξ) d.(dbody)
      (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs ds) :
  direct_recursive_bodies declarations universes (trans_local Γ) (trans_local Ξ) inputs ↦ Some tt.
Proof using All.
  induction inputs as [|[raw [infer body]] inputs ih] in ds, same, types, bodies, accepted |- *.
  - apply hasdef_ret.
  - depelim same. depelim types. depelim bodies. depelim accepted.
    destruct d as [names [erased argument]].
    pose proof (checked := direct_check_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ _
      (unlift_TermTyp o0) (recursive_lifted_type wfΣ wfΞ o) d0).
    cbn [direct_recursive_bodies]. rw trans_local_length erased.
    rw trans_lift /trans_local /app_context map_app in checked.
    eapply direct_bind_some; [exact checked|exact (ih _ same types bodies accepted)].
Qed.

Lemma direct_recursive_accepts guard
    (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard)
    Γ is_cofix inputs ds n d
    (wfΓ : wf_local Σ Γ)
    (erased : direct_recursive_definitions inputs = map template_erased_definition ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
    (guarded : if is_cofix then cofix_guard Σ Γ ds /\ wf_cofixpoint Σ ds
      else fix_guard Σ Γ ds /\ wf_fixpoint Σ ds)
    (selected : nth_error ds n = Some d)
    (types_ready : All2 (fun i d => direct_inference_accepts Σ Γ d.(dtype) (i.2.1 tt)) inputs ds)
    (bodies_ready : All2 (fun i d => direct_inference_accepts Σ (Γ ,,, fix_context ds) d.(dbody)
      (i.2.2 (trans_local (Γ ,,, fix_context ds)))) inputs ds) :
  direct_recursive declarations universes guard (trans_local Γ) is_cofix inputs n ↦ Some (trans d.(dtype)).
Proof using All.
  assert (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds).
  { rw erased. apply All2_map_left, All2_refl. intro x. repeat split; reflexivity. }
  unfold direct_recursive. eapply direct_bind_some.
  - exact (direct_recursive_types_accepts _ _ _ same types types_ready).
  - rw (direct_recursive_context _ _ same). eapply direct_bind_some.
    + exact (direct_recursive_bodies_accepts _ _ _ _
        (recursive_context_certificate wfΣ Γ ds types wfΓ) same types bodies bodies_ready).
    + rw erased (complete_guard is_cofix Γ ds wfΓ types bodies guarded).
      rw nth_error_map selected. apply hasdef_ret.
Qed.
End RecursiveAcceptance.

Section Saturation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  (translated : direct_environment_contract Σ declarations signature_backend).

Lemma direct_inductive_saturated Γ ind inst md id args
    (declared : declared_inductive Σ ind md id)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst))) :
  direct_saturated declarations (Ast.tInd ind inst) #|map trans args| = true.
Proof using All.
  pose proof (lookup := @direct_signature_forward cf Σ declarations signature_backend translated
    ind md id declared).
  cbn [direct_saturated]. rw lookup.
  rw direct_signature_telescope_trans
    direct_telescope_trans template_context_arguments_trans !length_map
    to_extended_list_k_length (ctx_inst_length typed) context_assumptions_rev Nat.eqb_refl.
  reflexivity.
Qed.

Lemma direct_constructor_saturated Γ ind k inst md id cd args
    (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst))) :
  direct_saturated declarations (Ast.tConstruct ind k inst) #|map trans args| = true.
Proof using All.
  destruct (direct_declared_constructor translated _ _ _ _ _ declared) as [rmd [block lookup]].
  cbn [direct_saturated]. rw lookup.
  rw (template_constructor_telescope_trans ind md cd rmd inst block consistent)
    direct_telescope_trans template_context_arguments_trans !length_map
    to_extended_list_k_length (ctx_inst_length typed) context_assumptions_rev Nat.eqb_refl.
  reflexivity.
Qed.
End Saturation.

Lemma direct_ordinary_unsaturated declarations
    `{signature_backend : direct_signature_backend declarations} raw n
    (ordinary : ordinary_template_head raw) : direct_saturated declarations raw n = false.
Proof using All. destruct raw; try reflexivity; discriminate ordinary. Qed.

Lemma direct_view_application declarations
    `{signature_backend : direct_signature_backend declarations} valid_instance raw a
    (shape : application_shape raw)
    (ordinary : ordinary_template_head (application_head raw)) :
  direct_cast_view declarations valid_instance (Ast.mkApps raw [a]) =
  Ast.mkApps (direct_cast_view declarations valid_instance raw)
    [direct_cast_view declarations valid_instance a].
Proof using All.
  destruct raw; cbn [application_shape application_head ordinary_template_head] in shape, ordinary;
    try discriminate ordinary;
    try reflexivity.
  destruct shape as [canonical nonempty]. destruct args as [|first args]; [cbn in nonempty; lia|].
  rw (application_head_nonapp _ canonical) in ordinary.
  cbn [Ast.mkApps direct_cast_view]. rw canonical.
  rw (direct_ordinary_unsaturated _ _ _ ordinary) (direct_ordinary_unsaturated _ _ _ ordinary).
  change (Ast.mkApps (direct_cast_view declarations valid_instance raw) (map (direct_cast_view declarations valid_instance) ((first :: args) ++ [a])) =
    Ast.mkApps (Ast.mkApps (direct_cast_view declarations valid_instance raw) (map (direct_cast_view declarations valid_instance) (first :: args))) [direct_cast_view declarations valid_instance a]).
  rw map_app AstUtils.mkApps_app. reflexivity.
Qed.

Lemma direct_infer_application declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes} valid_sort valid_instance guard raw a Γ
    (shape : application_shape raw)
    (ordinary : ordinary_template_head (application_head raw)) :
  template_direct_infer_terms declarations universes valid_sort valid_instance guard (Ast.mkApps raw [a]) Γ =
  direct_apply declarations universes Γ (direct_cast_view declarations valid_instance a)
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard raw Γ)
    (fun _ => template_direct_infer_terms declarations universes valid_sort valid_instance guard a Γ).
Proof using All.
  destruct raw; cbn [application_shape application_head ordinary_template_head] in shape, ordinary;
    try discriminate ordinary;
    try reflexivity.
  destruct shape as [canonical nonempty]. destruct args as [|first args]; [cbn in nonempty; lia|].
  rw (application_head_nonapp _ canonical) in ordinary.
  cbn [Ast.mkApps template_direct_infer_terms]. rw canonical.
  rw (direct_ordinary_unsaturated _ _ _ ordinary) (direct_ordinary_unsaturated _ _ _ ordinary).
  rw map_app.
  cbn [List.app map direct_spine].
  rw direct_spine_app. reflexivity.
Qed.

(** * TemplateDirectCheckCompleteness *)
Set Default Goal Selector "1".
(** * Typed-erasure completeness of direct Template inference *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCtxInst PCUICCases PCUICEquality PCUICConversionBoundary PCUICAnnotatedTypingBoundary.
Import PCUICRenameTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversionEnvironmentModel TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBidirectional TemplateRecursiveTyping TemplateAnnotationSearch TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateRecovery TemplateCheckCompleteness TemplateCheckCompleteness.
Import TemplateDirectConversionModel TemplateConversionTwoContexts.
Import Util Partial.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record direct_complete_settings {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) := {
  direct_complete_model : direct_check_model Σ;
  direct_complete_sort : sort -> bool;
  direct_complete_instance : universes_decl -> Instance.t -> bool;
  direct_complete_sorts : forall s, direct_complete_sort s = true <-> wf_sort Σ s;
  direct_complete_instances : forall u inst, direct_complete_instance u inst = true <-> consistent_instance_ext Σ u inst;
  direct_complete_guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool;
  direct_complete_guard_sound : direct_recursive_guard_spec (Σ := Σ) direct_complete_guard;
  direct_complete_guard_total : direct_recursive_guard_complete (Σ := Σ) direct_complete_guard
}.

(** View completeness settings as their shared model. These aliases retain
    the existing accessor notation for the inherited capabilities. *)
Arguments direct_complete_model {cf gc pc pst Σ} _.
Coercion direct_complete_model : direct_complete_settings >-> direct_check_model.
Abbreviation direct_complete_environment := direct_model_environment.
Abbreviation direct_complete_injectivity := direct_model_injectivity.
Abbreviation direct_complete_heads := direct_model_heads.
Abbreviation direct_complete_retro := direct_model_retro.
Abbreviation direct_complete_normalization := direct_model_normalization.
Abbreviation direct_complete_comparison := direct_model_comparison.
Abbreviation direct_complete_declarations := direct_model_declarations.
Abbreviation direct_complete_signatures := direct_model_signatures.
Abbreviation direct_complete_backend := direct_model_backend.
Abbreviation direct_complete_translation := direct_model_translation.
Abbreviation direct_complete_conversion := direct_model_conversion.

Arguments direct_complete_sort {cf gc pc pst Σ} _.
Arguments direct_complete_instance {cf gc pc pst Σ} _.
Arguments direct_complete_sorts {cf gc pc pst Σ} _.
Arguments direct_complete_instances {cf gc pc pst Σ} _.
Arguments direct_complete_guard {cf gc pc pst Σ} _.
Arguments direct_complete_guard_sound {cf gc pc pst Σ} _.
Arguments direct_complete_guard_total {cf gc pc pst Σ} _.

Definition direct_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ} (settings : direct_complete_settings Σ) Γ t : Type :=
  (@direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance) (trans t) = trans t) *
  direct_inference_accepts Σ Γ t
    (@template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
      settings.(direct_complete_signatures) settings.(direct_complete_backend)
      settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
      (trans t) (trans_local Γ)).

Definition direct_erasure_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} Σ Γ t (A : term) : Type :=
  forall settings : direct_complete_settings Σ, direct_ready settings Γ t.

Definition direct_complete_judgment {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} Σ Γ (j : judgment) : Type :=
  {s : sort & typing Σ Γ j.(j_typ) (tSort s) * direct_erasure_complete Σ Γ j.(j_typ) (tSort s)} *
  option_default (fun t => direct_erasure_complete Σ Γ t j.(j_typ)) j.(j_term) unit.

Lemma direct_complete_judgment_intro {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ j} :
  lift_typing_conj (typing Σ) (direct_erasure_complete Σ) Γ j -> direct_complete_judgment Σ Γ j.
Proof.
  destruct j as [[t|] A s rel]; intros [term_info [u [type_info conditions]]];
    split; [exists u; exact type_info|exact term_info.2|exists u; exact type_info|exact tt].
Qed.

Lemma direct_ready_success {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A} (settings : direct_complete_settings Σ)
    (typed : typing Σ Γ t A)
    (view : @direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance) (trans t) = trans t)
    (success : exists T, @template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
      settings.(direct_complete_signatures) settings.(direct_complete_backend)
      settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
      (trans t) (trans_local Γ) ↦ Some T) : direct_ready settings Γ t.
Proof.
  split; [exact view|].
  destruct success as [T computed].
  pose proof (correct := template_direct_model_infer_terms_view_correct
    settings.(direct_complete_model) settings.(direct_complete_sort) settings.(direct_complete_instance)
    settings.(direct_complete_sorts) settings.(direct_complete_instances)
    settings.(direct_complete_guard) settings.(direct_complete_guard_sound)
    (trans t) Γ (typing_wf_local typed)).
  rw view in correct. destruct correct as [result [executed spec]].
  pose proof (same := direct_hasdef_unique _ _ _ executed computed). subst result.
  destruct settings as [[wfΣ hInj retro hNorm hComparison declarations signature_backend backend translated conversion]
    valid_sort valid_instance sorts instances guard sound complete].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  cbn in *.
  eapply direct_erased_inference_accepts; try eassumption.
  - exists A. exact (sq typed).
  - exists T. split; assumption.
Qed.

Lemma direct_arguments_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ args Δ}
    (typed : ctx_inst (fun Γ t A => typing Σ Γ t A * direct_erasure_complete Σ Γ t A) Γ args Δ)
    (settings : direct_complete_settings Σ) : All (direct_ready settings Γ) args.
Proof.
  induction typed as [|na s A a args Δ [ha ready] tail ih|na s b A args Δ tail ih].
  - constructor.
  - constructor; [exact (ready settings)|exact ih].
  - exact ih.
Qed.

Lemma direct_ready_views {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ args} (settings : direct_complete_settings Σ)
    (ready : All (direct_ready settings Γ) args) :
  map (@direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance)) (map trans args) = map trans args.
Proof. induction ready; cbn; [reflexivity|]. now rw p.1 IHready. Qed.

Lemma direct_ready_arguments {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ args} (settings : direct_complete_settings Σ)
    (ready : All (direct_ready settings Γ) args) :
  All2 (fun a input => trans a = input.1 /\ direct_inference_accepts Σ Γ a (input.2 tt)) args
    (map (fun a => (@direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance) a,
      fun _ : unit => @template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
      settings.(direct_complete_signatures) settings.(direct_complete_backend)
        settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard) a (trans_local Γ)))
      (map trans args)).
Proof.
  induction ready; cbn; [constructor|]. constructor; [split; [symmetry; exact p.1|exact p.2]|exact IHready].
Qed.

Definition direct_complete_branch_condition {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} Σ Γ ci p ps md id ptm i cd br : Type :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (unit * ((typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 * direct_erasure_complete Σ (Γ ,,, cbty.1) br.(bbody) cbty.2) *
    (typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps) * direct_erasure_complete Σ (Γ ,,, cbty.1) cbty.2 (tSort ps)))).

Lemma direct_branches_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ ci p md id k cds brs}
    (typed : All2i (direct_complete_branch_condition Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs)
    (settings : direct_complete_settings Σ) :
  All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs *
  All (fun br => direct_ready settings (Γ ,,, inst_case_branch_context p br) br.(bbody)) brs.
Proof.
  induction typed as [k|k cd br cds brs [cache [unused [[hb body] [hT ty]]]] tail [typed ready]].
  - split; constructor.
  - split.
    + constructor; [|exact typed]. split; [exact cache|]. split; [exact (typing_wf_local hb)|split; assumption].
    + constructor; [|exact ready]. pose proof (one := body settings).
      rw case_branch_type_fst (case_branch_context_eq (p := p) cache) in one. exact one.
Qed.

Lemma direct_recursive_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ Ξ ds}
    (types : All (on_def_type (direct_complete_judgment Σ) Γ) ds)
    (bodies : All (on_def_body (direct_complete_judgment Σ) Ξ Γ) ds)
    (settings : direct_complete_settings Σ) :
  All (fun d => direct_ready settings Γ d.(dtype)) ds *
  All (fun d => direct_ready settings (Γ ,,, Ξ) d.(dbody)) ds.
Proof.
  split.
  - eapply All_impl; [exact types|]. intros d [[u [hu ready]] unused]. exact (ready settings).
  - eapply All_impl; [exact bodies|]. intros d [unused ready]. exact (ready settings).
Qed.

Definition direct_complete_recursive_inputs {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ}
    (settings : direct_complete_settings Σ) Γ (ds : list (TemplateBasicAst.def Ast.term)) :=
  map (fun d => (TemplateBasicAst.map_def
      (@direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance))
      (@direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance)) d,
    ((fun _ : unit => @template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
      settings.(direct_complete_signatures) settings.(direct_complete_backend)
      settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
      d.(TemplateBasicAst.dtype) (trans_local Γ)),
     (fun Ξ => @template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
      settings.(direct_complete_signatures) settings.(direct_complete_backend)
      settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
      d.(TemplateBasicAst.dbody) Ξ)))) ds.

Lemma direct_recursive_inputs_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ Γ Ξ ds}
    (settings : direct_complete_settings Σ)
    (types : All (fun d => direct_ready settings Γ d.(dtype)) ds)
    (bodies : All (fun d => direct_ready settings (Γ ,,, Ξ) d.(dbody)) ds) :
  let inputs := direct_complete_recursive_inputs settings Γ (map template_erased_definition ds) in
  (direct_recursive_definitions inputs = map template_erased_definition ds) *
  (All2 (fun i d => direct_inference_accepts Σ Γ d.(dtype) (i.2.1 tt)) inputs ds *
   All2 (fun i d => direct_inference_accepts Σ (Γ ,,, Ξ) d.(dbody)
     (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs ds).
Proof.
  induction ds as [|d ds ih] in types, bodies |- *.
  - split; [reflexivity|]. split; constructor.
  - depelim types. depelim bodies. destruct (ih types bodies) as [erased [type_ready body_ready]].
    split.
    + cbn [direct_complete_recursive_inputs direct_recursive_definitions map fst].
      unfold direct_recursive_definitions, direct_complete_recursive_inputs in erased.
      rw erased. f_equal.
      unfold TemplateBasicAst.map_def, template_erased_definition. cbn [TemplateBasicAst.dtype TemplateBasicAst.dbody
        TemplateBasicAst.dname TemplateBasicAst.rarg]. now rw d0.1 d1.1.
    + split; constructor; try assumption; [exact d0.2|exact d1.2].
Qed.

Ltac direct_settings :=
  intros settings; pose (config := settings);
  destruct settings as [[wfΣ' hInj retro hNorm hComparison declarations signature_backend backend translated conversion] valid_sort valid_instance sorts instances guard sound complete];
  cbv beta iota zeta delta [direct_ready direct_complete_model
    direct_model_declarations direct_model_signatures direct_model_backend
    direct_complete_declarations direct_complete_signatures direct_complete_backend
    direct_complete_sort direct_complete_instance direct_complete_guard];
  pose proof (hHeads := comparison_neutral_injectivity hComparison).

Lemma direct_erasure_complete_env {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} :
  env_prop direct_erasure_complete direct_complete_judgment (fun _ _ => unit).
Proof.
  apply typing_ind_env.
  - intros Σ wfΣ Γ j hj. exact (direct_complete_judgment_intro hj).
  - intros. exact tt.
  - intros Σ wfΣ Γ hw n decl lookup ready. direct_settings.
    split; [reflexivity|]. exists (lift0 (S n) decl.(decl_type)). split.
    + apply sq. now apply type_Rel.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      rw nth_error_map lookup. cbn [option_map trans_decl TemplateBasicAst.decl_type].
      rw trans_lift. apply hasdef_ret.
  - intros Σ wfΣ Γ hw s ready valid. direct_settings.
    split; [reflexivity|]. exists (tSort (Sort.super s)). split.
    + apply sq. now apply type_Sort.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer]. cbn [direct_complete_sort]. rw (proj2 (sorts s) valid). apply hasdef_ret.
  - intros Σ wfΣ Γ hw na A B sa sb ready hdecl [[u [hu domain]] unused] hB codomain.
    pose proof hdecl as declaration. destruct hdecl as [unused' [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    direct_settings. destruct (domain config) as [viewA acceptA]. destruct (codomain config) as [viewB acceptB].
    apply (direct_ready_success config (type_Prod Σ Γ na A B sa sb declaration hB)).
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans direct_cast_view]. now rw viewA viewB.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms]. rw viewA.
      eapply (direct_product_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion Γ na A B sa sb _ _); eassumption.
  - intros Σ wfΣ Γ hw na A b B sa sb ready hdecl [[u [hu domain]] unused] hB codomain hb bodies.
    pose proof hdecl as declaration. destruct hdecl as [unused' [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    direct_settings. destruct (domain config) as [viewA acceptA]. destruct (bodies config) as [viewb acceptb].
    apply (direct_ready_success config (type_Lambda Σ Γ na A b B sa sb declaration hB hb)).
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans direct_cast_view]. now rw viewA viewb.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms]. rw viewA.
      eapply (direct_lambda_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion Γ na A b sa _ _); eassumption.
  - intros Σ wfΣ Γ hw na b A t B sa sb ready hdecl [[u [hu domain]] values] hB codomain hb bodies.
    pose proof hdecl as declaration. destruct hdecl as [hvalue [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    direct_settings. destruct (domain config) as [viewA acceptA]. destruct (values config) as [viewb acceptb].
    destruct (bodies config) as [viewt acceptt].
    apply (direct_ready_success config (type_LetIn Σ Γ na b A t B sa sb declaration hB hb)).
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans direct_cast_view]. now rw viewA viewb viewt.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms]. rw viewA viewb.
      eapply (direct_let_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion Γ na b A t sa _ _ _); eassumption.
  - intros Σ wfΣ Γ hw f na A B sa sb a ready hdecl domain hB codomain hf heads ha arguments.
    direct_settings. destruct (heads config) as [viewf acceptf]. destruct (arguments config) as [viewa accepta].
    pose proof (ordinary := typed_function_ordinary_head wfΣ' hInj hHeads hf na sa sb A B hf).
    apply (direct_ready_success config (type_App Σ Γ f na A B sa sb a hdecl hB hf ha)).
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans]. rw (direct_view_application _ _ _ _ (erased_application_shape f) ordinary) viewf viewa. reflexivity.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans]. rw (direct_infer_application _ _ _ _ _ _ _ _ (erased_application_shape f) ordinary) viewa.
      eapply (direct_apply_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion Γ na sa sb A B f a _ _); eassumption.
  - intros Σ wfΣ Γ hw kn u decl global ready declared instance. direct_settings.
    split; [reflexivity|]. exists (decl.(cst_type)@[u]). split.
    + apply sq. eapply type_Const; eassumption.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      exact (direct_constant_complete translated valid_instance instances kn u decl declared instance).
  - intros Σ wfΣ Γ hw ind u args md id declared global ready instance typed. direct_settings.
    pose proof (readyargs := direct_arguments_ready typed config).
    assert (typedargs : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u))).
    { eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1. }
    pose proof (saturated := direct_inductive_saturated wfΣ' translated _ _ _ _ _ _ declared typedargs).
    pose proof (views := direct_ready_views config readyargs).
    pose proof (accepted := direct_inductive_application_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion
      valid_instance instances _ _ _ _ _ _ _ hw declared instance typedargs (direct_ready_arguments config readyargs)).
    apply (direct_ready_success config (type_Ind Σ Γ ind u args md id hw declared instance typedargs)).
    + destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps direct_cast_view Ast.isApp direct_global_checked_view];
        cbn [map length] in saturated; unfold direct_global_checked_view; rw saturated; [reflexivity|].
      f_equal. exact views.
    + exists (trans (tSort id.(ind_sort)@[u])).
      destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps template_direct_infer_terms Ast.isApp direct_global_infer];
        cbn [map length] in saturated; try unfold direct_global_infer; rw saturated; exact accepted.
  - intros Σ wfΣ Γ hw ind k u args md id cd declared global ready instance typed. direct_settings.
    pose proof (readyargs := direct_arguments_ready typed config).
    assert (typedargs : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u))).
    { eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1. }
    pose proof (saturated := direct_constructor_saturated wfΣ' translated _ _ _ _ _ _ _ _ declared instance typedargs).
    pose proof (views := direct_ready_views config readyargs).
    pose proof (accepted := direct_constructor_application_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion
      valid_instance instances _ _ _ _ _ _ _ _ _ hw declared instance typedargs (direct_ready_arguments config readyargs)).
    apply (direct_ready_success config (type_Construct Σ Γ ind k u args md id cd hw declared instance typedargs)).
    + destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps direct_cast_view Ast.isApp direct_global_checked_view];
        cbn [map length] in saturated; unfold direct_global_checked_view; rw saturated; [reflexivity|].
      f_equal. exact views.
    + exists (trans (cstr_node_type ind md cd u args)).
      destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps template_direct_infer_terms Ast.isApp direct_global_infer];
        cbn [map length] in saturated; try unfold direct_global_infer; rw saturated; exact accepted.
  - intros Σ wfΣ Γ hw ci p c brs indices ps md id declared global ready npars names predctx
      predicate instance hwPred hret returns pred_ready elimination relevance typed_args hc scrutinees
      finite ptm wfBrs typed_brs eta index_equal sort_equal hresult results.
    subst indices ps. direct_settings.
    assert (typedargs : ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))).
    { eapply ctx_inst_impl; [exact typed_args|]. intros t A pair. exact pair.1. }
    assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p)).
    { constructor; assumption || reflexivity. }
    destruct (direct_branches_ready typed_brs config) as [typedBranches readyBranches].
    assert (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs).
    { constructor; assumption. }
    pose proof (allargs := direct_arguments_ready typed_args config).
    destruct (All_app allargs) as [readyparams readyindices].
    pose proof (viewparams := direct_ready_views config readyparams).
    pose proof (viewindices := direct_ready_views config readyindices).
    destruct (returns config) as [viewreturn acceptreturn].
    destruct (scrutinees config) as [viewc acceptc].
    assert (viewbranches : map (Ast.map_branch (direct_cast_view declarations valid_instance))
      (map template_erased_branch brs) = map template_erased_branch brs).
    { clear -readyBranches. induction readyBranches; [reflexivity|]. cbn [map]. unfold Ast.map_branch, template_erased_branch. cbn [Ast.bbody Ast.bcontext].
      pose proof p0.1 as viewx. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance] in viewx.
      rw viewx. f_equal. exact IHreadyBranches. }
    assert (source : typing Σ Γ (tCase ci p c brs)
      (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
    { eapply type_Case; eassumption. }
    apply (direct_ready_success config source).
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view
        Ast.map_predicate Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst].
      unfold Ast.map_predicate. cbn [Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst option_map].
      rw viewparams viewindices viewreturn viewc.
      change (Ast.tCase ci (template_erased_predicate p) (trans c)
        (map (Ast.map_branch (direct_cast_view declarations valid_instance)) (map template_erased_branch brs)) = trans (tCase ci p c brs)).
      now rw viewbranches.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard
        trans template_direct_infer_terms Ast.map_predicate Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst].
      unfold Ast.map_predicate. cbn [Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst option_map].
      rw viewparams viewindices viewreturn viewc.
      eexists. eapply (direct_case_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion valid_instance instances
        Γ ci p c brs md id); try eassumption.
      * pose proof (arguments := direct_ready_arguments config allargs).
        rw !map_app in arguments. exact arguments.
      * clear -readyBranches. induction readyBranches; [constructor|]. cbn [map]. constructor; [|exact IHreadyBranches].
        split; [|exact p0.2]. cbn [fst]. unfold Ast.map_branch, template_erased_branch. cbn [Ast.bbody Ast.bcontext]. now rw p0.1.
  - intros Σ wfΣ Γ hw p c u md id cd pd declared args s global ready instance hc scrutinees
      count typed_args hT types sorts_equal. direct_settings.
    destruct (scrutinees config) as [viewc acceptc].
    apply (direct_ready_success config (type_Proj Σ Γ p c u md id cd pd args s declared instance hc count
      ltac:(eapply ctx_inst_impl; [exact typed_args|]; intros t A pair; exact pair.1) hT sorts_equal)).
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view]. now rw viewc.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard
        trans template_direct_infer_terms]. rw viewc.
      eapply (direct_projection_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion Γ p c u args md id cd pd); eassumption.
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked
      obligations obligations_ready.
    direct_settings.
    destruct (direct_recursive_ready type_ready body_ready config) as [readyTypes readyBodies].
    destruct (direct_recursive_inputs_ready config readyTypes readyBodies) as [erased [acceptedTypes acceptedBodies]].
    apply (direct_ready_success config (type_Fix Σ Γ ds n decl hw guarded lookup types bodies checked obligations)).
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view].
      f_equal. unfold direct_recursive_definitions, direct_complete_recursive_inputs in erased.
      rw map_map in erased. exact erased.
    + change (exists T, direct_recursive declarations (template_universes Σ) guard (trans_local Γ) false
        (direct_complete_recursive_inputs config Γ (map template_erased_definition ds)) n ↦ Some T).
      exists (trans decl.(dtype)).
      eapply (direct_recursive_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion guard complete Γ false _ ds n decl);
        try eassumption.
      split; assumption.
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked.
    direct_settings.
    destruct (direct_recursive_ready type_ready body_ready config) as [readyTypes readyBodies].
    destruct (direct_recursive_inputs_ready config readyTypes readyBodies) as [erased [acceptedTypes acceptedBodies]].
    apply (direct_ready_success config (type_CoFix Σ Γ ds n decl hw guarded lookup types bodies checked)).
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view].
      f_equal. unfold direct_recursive_definitions, direct_complete_recursive_inputs in erased.
      rw map_map in erased. exact erased.
    + change (exists T, direct_recursive declarations (template_universes Σ) guard (trans_local Γ) true
        (direct_complete_recursive_inputs config Γ (map template_erased_definition ds)) n ↦ Some T).
      exists (trans decl.(dtype)).
      eapply (direct_recursive_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion guard complete Γ true _ ds n decl);
        try eassumption.
      split; assumption.
  - intros Σ wfΣ Γ wfΓ p c cd _ hc hd hinv hyps hypsP. direct_settings.
    pose proof (hc' := hc). unfold primitive_constant in hc'.
    destruct p as [tag m]; destruct m as [i|fl|st|a]; cbn in hc'.
    1: { apply (direct_ready_success config (type_Prim Σ Γ (primInt; primIntModel i) c cd wfΓ hc hd hinv hyps)); [reflexivity|].
      exists (trans (prim_type (primInt; primIntModel i) c)). cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      try change (trans (tPrim (primInt; primIntModel i))) with (Ast.tInt i). try change (trans_prim trans (primInt; primIntModel i)) with (Ast.tInt i).
      cbn [template_direct_infer_terms template_direct_infer]. unfold direct_scalar_literal.
      try rw template_universes_retroknowledge. rw hc'. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd). rw prim_type_equation_1. apply hasdef_ret. }
    1: { apply (direct_ready_success config (type_Prim Σ Γ (primFloat; primFloatModel fl) c cd wfΓ hc hd hinv hyps)); [reflexivity|].
      exists (trans (prim_type (primFloat; primFloatModel fl) c)). cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      try change (trans (tPrim (primFloat; primFloatModel fl))) with (Ast.tFloat fl). try change (trans_prim trans (primFloat; primFloatModel fl)) with (Ast.tFloat fl).
      cbn [template_direct_infer_terms template_direct_infer]. unfold direct_scalar_literal.
      try rw template_universes_retroknowledge. rw hc'. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd). rw prim_type_equation_2. apply hasdef_ret. }
    1: { apply (direct_ready_success config (type_Prim Σ Γ (primString; primStringModel st) c cd wfΓ hc hd hinv hyps)); [reflexivity|].
      exists (trans (prim_type (primString; primStringModel st) c)). cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      try change (trans (tPrim (primString; primStringModel st))) with (Ast.tString st). try change (trans_prim trans (primString; primStringModel st)) with (Ast.tString st).
      cbn [template_direct_infer_terms template_direct_infer]. unfold direct_scalar_literal.
      try rw template_universes_retroknowledge. rw hc'. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd). rw prim_type_equation_3. apply hasdef_ret. }
    depelim hypsP.
    destruct (hty config) as [viewA acceptA]. destruct (hdef config) as [viewd acceptd].
    cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard] in viewA, viewd, acceptA, acceptd.
    match type of viewA with map ?view _ = _ => assert (viewxs : map view (map trans a.(array_value)) = map trans a.(array_value)) | ?view _ = _ => assert (viewxs : map view (map trans a.(array_value)) = map trans a.(array_value)) end.
    { induction hvalue as [|x xs px pxs IH]; cbn [map]; [reflexivity|].
      pose proof (e := fst (px config)). cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard] in e. rw e IH. reflexivity. }
    apply (direct_ready_success config (type_Prim Σ Γ _ c cd wfΓ hc hd hinv hyps)).
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans].
      change (trans_prim trans (primArray; primArrayModel a)) with (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type))).
      cbn [direct_cast_view]. rw viewA viewd viewxs. reflexivity.
    + cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans].
      change (trans_prim trans (primArray; primArrayModel a)) with (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type))).
      cbn [template_direct_infer_terms]. rw viewA.
      exists (trans (prim_type (primArray; primArrayModel a) c)).
      refine (direct_array_literal_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion valid_sort sorts Γ a c cd _ _ _ hc hd hyps acceptA acceptd _).
      clear viewxs. induction hvalue as [|x0 xs0 px0 pxs0 IHw]; cbn [map]; [constructor|]. constructor; [|exact IHw].
      pose proof (e := snd (px0 config)). cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard] in e. exact e.
  - intros Σ wfΣ Γ hw t A B s ready ht accepted hB types conv. exact accepted.
Qed.

Theorem template_direct_infer_terms_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  direct_ready settings Γ t.
Proof.
  exact (env_prop_typing direct_erasure_complete_env Σ settings.(direct_complete_environment)
    Γ t A typed settings).
Qed.


Corollary direct_cast_view_typed_erasure {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  @direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance) (trans t) = trans t.
Proof. exact (template_direct_infer_terms_complete settings typed).1. Qed.

(** The inferred type need not reproduce the source's annotations, but it is
    a type of that very source term, and is convertible to its assigned type. *)
Corollary template_direct_infer_terms_complete_conversion {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  exists T s,
    @template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
      settings.(direct_complete_signatures) settings.(direct_complete_backend)
      settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
      (trans t) (trans_local Γ) ↦ Some (trans T) /\
    ∥ typing Σ Γ t T ∥ /\ ∥ cumulSpec0 typing Σ Γ Conv T A (tSort s) ∥.
Proof.
  destruct (template_direct_infer_terms_complete settings typed).2 as [T [[inferred] computed]].
  destruct (annotated_typing_boundary (wfΣ := settings.(direct_complete_environment)) inferred) as [s sorted].
  exists T, s. split; [exact computed|]. split; [exact (sq inferred)|].
  exact (sq (ComputationalSoundness.typing_types_comparison settings.(direct_complete_environment) inferred typed sorted)).
Qed.

Section PublicCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Local Definition public_direct_settings : direct_complete_settings Σ := {|
  direct_complete_model := completed_direct_check_model wfΣ hInj hHeads hNorm hComparison declarations translated;
  direct_complete_sort := valid_sort;
  direct_complete_instance := direct_instanceb (global_ext_levels Σ) Σ;
  direct_complete_sorts := sorts;
  direct_complete_instances := direct_instanceb_spec _ _;
  direct_complete_guard := guard;
  direct_complete_guard_sound := sound_guard;
  direct_complete_guard_total := complete_guard
|}.

Theorem infer_template_direct_guarded_complete Γ t A
    (typed : typing Σ Γ t A)
    (certificate : direct_guarded_certificate declarations (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard (trans_local Γ)) :
  exists T s,
    infer_template_direct_guarded declarations (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
      (trans t) (trans_local Γ) certificate = Some (trans T) /\
    ∥ typing Σ Γ t T ∥ /\ ∥ cumulSpec0 typing Σ Γ Conv T A (tSort s) ∥.
Proof.
  destruct (template_direct_infer_terms_complete_conversion public_direct_settings typed)
    as [T [s [computed spec]]].
  exists T, s. split; [|exact spec].
  unfold infer_template_direct_guarded. match goal with |- value _ ?d = _ => generalize d end. rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). intro h.
  exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
End PublicCompleteness.
