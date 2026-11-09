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
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateConversionAgreements TemplateDirectCheck TemplateDirectCheckApplication TemplateAnnotationSearch.
Import TemplateDirectConversionModel TemplateStaged.
Import Util Partial.
Import Equations.
Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICRaiseJoin PCUICArityRaise PCUICErasureNormalDeterminism.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations.
From MetaRocq.SafeChecker Require TemplateConversionSplitInferred.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Completeness invariant (TO_REVIEW note 64): for a typed [t : A], the
    inference on [trans t] returns [trans B] for a sorted [B] raising to [A]. *)
Definition direct_inference_accepts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} Σ Γ t
    (inferred : partial (option Ast.term)) : Prop :=
  exists A B s, ∥ typing Σ Γ t A * typing Σ Γ B (tSort s) * PCUICArityRaise.Raise Σ Γ B A ∥ /\
    inferred ↦ Some (trans B).

(** A checker accepts [t] when it accepts [trans t] against the translation
    of every sorted type of [t]. *)
Definition direct_check_accepted {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} Σ Γ t
    (checker : Ast.term -> partial (option unit)) : Prop :=
  forall A s, typing Σ Γ t A -> typing Σ Γ A (tSort s) -> checker (trans A) ↦ Some tt.

Section Acceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

(** A type chaining to a sort exposes that sort. *)
Lemma direct_head_sort_accepts Γ X sx a
    (sortedX : typing Σ Γ X (tSort sx)) (chain : Chain Σ Γ X (tSort a)) :
  exists a', direct_head declarations universes (trans_local Γ) (trans X) ↦ Some (Ast.tSort a') /\
    compare_sort Σ Conv a' a /\ wf_sort Σ a'.
Proof using All.
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ X sx sortedX)
    as [H [exposed [[[typedH converted] normal]]]].
  pose proof (ch := PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym
    (PCUICConversionChain.chain_cons (sx; converted) (PCUICConversionChain.chain_nil Σ Γ H))) chain).
  pose proof (chc := PCUICConversionChain.chain_trans
    (PCUICConversionChain.chain_sym (PCUICRaiseJoin.lift_core_chain typedH)) ch).
  destruct (PCUICRaiseJoin.lift_core_typing typedH) as [s1 h1].
  destruct (PCUICErasureNormalDeterminism.whnf_lift_core normal) as [wh1 nu1].
  pose proof (cls := PCUICRaiseJoin.chain_to_sort_head wfΣ hNorm hInj h1 wh1 nu1 chc).
  destruct (PCUICChainCollapse.lift_core H) eqn:core; try discriminate cls.
  match type of core with _ = tSort ?x => rename x into s0 end.
  assert (shape : trans H = Ast.tSort s0).
  { transitivity (trans (PCUICChainCollapse.lift_core H)); [now destruct H|now rewrite core]. }
  try rewrite core in chc; try rewrite core in h1.
  pose proof (e := PCUICArityRaise.chain_sorts wfΣ hNorm hInj (typing_wf_local h1)
    (typing_sort_wf wfΣ h1) chc).
  exists s0. split; [unfold direct_head; now rewrite -shape|].
  split; [exact e|exact (typing_sort_wf wfΣ h1)].
Qed.

(** The fallback check accepts an inferred type chaining to the expected
    one, or raising to an expected type that chains to a sort. *)
Lemma direct_check_raise_accepts Γ B A sB s inferred
    (sortedB : typing Σ Γ B (tSort sB)) (sorted : typing Σ Γ A (tSort s))
    (raised : PCUICArityRaise.Raise Σ Γ B A)
    (shape : ∥ Chain Σ Γ B A ∥ \/ exists a, ∥ Chain Σ Γ A (tSort a) ∥)
    (executed : inferred ↦ Some (trans B)) :
  direct_check declarations universes (trans_local Γ) inferred (trans A) ↦ Some tt.
Proof using All.
  destruct shape as [[chBA]|[a [cA]]].
  - destruct (direct_head_total wfΣ hInj hNorm hComparison translated conversion _ _ _ sortedB)
      as [HB [exposedB [[typedHB convB]]]].
    destruct (direct_head_total wfΣ hInj hNorm hComparison translated conversion _ _ _ sorted)
      as [HA [exposedA [[typedHA convA]]]].
    unfold direct_check. eapply direct_bind_some; [exact executed|].
    eapply direct_bind_some; [exact exposedB|].
    eapply direct_bind_some; [exact exposedA|].
    assert (generic : direct_bind (infer_template_backend_conversion declarations universes
        (trans_local Γ) (trans B) (trans A)) (fun answer => p_ret (if answer then Some tt else None)) ↦ Some tt).
    { destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
        sortedB sorted) as [answer [compared agrees]].
      rewrite (proj2 agrees (sq chBA)) in compared.
      eapply direct_bind_some; [exact compared|apply hasdef_ret]. }
    destruct (trans HB) eqn:eb; try exact generic.
    destruct (trans HA) eqn:ea; try exact generic.
    apply template_trans_sort_inv in eb, ea.
    pose proof (cB := chain_trans (chain_cons (sB; convB) (chain_nil Σ Γ HB))
      (direct_chain_surface_core Γ HB sB typedHB)).
    pose proof (cA := chain_trans (chain_cons (s; convA) (chain_nil Σ Γ HA))
      (direct_chain_surface_core Γ HA s typedHA)).
    rewrite eb in cB. rewrite ea in cA.
    pose proof (cs := chain_trans (chain_trans (chain_sym cB) chBA) cA).
    destruct (source_surface_core_typing_sort typedHB) as [sb hb]. rewrite eb in hb.
    pose proof (e := PCUICArityRaise.chain_sorts wfΣ hNorm hInj (typing_wf_local hb)
      (typing_sort_wf wfΣ hb) cs).
    rewrite (TemplateConversionSplitInferred.TemplateConversionTwoContextsInferredTotal.template_sort_leq_complete _ _ (eq_leq_sort _ _ e)).
    apply hasdef_ret.
  - pose proof (wΓ := typing_wf_local sorted).
    destruct (direct_head_sort_accepts Γ A s a sorted cA) as [a' [exposedA [ea _]]].
    destruct (PCUICArityRaise.chain_target_sorted_any wfΣ cA s sorted) as [sa ha].
    pose proof (wa := typing_sort_wf wfΣ ha).
    destruct (PCUICArityRaise.raise_to_sort wfΣ hNorm hInj wΓ wa
      (PCUICArityRaise.raise_chain_right Σ raised cA)) as [b [cB lb]].
    destruct (direct_head_sort_accepts Γ B sB b sortedB cB) as [b' [exposedB [eb _]]].
    assert (l : leq_sort (global_ext_constraints Σ) b' a').
    { transitivity b; [now apply eq_leq_sort|]. transitivity a; [exact lb|].
      apply eq_leq_sort. now symmetry. }
    unfold direct_check. eapply direct_bind_some; [exact executed|].
    eapply direct_bind_some; [exact exposedB|].
    eapply direct_bind_some; [exact exposedA|].
    cbv beta iota. rewrite (TemplateConversionSplitInferred.TemplateConversionTwoContextsInferredTotal.template_sort_leq_complete _ _ l).
    apply hasdef_ret.
Qed.

Lemma direct_sort_accepts Γ t s inferred
    (typed : typing Σ Γ t (tSort s))
    (accepted : direct_inference_accepts Σ Γ t inferred) :
  exists r, direct_sort declarations universes (trans_local Γ) inferred ↦ Some r /\
    leq_sort (global_ext_constraints Σ) r s /\ wf_sort Σ r.
Proof using All.
  destruct accepted as [A [B [sB [[[[typedA sortedB] raised]] executed]]]].
  pose proof (wΓ := typing_wf_local typed).
  pose proof (chA := typing_unique wfΣ _ _ _ _ typedA typed).
  destruct (PCUICArityRaise.raise_to_sort wfΣ hNorm hInj wΓ (typing_wf_sort wfΣ typed)
    (PCUICArityRaise.raise_chain_right Σ raised chA)) as [b [cB lb]].
  destruct (direct_head_sort_accepts Γ B sB b sortedB cB) as [b' [exposedB [eb wb]]].
  exists b'. split; [|split; [|exact wb]].
  - unfold direct_sort. eapply direct_bind_some; [exact executed|].
    eapply direct_bind_some; [exact exposedB|apply hasdef_ret].
  - transitivity b; [now apply eq_leq_sort|exact lb].
Qed.

Lemma direct_arguments_accepts Γ Δ subs args inputs
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (typed : ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ))
    (accepted : All2 (fun arg input => trans arg = input.1 /\
      direct_check_accepted Σ Γ arg input.2) args inputs) :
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
    + exact (accepted_head _ _ t0 sorted).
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
      direct_check_accepted Σ Γ arg input.2) args inputs) :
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
      direct_check_accepted Σ Γ arg input.2) args inputs) :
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
Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBidirectional TemplateCaseTyping TemplateAnnotationSearch TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations.
Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
Import Util Partial.
Import Equations.
Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICAnnotatedCumulTyping.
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
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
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

(** * TemplateDirectCheckAcceptanceHelpers *)
Set Default Goal Selector "1".
(** * Completeness of direct Template inference *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICAlphaAdmissible PCUICCases PCUICEquality.
Import PCUICClosedTyp PCUICInstTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversionEnvironmentModel TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateConversionAgreements TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateAnnotationSearch TemplateRecursiveTyping TemplateRecovery TemplateCheckCompleteness.
Import TemplateDirectConversionModel TemplateStaged.
Import Util Partial.
Import Equations.
Import ssreflect ssrbool Lia.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains.
From MetaRocq.PCUIC Require PCUICSubstitution PCUICSubslet PCUICAnnotatedProjection.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalStructuralComplete PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICProjectionRetyping.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma direct_spine_app declarations universes
    `{backend : template_split_backend declarations universes} Γ first last inferred :
  direct_spine declarations universes Γ (first ++ last) inferred =
  direct_spine declarations universes Γ last
    (direct_spine declarations universes Γ first inferred).
Proof. induction first as [|[a infer] rest ih] in inferred |- *; cbn; auto. Qed.

Section Acceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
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
  direct_inference_accepts Σ Γ (tProd na sa sb A B)
    (direct_product declarations universes (trans_local Γ) na (trans A) domain codomain).
Proof using All.
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedB acceptedB)
    as [sb' [readB [lb wb]]].
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  pose proof (wΓ := typing_wf_local typedA).
  exists (tSort (Sort.sort_of_product sa sb)), (tSort (Sort.sort_of_product sa' sb')),
    (Sort.super (Sort.sort_of_product sa' sb')).
  split.
  - apply sq. split; [split|].
    + apply type_Prod; [|exact typedB].
      split; [exact tt|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    + exact (type_Sort _ _ _ wΓ (wf_sort_product wa wb)).
    + eapply PCUICArityRaise.raise_sort; [apply chain_nil|apply chain_nil| |].
      * exact (wf_sort_product (typing_wf_sort wfΣ typedA) (typing_wf_sort wfΣ typedB)).
      * exact (leq_sort_product_mon _ _ _ _ _ la lb).
  - unfold direct_product. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact readB|apply hasdef_ret].
Qed.

Lemma direct_lambda_accepts Γ na A b B sa sb domain body
    (typedA : typing Σ Γ A (tSort sa))
    (sortedB : typing Σ (Γ ,, vass na sa A) B (tSort sb))
    (typedb : typing Σ (Γ ,, vass na sa A) b B)
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (acceptedA : direct_inference_accepts Σ Γ A domain)
    (acceptedb : direct_inference_accepts Σ (Γ ,, vass na sa A) b (body tt)) :
  direct_inference_accepts Σ Γ (tLambda na sa sb A B b)
    (direct_lambda declarations universes (trans_local Γ) na (trans A) domain body).
Proof using All.
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  destruct acceptedb as [Ab [Bb [sBb [[[[typedAb sortedBb] raised]] readb]]]].
  pose proof (raisedB := PCUICArityRaise.raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ typedAb typedb)).
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  assert (lt : lift_typing typing Σ Γ (j_vass_s na A sa)).
  { split; [exact tt|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel]. }
  exists (tProd na sa sb A B), (tProd na sa sBb A Bb),
    (Sort.sort_of_product sa sBb).
  split.
  - apply sq. split; [split|].
    + apply type_Lambda; [exact lt|exact sortedB|exact typedb].
    + apply type_Prod; [exact lt|exact sortedBb].
    + exact (PCUICArityRaise.raise_prod Σ Γ _ _ na sa sBb A Bb na sa sb A B
        (chain_nil _ _ _) (chain_nil _ _ _) (chain_nil _ _ _) raisedB).
  - unfold direct_lambda. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact readb|apply hasdef_ret].
Qed.

Lemma direct_let_accepts Γ na b A t B sa sB declared_type bound body
    (typedA : typing Σ Γ A (tSort sa)) (typedb : typing Σ Γ b A)
    (sortedB : typing Σ (Γ ,, vdef na sa b A) B (tSort sB))
    (typedt : typing Σ (Γ ,, vdef na sa b A) t B)
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (acceptedA : direct_inference_accepts Σ Γ A declared_type)
    (acceptedb : direct_check_accepted Σ Γ b bound)
    (acceptedt : direct_inference_accepts Σ (Γ ,, vdef na sa b A) t (body tt)) :
  direct_inference_accepts Σ Γ (tLetIn na sa b A t B)
    (direct_let declarations universes (trans_local Γ) na (trans b) (trans A)
      declared_type bound body).
Proof using All.
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  destruct acceptedt as [At [Bt [sBt [[[[typedAt sortedBt] raised]] readt]]]].
  pose proof (raisedB := PCUICArityRaise.raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ typedAt typedt)).
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  exists (B {0 := b}), (Bt {0 := b}), sBt.
  split.
  - apply sq. split; [split|].
    + eapply type_LetIn; [|exact sortedB|exact typedt].
      split; [exact typedb|]. exists sa. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
    + exact (PCUICSubstitution.substitution_let sortedBt).
    + exact (PCUICArityRaise.raise_substitution wfΣ (Γ' := [vdef na sa b A]) (Δ := [])
        (PCUICSubslet.subslet_def_tip typedb) raisedB).
  - unfold direct_let. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact (acceptedb _ _ typedb typedA)|].
    eapply direct_bind_some; [exact readt|]. cbn [trans]. rw trans_subst. apply hasdef_ret.
Qed.

Lemma direct_check_all_accepts Γ A s (sorted : typing Σ Γ A (tSort s)) :
  forall xs values,
    All2 (fun x v => typing Σ Γ x A × direct_check_accepted Σ Γ x v) xs values ->
    direct_check_all values (trans A) ↦ Some tt.
Proof using All.
  intros xs values walk.
  induction walk as [|x v xs values [typed accepted] _ IH]; cbn [direct_check_all].
  - apply hasdef_ret.
  - eapply direct_bind_some; [exact (accepted _ _ typed sorted)|exact IH].
Qed.

Lemma direct_array_literal_accepts (valid_sort : sort -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ a c cd typeof default values
    (hc : primitive_constant Σ primArray = Some c) (hd : declared_constant Σ c cd)
    (hyps : primitive_typing_hyps typing Σ Γ (primArray; primArrayModel a))
    (acceptedA : direct_check_accepted Σ Γ a.(array_type) typeof)
    (acceptedd : direct_check_accepted Σ Γ a.(array_default) default)
    (acceptedxs : All2 (fun x v => direct_check_accepted Σ Γ x v) a.(array_value) values) :
  direct_array_literal declarations universes valid_sort a.(array_universe) (trans a.(array_type)) typeof default values
    ↦ Some (trans (prim_type (primArray; primArrayModel a) c)).
Proof using All.
  depelim hyps.
  unfold direct_array_literal.
  try rw template_universes_retroknowledge.
  unfold primitive_constant in hc. cbn in hc. rw hc.
  rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd).
  rw (proj2 (valid_sort_spec (sType a.(array_universe))) wfl).
  eapply direct_bind_some.
  { exact (acceptedA _ _ hty (type_Sort _ _ (sType a.(array_universe)) (typing_wf_local hty) wfl)). }
  eapply direct_bind_some.
  { exact (acceptedd _ _ hdef hty). }
  eapply direct_bind_some.
  { exact (direct_check_all_accepts _ _ _ hty _ _ (All2_All_mix_left hvalue acceptedxs)). }
  rw prim_type_equation_4. cbn zeta. cbn [trans]. apply hasdef_ret.
Qed.

(** The product view of a type raising to a product exposes a product
    raising to it. *)
Lemma direct_product_view_accepts Γ X sX na sa sb A B sP
    (sortedX : typing Σ Γ X (tSort sX))
    (sortedP : typing Σ Γ (tProd na sa sb A B) (tSort sP))
    (raised : PCUICArityRaise.Raise Σ Γ X (tProd na sa sb A B)) :
  exists na' sa' sb' A' B' sH,
    (direct_product_view declarations universes (trans_local Γ) (trans X)
      ↦ Some (Ast.tProd na' (trans A') (trans B'))) /\
    ∥ typing Σ Γ (tProd na' sa' sb' A' B') (tSort sH) *
      PCUICArityRaise.Raise Σ Γ (tProd na' sa' sb' A' B') (tProd na sa sb A B) ∥.
Proof using All.
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ X sX sortedX)
    as [H [exposed [[[typedH converted] normal]]]].
  pose proof (wΓ := typing_wf_local sortedX).
  destruct (trans X) eqn:shape.
  all: try (pose proof (raisedH := PCUICArityRaise.raise_chain_left Σ
      (chain_sym (chain_cons (sX; converted) (chain_nil Σ Γ H))) raised);
    destruct (PCUICArityRaise.raise_prod_target wfΣ hNorm hInj typedH normal raisedH)
      as (na' & sa' & sb' & A' & B' & ->);
    exists na', sa', sb', A', B', sX; split; [exact exposed|apply sq; split; [exact typedH|exact raisedH]]).
  destruct (template_trans_product_inv _ _ _ _ shape) as [sa' [sb' [A' [B' [[core eA] eB]]]]].
  destruct (source_surface_core_typing_sort sortedX) as [sc hcore]. rewrite core in hcore.
  pose proof (chc := direct_chain_surface_core Γ X sX sortedX).
  rewrite core in chc.
  exists na0, sa', sb', A', B', sc. split; [cbn; now rewrite eA eB|]. apply sq. split; [exact hcore|].
  exact (PCUICArityRaise.raise_chain_left Σ (chain_sym chc) raised).
Qed.

Lemma direct_apply_accepts Γ na sa sb A B f a inferred argument
    (typedf : typing Σ Γ f (tProd na sa sb A B)) (typeda : typing Σ Γ a A)
    (acceptedf : direct_inference_accepts Σ Γ f inferred)
    (accepteda : direct_check_accepted Σ Γ a argument) :
  direct_inference_accepts Σ Γ (tApp na sa sb A B f a)
    (direct_apply declarations universes (trans_local Γ) (trans a) inferred argument).
Proof using All.
  destruct acceptedf as [Af [Bf [sBf [[[[typedAf sortedBf] raised]] readf]]]].
  pose proof (raisedP := PCUICArityRaise.raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ typedAf typedf)).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedf) as [sp sortedP].
  destruct (direct_product_view_accepts Γ Bf sBf na sa sb A B sp sortedBf sortedP raisedP)
    as (na' & sa' & sb' & A' & B' & sH & runH & [[sortedH raisedH]]).
  destruct (PCUICArityRaise.raise_prod_inv wfΣ hNorm hInj sortedH sortedP raisedH) as [cAA' codomains].
  pose proof (typeda' := PCUICChainCollapse.chain_retype wfΣ cAA' typeda).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typeda') as [sA' typedA'].
  destruct (inversion_tProd sortedP) as [domain sortedB].
  destruct (inversion_tProd sortedH) as [domain' sortedB'].
  exists (B {0 := a}), (B' {0 := a}), sb'. split.
  - apply sq. split; [split|].
    + eapply type_App; [exact domain|exact sortedB|exact typedf|exact typeda].
    + exact (PCUICSubstitution.substitution0 sortedB' typeda').
    + exact (codomains a typeda).
  - unfold direct_apply, direct_application.
    eapply direct_bind_some; [|cbn; rw trans_subst; apply hasdef_ret].
    eapply direct_bind_some; [exact readf|].
    eapply direct_bind_some; [exact runH|]. cbv beta iota.
    eapply direct_bind_some; [exact (accepteda _ _ typeda' typedA')|apply hasdef_ret].
Qed.

Lemma direct_projection_accepts Γ p u args s c md id cd pd inferred
    (declared : declared_projection Σ p md id cd pd)
    (typedc : typing Σ Γ c (tInd p.(proj_ind) u args))
    (typed : typing Σ Γ (tProj p u args s c) (subst0 (c :: List.rev args) pd.(proj_type)@[u]))
    (sorted : typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s))
    (accepted : direct_inference_accepts Σ Γ c inferred) :
  direct_inference_accepts Σ Γ (tProj p u args s c)
    (direct_projection declarations universes (trans_local Γ) p (trans c) inferred).
Proof using All.
  destruct accepted as [Ac [X [sx [[[[typedAc sortedX] raisedc]] readc]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedc) as [si sortedI].
  pose proof (raisedI := PCUICArityRaise.raise_chain_right Σ raisedc (typing_unique wfΣ _ _ _ _ typedAc typedc)).
  pose proof (cXI := PCUICArityRaise.raise_ind_chain wfΣ hNorm hInj sortedI raisedI).
  pose proof (inferredc := PCUICChainCollapse.chain_retype wfΣ (chain_sym cXI) typedc).
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ X sx sortedX)
    as [H [exposed [[[typedH converted] normal]]]].
  pose proof (cIH := chain_trans (typing_unique wfΣ _ _ _ _ typedc inferredc)
    (chain_cons (sx; converted) (chain_nil Σ Γ H))).
  pose proof (chain_trans cIH (PCUICRaiseJoin.lift_core_chain typedH)) as cIC.
  destruct (PCUICRaiseJoin.lift_core_typing typedH) as [sc typedC].
  destruct (PCUICErasureNormalDeterminism.whnf_lift_core normal) as [whC nuC].
  pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortedI
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC cIC).
  depelim la.
  lazymatch goal with h : context [PCUICChainCollapse.lift_core (PCUICChainCollapse.lift_core H)] |- _ =>
    rename h into convIC end.
  rewrite (PCUICErasureNormalDeterminism.not_up_core nuC) in convIC.
  cbn [PCUICChainCollapse.lift_core] in convIC.
  destruct (type_ctor_inj_ind_left hInj Γ Conv p.(proj_ind) u args _ si sc _
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC sortedI typedC convIC)
    as [v [bs [md' [id' [shape [declared' [cons [cons' [instances arguments]]]]]]]]].
  pose proof (exposedc := PCUICChainCollapse.chain_retype wfΣ cIC typedc).
  rewrite shape in exposedc.
  destruct (PCUICProjectionRetyping.projection_retyping_sorted wfΣ hNorm hInj typed sorted declared exposedc)
    as [retyped sortedB].
  assert (eH : trans H = trans (tInd p.(proj_ind) v bs)).
  { rewrite <- shape. destruct H; reflexivity. }
  rewrite eH in exposed. clear eH shape.
  assert (count : #|args| = md.(ind_npars)).
  { destruct (inversion_tProj typed) as [md0 [id0 [cd0 [pd0 [declared0 [_ [_ [count0 _]]]]]]]].
    destruct (PCUICAnnotatedProjection.annotated_projection_unique (wfΣ := wfΣ) declared declared0) as [-> _]. exact count0. }
  assert (count' : #|bs| = md.(ind_npars)).
  { assert (sizes : #|args| = #|bs|) by (clear -arguments; induction arguments; cbn; congruence). lia. }
  exists (subst0 (c :: List.rev args) pd.(proj_type)@[u]), (subst0 (c :: List.rev bs) pd.(proj_type)@[v]), s.
  split.
  - apply sq. split; [split|]; [exact typed|exact sortedB|].
    exact (PCUICArityRaise.raise_chain_left Σ (typing_unique wfΣ _ _ _ _ retyped typed)
      (PCUICArityRaise.raise_refl Σ Γ _)).
  - unfold direct_projection. eapply direct_bind_some; [exact readc|].
    eapply direct_bind_some; [exact exposed|].
    rw (direct_projection_result_complete translated _ _ _ _ _ _ _ _ declared count').
    apply hasdef_ret.
Qed.

(** The projection's inferred type is a type of the projection. *)
Lemma direct_projection_exact Γ p u args s c md id cd pd inferred
    (declared : declared_projection Σ p md id cd pd)
    (typedc : typing Σ Γ c (tInd p.(proj_ind) u args))
    (typed : typing Σ Γ (tProj p u args s c) (subst0 (c :: List.rev args) pd.(proj_type)@[u]))
    (sorted : typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s))
    (accepted : direct_inference_accepts Σ Γ c inferred) :
  exists B, ∥ typing Σ Γ (tProj p u args s c) B ∥ /\
    direct_projection declarations universes (trans_local Γ) p (trans c) inferred ↦ Some (trans B).
Proof using All.
  destruct accepted as [Ac [X [sx [[[[typedAc sortedX] raisedc]] readc]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedc) as [si sortedI].
  pose proof (raisedI := PCUICArityRaise.raise_chain_right Σ raisedc (typing_unique wfΣ _ _ _ _ typedAc typedc)).
  pose proof (cXI := PCUICArityRaise.raise_ind_chain wfΣ hNorm hInj sortedI raisedI).
  pose proof (inferredc := PCUICChainCollapse.chain_retype wfΣ (chain_sym cXI) typedc).
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ X sx sortedX)
    as [H [exposed [[[typedH converted] normal]]]].
  pose proof (cIH := chain_trans (typing_unique wfΣ _ _ _ _ typedc inferredc)
    (chain_cons (sx; converted) (chain_nil Σ Γ H))).
  pose proof (chain_trans cIH (PCUICRaiseJoin.lift_core_chain typedH)) as cIC.
  destruct (PCUICRaiseJoin.lift_core_typing typedH) as [sc typedC].
  destruct (PCUICErasureNormalDeterminism.whnf_lift_core normal) as [whC nuC].
  pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj sortedI
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC cIC).
  depelim la.
  lazymatch goal with h : context [PCUICChainCollapse.lift_core (PCUICChainCollapse.lift_core H)] |- _ =>
    rename h into convIC end.
  rewrite (PCUICErasureNormalDeterminism.not_up_core nuC) in convIC.
  cbn [PCUICChainCollapse.lift_core] in convIC.
  destruct (type_ctor_inj_ind_left hInj Γ Conv p.(proj_ind) u args _ si sc _
    (TypingCertificates.dn_whnf_ind Σ Γ p.(proj_ind) u args) whC sortedI typedC convIC)
    as [v [bs [md' [id' [shape [declared' [cons [cons' [instances arguments]]]]]]]]].
  pose proof (exposedc := PCUICChainCollapse.chain_retype wfΣ cIC typedc).
  rewrite shape in exposedc.
  destruct (PCUICProjectionRetyping.projection_retyping_sorted wfΣ hNorm hInj typed sorted declared exposedc)
    as [retyped sortedB].
  assert (eH : trans H = trans (tInd p.(proj_ind) v bs)).
  { rewrite <- shape. destruct H; reflexivity. }
  rewrite eH in exposed. clear eH shape.
  assert (count : #|args| = md.(ind_npars)).
  { destruct (inversion_tProj typed) as [md0 [id0 [cd0 [pd0 [declared0 [_ [_ [count0 _]]]]]]]].
    destruct (PCUICAnnotatedProjection.annotated_projection_unique (wfΣ := wfΣ) declared declared0) as [-> _]. exact count0. }
  assert (count' : #|bs| = md.(ind_npars)).
  { assert (sizes : #|args| = #|bs|) by (clear -arguments; induction arguments; cbn; congruence). lia. }
  exists (subst0 (c :: List.rev bs) pd.(proj_type)@[v]).
  split.
  - apply sq. exact retyped.
  - unfold direct_projection. eapply direct_bind_some; [exact readc|].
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
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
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
    rw names (leq_relevance_eq sorted) (recursive_declaration_relevance o) eqb_refl.
    exact (ih _ same types accepted).
Qed.

Lemma direct_recursive_bodies_accepts Γ Ξ inputs ds
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds)
    (accepted : All2 (fun i d => direct_check_accepted Σ (Γ ,,, Ξ) d.(dbody)
      (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs ds) :
  direct_recursive_bodies declarations universes (trans_local Γ) (trans_local Ξ) inputs ↦ Some tt.
Proof using All.
  induction inputs as [|[raw [infer body]] inputs ih] in ds, same, types, bodies, accepted |- *.
  - apply hasdef_ret.
  - depelim same. depelim types. depelim bodies. depelim accepted.
    destruct d as [names [erased argument]].
    pose proof (checked := d0 _ _ (unlift_TermTyp o0) (recursive_lifted_type wfΣ wfΞ o)).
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
    (bodies_ready : All2 (fun i d => direct_check_accepted Σ (Γ ,,, fix_context ds) d.(dbody)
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
    (direct_check_with declarations universes valid_instance (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ).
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

(** * TemplateDirectSpineCompleteness *)
Local Close Scope string_scope.
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
(** Completeness of the spine interpolation of the direct checker (TO_REVIEW
    notes 65 to 67): interpolation against syntactic raises, the base of
    the interpolant, product views and one argument step. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICAlphaAdmissible PCUICSubstitution PCUICSubslet PCUICAnnotatedTypingUnique PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin PCUICErasureNormalDeterminism.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionSimulations TemplateDirectCheck TemplateDirectConversionModel PCUICSafeConversionElChains PCUICRaiseInterpolation PCUICSyntacticRaise.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TypingCertificates.

Lemma p_bind_inv {A B} (a : partial A) (f : A -> partial B) v :
  p_bind a f ↦ v -> exists w, a ↦ w /\ f w ↦ v.
Proof.
  intros [d hv]. pose proof d as d'. destruct d' as [p q].
  exists (value a p). split.
  - split; [exact p|]. intro p'. f_equal. apply Util.isprop.
  - split; [exact q|]. intro q'. rewrite <- (hv (ex_intro _ p q')). cbn. reflexivity.
Qed.

Lemma p_ret_inv {A} (x y : A) : p_ret x ↦ y -> x = y.
Proof. intros [d hv]. exact (hv d). Qed.

Lemma direct_bind_inv {X Y} (p : partial (option X)) (k : X -> partial (option Y)) y :
  direct_bind p k ↦ Some y -> exists x, p ↦ Some x /\ k x ↦ Some y.
Proof.
  unfold direct_bind. intro h. destruct (p_bind_inv _ _ _ h) as [[x|] [hp hk]].
  - exists x. split; assumption.
  - apply p_ret_inv in hk. discriminate.
Qed.

Lemma direct_bind_exists {X Y Z} (p : partial (option X)) (k : X -> partial (option Y)) x
    (f : Z -> Y) (R : Z -> Prop) :
  p ↦ Some x -> (exists z, k x ↦ Some (f z) /\ R z) -> exists z, direct_bind p k ↦ Some (f z) /\ R z.
Proof. intros hp [z [hk hz]]. exists z. split; [exact (direct_bind_some _ _ _ _ hp hk)|exact hz]. Qed.

Section SpineAlgebra.
Context {declarations universes} `{backend : template_split_backend declarations universes}
  (Γ : list Ast.Env.context_decl).

(** The types a spine walks through: each argument consumes the product
    exposed by the view of the current type. *)
Inductive direct_reaches : Ast.term -> list (Ast.term * (Ast.term -> partial (option unit))) ->
    Ast.term -> Prop :=
| direct_reaches_nil X : direct_reaches X [] X
| direct_reaches_cons X a c rest na E C Y :
    direct_product_view declarations universes Γ X ↦ Some (Ast.tProd na E C) ->
    direct_reaches (Ast.subst0 [a] C) rest Y -> direct_reaches X ((a, c) :: rest) Y.

Lemma direct_reaches_unique X args Y Y' :
  direct_reaches X args Y -> direct_reaches X args Y' -> Y = Y'.
Proof.
  intros h; induction h; intro h'; inversion h'; subst; [reflexivity|].
  match goal with v : direct_product_view _ _ _ X ↦ _, v' : direct_product_view _ _ _ X ↦ _ |- _ =>
    pose proof (direct_hasdef_unique _ _ _ v v') as e; injection e as -> -> -> end.
  auto.
Qed.

Lemma direct_spine_reaches args : forall G Z,
  direct_spine declarations universes Γ args G ↦ Some Z ->
  exists X, G ↦ Some X /\ direct_reaches X args Z.
Proof.
  induction args as [|[a c] rest ih]; intros G Z run; cbn [direct_spine] in run.
  - exists Z. split; [exact run|constructor].
  - destruct (ih _ _ run) as [X1 [app reach]].
    unfold direct_apply, direct_application in app.
    destruct (direct_bind_inv _ _ _ app) as [B [app' ret]]. apply p_ret_inv in ret. injection ret as <-.
    destruct (direct_bind_inv _ _ _ app') as [F [hG view]].
    destruct (direct_bind_inv _ _ _ view) as [H [hv rest']].
    destruct H; try (apply p_ret_inv in rest'; discriminate).
    destruct (direct_bind_inv _ _ _ rest') as [u [_ ret]]. apply p_ret_inv in ret. injection ret as ->.
    exists F. split; [exact hG|]. econstructor; [exact hv|exact reach].
Qed.

(** Appending an argument to a spine: if the last argument's step at the
    reached type yields [S], and the base at that type keeps [S], the
    longer spine's interpolant against [A] is the shorter one's against
    [S]. *)
Lemma direct_spine_interpolant_snoc args a c A S : forall X R,
  (forall Y, direct_reaches X args Y ->
    direct_spine_interpolant declarations universes Γ Y [(a, c)] A ↦ Some S /\
    direct_spine_interpolant declarations universes Γ Y [] S ↦ Some S) ->
  direct_spine_interpolant declarations universes Γ X args S ↦ Some R ->
  direct_spine_interpolant declarations universes Γ X (args ++ [(a, c)]) A ↦ Some R.
Proof.
  induction args as [|[a1 c1] rest ih]; intros X R hyp run.
  - destruct (hyp X (direct_reaches_nil X)) as [step base].
    rewrite (direct_hasdef_unique _ _ _ run base). exact step.
  - cbn [List.app]. cbn [direct_spine_interpolant] in run |- *.
    destruct (direct_bind_inv _ _ _ run) as [H [hv run1]].
    eapply direct_bind_some; [exact hv|].
    destruct H; try (apply p_ret_inv in run1; discriminate).
    destruct (direct_bind_inv _ _ _ run1) as [u [hc run2]].
    eapply direct_bind_some; [exact hc|].
    destruct (direct_bind_inv _ _ _ run2) as [Q [hQ run3]].
    eapply direct_bind_some; [|exact run3].
    apply ih; [|exact hQ].
    intros Y reach. apply hyp. econstructor; [exact hv|exact reach].
Qed.
End SpineAlgebra.

Section Spines.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).
Local Notation "'let*' x ':=' p 'in' q" :=
  (direct_bind p (fun x => q)) (at level 10, x pattern, p at level 100, q at level 200).
Local Notation head G X := (direct_head declarations universes (trans_local G) X).

(** The head of a sorted type, with its chain and normality. *)
Lemma direct_head_whnf G X sX (sortedX : typing Σ G X (tSort sX)) :
  exists H, head G (trans X) ↦ Some (trans H) /\
    ∥ typing Σ G H (tSort sX) × Chain Σ G X H × whnf Σ G H ∥.
Proof using All.
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion G X sX sortedX)
    as [H [exposed [[[typedH converted] normal]]]].
  exists H. split; [exact exposed|]. constructor.
  exact (typedH, (chain_cons (sX; converted) (chain_nil Σ G H), normal)).
Qed.

(** A head that is a sort is a sort the type chains to. *)
Lemma direct_head_sort_chain G X sX c (sortedX : typing Σ G X (tSort sX))
    (run : head G (trans X) ↦ Some (Ast.tSort c)) :
  ∥ Chain Σ G X (tSort c) ∥ /\ wf_sort Σ c.
Proof using All.
  destruct (direct_head_whnf G X sX sortedX) as [H [run' [[typedH [ch _]]]]].
  pose proof (e := direct_hasdef_unique _ _ _ run' run). injection e as e.
  apply template_trans_sort_inv in e.
  destruct (source_surface_core_typing_sort typedH) as [s' hs]. rewrite e in hs.
  pose proof (c' := direct_chain_surface_core G H sX typedH). rewrite e in c'.
  exact (conj (sq (chain_trans ch c')) (typing_sort_wf wfΣ hs)).
Qed.

(** A head that is a product is a product the type chains to. *)
Lemma direct_head_product_chain G X sX na E0 Q0 (sortedX : typing Σ G X (tSort sX))
    (run : head G (trans X) ↦ Some (Ast.tProd na E0 Q0)) :
  exists sE sQ E Q, trans E = E0 /\ trans Q = Q0 /\
    ∥ ∑ sH, typing Σ G (tProd na sE sQ E Q) (tSort sH) × Chain Σ G X (tProd na sE sQ E Q) ∥.
Proof using All.
  destruct (direct_head_whnf G X sX sortedX) as [H [run' [[typedH [ch _]]]]].
  pose proof (e := direct_hasdef_unique _ _ _ run' run). injection e as e.
  destruct (template_trans_product_inv _ _ _ _ e) as [sE [sQ [E [Q [[core eE] eQ]]]]].
  exists sE, sQ, E, Q. split; [exact eE|split; [exact eQ|]].
  destruct (source_surface_core_typing_sort typedH) as [s' hs]. rewrite core in hs.
  pose proof (c' := direct_chain_surface_core G H sX typedH). rewrite core in c'.
  exact (sq (s'; (hs, chain_trans ch c'))).
Qed.

Local Notation Gσ Γ s Δ := (Γ ,,, subst_context s 0 Δ).

Lemma transport_typing {Δ G} (tr : normal_ctx_transport Σ Δ G) {t T} :
  typing Σ G t T -> typing Σ Δ t T.
Proof. exact (tr.2.1 [] t T). Qed.

Lemma transport_chain {Δ G} (tr : normal_ctx_transport Σ Δ G) {X Y} :
  Chain Σ G X Y -> Chain Σ Δ X Y.
Proof. exact (chain_transport tr [] (X := X) (Y := Y)). Qed.

Lemma transport_raise {Δ G} (tr : normal_ctx_transport Σ Δ G) {X Y} :
  Raise Σ G X Y -> Raise Σ Δ X Y.
Proof. exact (raise_transport tr [] (X := X) (A := Y)). Qed.

Lemma subst_context_vass s Δ na sa D :
  subst_context s 0 (Δ ,, vass na sa D) = subst_context s 0 Δ ,, vass na sa (subst s #|Δ| D).
Proof. rewrite subst_context_snoc. cbn. now rewrite Nat.add_0_r. Qed.

(** The binder step of both interpolation lemmas: transports between the
    query context and the substituted context extend under the binders. *)
Lemma transport_vass_pair {Gq Gs na na' sa sE D E}
    (tr : normal_ctx_transport Σ Gq Gs) (tr' : normal_ctx_transport Σ Gs Gq)
    (wq : wf_local Σ (Gq ,, vass na' sE E)) (ws : wf_local Σ (Gs ,, vass na sa D))
    (cD : Chain Σ Gs D E) :
  normal_ctx_transport Σ (Gq ,, vass na' sE E) (Gs ,, vass na sa D) *
  normal_ctx_transport Σ (Gs ,, vass na sa D) (Gq ,, vass na' sE E).
Proof using All.
  split.
  - refine (normal_ctx_transport_trans _ (normal_ctx_transport_snoc tr)).
    exact (normal_ctx_transport_vass_chain wfΣ wq (chain_sym (transport_chain tr cD))).
  - refine (normal_ctx_transport_trans _ (normal_ctx_transport_snoc tr')).
    exact (normal_ctx_transport_vass_chain wfΣ ws cD).
Qed.

Lemma interpolate_leaf_chain Γ Γ' s (hs : subslet Σ Γ s Γ') Δ Gq Cp sC Qp sQ
    (hC : typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC)) (hQ : typing Σ Gq Qp (tSort sQ))
    (tr' : normal_ctx_transport Σ (Gσ Γ s Δ) Gq)
    (ch : Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp) :
  exists Pb,
    (let* HC := head (Γ ,,, Γ' ,,, Δ) (trans Cp) in
     let* HQ := head Gq (trans Qp) in
     match HC, HQ with
     | Ast.tSort _, Ast.tSort b => p_ret (Some (Ast.tSort b))
     | _, _ => p_ret (Some (trans Cp))
     end) ↦ Some (trans Pb) /\
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Pb (tSort sPb) × Chain Σ (Γ ,,, Γ' ,,, Δ) Cp Pb ×
      Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Pb) Qp ∥.
Proof using All.
  destruct (direct_head_whnf _ _ _ hC) as [HC [runC _]].
  destruct (direct_head_whnf _ _ _ hQ) as [HQ [runQ _]].
  pose proof (fallback := sq (sC; (hC, (chain_nil Σ _ Cp, ch))) :
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sPb) × Chain Σ (Γ ,,, Γ' ,,, Δ) Cp Cp ×
      Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp ∥).
  destruct (trans HC) eqn:shapeC;
    try solve [exists Cp; split; [|exact fallback];
      eapply direct_bind_some; [exact runC|]; eapply direct_bind_some; [exact runQ|];
      apply hasdef_ret].
  destruct (trans HQ) eqn:shapeQ;
    try solve [exists Cp; split; [|exact fallback];
      eapply direct_bind_some; [exact runC|]; eapply direct_bind_some; [exact runQ|];
      apply hasdef_ret].
  rename s0 into c, s1 into b.
  destruct (direct_head_sort_chain _ _ _ c hC runC) as [[cC] wc].
  destruct (direct_head_sort_chain _ _ _ b hQ runQ) as [[cQ] wb].
  pose proof (wG := typing_wf_local hC).
  pose proof (cσ := chain_substitution wfΣ hs cC). cbn in cσ.
  pose proof (cq := transport_chain tr' cQ).
  pose proof (wGσ := typing_wf_local (subst_sorted wfΣ hs hC)).
  pose proof (e := chain_sorts wfΣ hNorm hInj wGσ wc (chain_trans (chain_sym cσ) (chain_trans ch cq))).
  exists (tSort b). split.
  - eapply direct_bind_some; [exact runC|]. eapply direct_bind_some; [exact runQ|]. apply hasdef_ret.
  - apply sq. exists (Sort.super b). split; [exact (type_Sort Σ _ b wG wb)|split].
    + exact (chain_trans cC (chain_sort_eq wG wc wb e)).
    + cbn. exact (chain_sym cq).
Qed.

(** Interpolation against a type chaining to an instance returns a type
    chaining to the source. *)
Lemma direct_interpolate_chain Γ Γ' s (hs : subslet Σ Γ s Γ') C :
  forall Δ Gq Cp sC Qp sQ,
  typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC) -> typing Σ Gq Qp (tSort sQ) -> trans Cp = C ->
  normal_ctx_transport Σ Gq (Gσ Γ s Δ) -> normal_ctx_transport Σ (Gσ Γ s Δ) Gq ->
  Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp ->
  exists Pb, direct_interpolate declarations universes (trans_local (Γ ,,, Γ' ,,, Δ)) (trans_local Gq) C
      (trans Qp) ↦ Some (trans Pb) /\
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Pb (tSort sPb) × Chain Σ (Γ ,,, Γ' ,,, Δ) Cp Pb ×
      Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Pb) Qp ∥.
Proof using All.
  induction C; intros Δ Gq Cp sC Qp sQ hC hQ eC tr tr' ch;
    try solve [cbn [direct_interpolate]; rewrite -eC;
      exact (interpolate_leaf_chain Γ Γ' s hs Δ Gq Cp sC Qp sQ hC hQ tr' ch)].
  cbn [direct_interpolate].
  destruct (template_trans_product_inv _ _ _ _ eC) as [sa [sb [D [C' [[coreC eD] eC']]]]].
  destruct (source_surface_core_typing_sort hC) as [sc hcC]. rewrite coreC in hcC.
  pose proof (cCc := direct_chain_surface_core _ Cp sC hC). rewrite coreC in cCc.
  destruct (inversion_tProd hcC) as [domC sortedC'].
  destruct (direct_head_whnf _ _ _ hQ) as [HQ [runQ _]].
  destruct (trans HQ) eqn:shapeQ;
    try solve [exists Cp; rewrite eC; split; [eapply direct_bind_some; [exact runQ|]; apply hasdef_ret|
      exact (sq (sC; (hC, (chain_nil Σ _ Cp, ch))))]].
  rename na0 into na', t1 into E0, t2 into Q0.
  assert (runQ' : head Gq (trans Qp) ↦ Some (Ast.tProd na' E0 Q0)) by now rewrite -shapeQ.
  destruct (direct_head_product_chain _ _ _ _ _ _ hQ runQ')
    as [sE [sQ' [E [Q' [eE [eQ' [[sH [hH cQH]]]]]]]]].
  pose proof (cσ := chain_substitution wfΣ hs cCc). cbn in cσ.
  pose proof (hσ := subst_sorted wfΣ hs hcC). cbn in hσ.
  pose proof (chP := chain_trans (transport_chain tr (chain_trans (chain_sym cσ) ch)) cQH).
  pose proof (hσq := transport_typing tr hσ).
  destruct (chain_products_domains wfΣ hNorm hInj hσq hH chP) as [annot [_ cD]].
  pose proof (cod := chain_products_codomains wfΣ hNorm hInj hσq chP).
  destruct (inversion_tProd hH) as [domE sortedQ'].
  pose proof (wq := typing_wf_local sortedQ').
  pose proof (hC'σ := subst_sorted wfΣ hs (Δ := Δ ,, vass na sa D) sortedC').
  rewrite subst_context_vass in hC'σ.
  pose proof (ws := typing_wf_local hC'σ).
  pose proof (cDs := transport_chain tr' cD).
  destruct (transport_vass_pair tr tr' wq ws cDs) as [trv trv'].
  pose proof (IH := IHC2 (Δ ,, vass na sa D) (Gq ,, vass na' sE E) C' sb Q' sQ' sortedC' sortedQ' eC').
  rewrite subst_context_vass in IH.
  destruct (IH trv trv' (transport_chain (normal_ctx_transport_snoc tr') cod))
    as [Pb' [run' [[sPb' [hPb' [cC'P cPQ]]]]]].
  exists (tProd na sa sPb' D Pb'). split.
  - eapply direct_bind_some; [exact runQ'|]. cbv beta iota.
    subst C1 E0 Q0. eapply direct_bind_some; [exact run'|]. apply hasdef_ret.
  - pose proof (hPb := ltac:(now apply type_Prod) :
      typing Σ (Γ ,,, Γ' ,,, Δ) (tProd na sa sPb' D Pb') (tSort (Sort.sort_of_product sa sPb'))).
    apply sq. exists (Sort.sort_of_product sa sPb'). split; [exact hPb|split].
    + exact (chain_trans cCc (product_codomain_chain wfΣ hInj hNorm domC (conv_boundary_vass_typ domC)
        cC'P sb sPb' sortedC' hPb')).
    + pose proof (hPσ := subst_sorted wfΣ hs hPb). cbn in hPσ |- *.
      exact (chain_trans (product_chain_lifted wfΣ hNorm hInj hComparison hPσ (transport_typing tr' hH)
        annot cDs (transport_typing trv' sortedQ') cPQ) (chain_sym (transport_chain tr' cQH))).
Qed.

(** The leaf of interpolation when the source chains to a sort below the
    target's sort. *)
Lemma interpolate_leaf_sort Γ Γ' s (hs : subslet Σ Γ s Γ') Δ Gq Cp sC Bp Qp sQ a b
    (hC : typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC)) (hQ : typing Σ Gq Qp (tSort sQ))
    (tr : normal_ctx_transport Σ Gq (Gσ Γ s Δ)) (tr' : normal_ctx_transport Σ (Gσ Γ s Δ) Gq)
    (c : Chain Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort a)) (c' : Chain Σ (Γ ,,, Γ' ,,, Δ) (tSort b) Bp)
    (wb : wf_sort Σ b) (lab : leq_sort (global_ext_constraints Σ) a b)
    (r1 : Raise Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp) (r2 : Raise Σ (Gσ Γ s Δ) Qp (subst s #|Δ| Bp)) :
  exists Pb,
    (let* HC := head (Γ ,,, Γ' ,,, Δ) (trans Cp) in
     let* HQ := head Gq (trans Qp) in
     match HC, HQ with
     | Ast.tSort _, Ast.tSort b => p_ret (Some (Ast.tSort b))
     | _, _ => p_ret (Some (trans Cp))
     end) ↦ Some (trans Pb) /\
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Pb (tSort sPb) × Raise Σ (Γ ,,, Γ' ,,, Δ) Cp Pb ×
      Raise Σ (Γ ,,, Γ' ,,, Δ) Pb Bp × Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Pb) Qp ∥.
Proof using All.
  pose proof (wG := typing_wf_local hC).
  pose proof (hQσ := transport_typing tr' hQ).
  pose proof (wGσ := typing_wf_local hQσ).
  destruct (chain_target_sorted_any wfΣ c _ hC) as [sa ha].
  pose proof (wa := conv_boundary_Sort_wf ha).
  pose proof (cσ := chain_substitution wfΣ hs c). cbn in cσ.
  destruct (raise_from_sort wfΣ hNorm hInj wGσ wa (raise_chain_left Σ (chain_sym cσ) r1))
    as [p [cp [wp lap]]].
  pose proof (c'σ := chain_substitution wfΣ hs c'). cbn in c'σ.
  destruct (raise_to_sort wfΣ hNorm hInj wGσ wb (raise_chain_right Σ r2 (chain_sym c'σ)))
    as [q [cq lqb]].
  pose proof (epq := chain_sorts wfΣ hNorm hInj wGσ wp (chain_trans cp cq)).
  destruct (direct_head_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    _ Cp sC a hC c) as [a' [runC _]].
  destruct (direct_head_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    _ Qp sQ p hQ (transport_chain tr (chain_sym cp))) as [p' [runQ [ep wp']]].
  exists (tSort p'). split.
  - eapply direct_bind_some; [exact runC|]. eapply direct_bind_some; [exact runQ|]. apply hasdef_ret.
  - apply sq. exists (Sort.super p').
    split; [exact (type_Sort Σ _ p' wG wp')|split; [|split]].
    + refine (raise_sort _ _ _ _ a p' c (chain_nil _ _ _) wp' _).
      etransitivity; [exact lap|]. apply eq_leq_sort. symmetry. exact ep.
    + refine (raise_sort _ _ _ _ p' b (chain_nil _ _ _) c' wb _).
      etransitivity; [|exact lqb]. apply eq_leq_sort. etransitivity; [exact ep|exact epq].
    + cbn. exact (chain_trans (chain_sort_eq wGσ wp' wp ep) cp).
Qed.

Section RaiseCases.
Context Γ Γ' s (hs : subslet Σ Γ s Γ') Δ Gq Cp sC Bp sB Qp sQ
    (hC : typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC)) (hB : typing Σ (Γ ,,, Γ' ,,, Δ) Bp (tSort sB))
    (hQ : typing Σ Gq Qp (tSort sQ))
    (tr : normal_ctx_transport Σ Gq (Gσ Γ s Δ)) (tr' : normal_ctx_transport Σ (Gσ Γ s Δ) Gq)
    (r1 : Raise Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp) (r2 : Raise Σ (Gσ Γ s Δ) Qp (subst s #|Δ| Bp)).

Definition interpolate_raise_result C :=
  exists Pb, direct_interpolate declarations universes (trans_local (Γ ,,, Γ' ,,, Δ)) (trans_local Gq) C
      (trans Qp) ↦ Some (trans Pb) /\
    ∥ ∑ sPb, typing Σ (Γ ,,, Γ' ,,, Δ) Pb (tSort sPb) × Raise Σ (Γ ,,, Γ' ,,, Δ) Cp Pb ×
      Raise Σ (Γ ,,, Γ' ,,, Δ) Pb Bp × Chain Σ (Gσ Γ s Δ) (subst s #|Δ| Pb) Qp ∥.

Lemma interpolate_raise_chain_any C (eC : trans Cp = C) (c : Chain Σ (Γ ,,, Γ' ,,, Δ) Cp Bp) :
  interpolate_raise_result C.
Proof using All.
  pose proof (hQσ := transport_typing tr' hQ).
  pose proof (cσ := chain_substitution wfΣ hs c).
  pose proof (ch := interpolate_chain wfΣ hNorm hInj hComparison (subst_sorted wfΣ hs hC) hQσ r1 r2 cσ).
  destruct (direct_interpolate_chain Γ Γ' s hs C Δ Gq Cp sC Qp sQ hC hQ eC tr tr' ch)
    as [Pb [run [[sPb [hPb [cCP cPQ]]]]]].
  exists Pb. split; [exact run|]. apply sq. exists sPb.
  exact (hPb, (raise_chain _ _ _ _ cCP, (raise_chain _ _ _ _ (chain_trans (chain_sym cCP) c), cPQ))).
Qed.

Lemma interpolate_raise_sort_any C (eC : trans Cp = C) a b
    (c : Chain Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort a)) (c' : Chain Σ (Γ ,,, Γ' ,,, Δ) (tSort b) Bp)
    (wb : wf_sort Σ b) (lab : leq_sort (global_ext_constraints Σ) a b) :
  interpolate_raise_result C.
Proof using All.
  unfold interpolate_raise_result.
  destruct C; try solve [cbn [direct_interpolate]; rewrite -eC;
    exact (interpolate_leaf_sort Γ Γ' s hs Δ Gq Cp sC Bp Qp sQ a b hC hQ tr tr' c c' wb lab r1 r2)].
  exfalso.
  destruct (template_trans_product_inv _ _ _ _ eC) as [sa [sb [D [C' [[core _] _]]]]].
  pose proof (cCc := direct_chain_surface_core _ Cp sC hC). rewrite core in cCc.
  destruct (chain_target_sorted_any wfΣ c _ hC) as [sa' ha].
  exact (chain_prod_sort_absurd wfΣ hNorm hInj (typing_wf_local hC) (conv_boundary_Sort_wf ha)
    (chain_trans (chain_sym cCc) c)).
Qed.
End RaiseCases.

(** Interpolation completeness: against a type between an instance of a
    syntactic raise and the instance of its target, interpolation returns a
    type between the raise's two sides whose instance chains to that type. *)
Lemma direct_interpolate_raise Γ Γ' s (hs : subslet Σ Γ s Γ') C :
  forall Δ Gq Cp sC Bp sB Qp sQ,
  typing Σ (Γ ,,, Γ' ,,, Δ) Cp (tSort sC) -> typing Σ (Γ ,,, Γ' ,,, Δ) Bp (tSort sB) ->
  typing Σ Gq Qp (tSort sQ) ->
  normal_ctx_transport Σ Gq (Gσ Γ s Δ) -> normal_ctx_transport Σ (Gσ Γ s Δ) Gq ->
  Raise Σ (Gσ Γ s Δ) (subst s #|Δ| Cp) Qp -> Raise Σ (Gσ Γ s Δ) Qp (subst s #|Δ| Bp) ->
  SynRaise Σ (Γ ,,, Γ' ,,, Δ) Cp Bp -> trans Cp = C ->
  interpolate_raise_result Γ Γ' s Δ Gq Cp Bp Qp C.
Proof using All.
  induction C; intros Δ Gq Cp sC Bp sB Qp sQ hC hB hQ tr tr' r1 r2 syn eC;
    destruct syn as [X A cc|X A sa0 sb0 cs cs' w l|A nP sD sX D X' na' sD' sA D' A' cd cP r];
    try solve [exact (interpolate_raise_chain_any _ _ _ hs _ _ _ _ _ _ _ _ hC hB hQ tr tr' r1 r2 _ eC cc)
      |exact (interpolate_raise_sort_any _ _ _ hs _ _ _ _ _ _ _ _ hC hB hQ tr tr' r1 r2 _ eC sa0 sb0 cs cs' w l)
      |cbn in eC; discriminate].
  cbn [trans] in eC. injection eC as <- eD eX'. subst C1 C2. rename nP into na.
  unfold interpolate_raise_result. cbn [direct_interpolate].
  pose proof (hσ := subst_sorted wfΣ hs hC). cbn in hσ.
  destruct (direct_head_whnf _ _ _ hQ) as [H [runQ [[hH [cQH whH]]]]].
  pose proof (rq := raise_chain_right Σ (transport_raise tr r1) cQH). cbn in rq.
  destruct (raise_prod_source wfΣ hNorm hInj (transport_typing tr hσ) hH whH rq)
    as (nE & sE & sQ' & E & Q' & ->).
  destruct (inversion_tProd hσ) as [domσ hX'σ].
  pose proof (wsD := typing_wf_local hX'σ).
  destruct (inversion_tProd hH) as [domE hQ'].
  pose proof (wq := typing_wf_local hQ').
  pose proof (hHσ := transport_typing tr' hH).
  destruct (raise_prod_codomain wfΣ hNorm hInj hσ hHσ wsD (transport_raise tr' rq)) as [cED rXQ].
  pose proof (cBσ := chain_substitution wfΣ hs cP). cbn in cBσ.
  destruct (chain_target_sorted_any wfΣ (chain_sym cP) _ hB) as [s2 h2].
  pose proof (h2σ := subst_sorted wfΣ hs h2). cbn in h2σ.
  pose proof (r2' := raise_chain_right Σ (raise_chain_left Σ (chain_sym (transport_chain tr' cQH)) r2)
    (chain_sym cBσ)).
  pose proof (wPσ := typing_wf_local (snd (inversion_tProd hHσ))).
  destruct (raise_prod_codomain wfΣ hNorm hInj hHσ h2σ wPσ r2') as [cD'E rQA].
  pose proof (rQA' := raise_move_vass wfΣ wsD (chain_sym cED) rQA).
  destruct (transport_vass_pair tr tr' wq wsD (chain_sym cED)) as [trv trv'].
  destruct (inversion_tProd hC) as [ltD hX'].
  pose proof (wD := typing_wf_local hX').
  destruct (inversion_tProd h2) as [ltD' hA'].
  pose proof (hA'D := transport_typing
    (normal_ctx_transport_vass_chain (na' := na') (s' := sD') wfΣ wD (chain_sym cd)) hA').
  pose proof (syn' := syn_move_vass wfΣ wD (chain_sym cd) r).
  pose proof (IH := IHC2 (Δ ,, vass na sD D) (Gq ,, vass nE sE E) X' sX A' sA Q' sQ' hX' hA'D hQ').
  rewrite subst_context_vass in IH.
  destruct (IH trv trv' rXQ rQA' syn' eq_refl) as [Pb' [run' [[sPb' [hPb' [rXP [rPA cPQ]]]]]]].
  exists (tProd na sD sPb' D Pb'). split.
  - eapply direct_bind_some; [exact runQ|]. cbn [trans]. cbv beta iota.
    eapply direct_bind_some; [exact run'|]. apply hasdef_ret.
  - pose proof (hPb := type_Prod Σ _ na D Pb' sD sPb' ltD hPb').
    apply sq. exists (Sort.sort_of_product sD sPb'). split; [exact hPb|split; [|split]].
    + exact (raise_prod _ _ _ _ na sD sX D X' na sD sPb' D Pb'
        (chain_nil _ _ _) (chain_nil _ _ _) (chain_nil _ _ _) rXP).
    + exact (raise_prod _ _ _ _ na sD sPb' D Pb' na' sD' sA D' A'
        (chain_nil _ _ _) cd cP (raise_move_vass wfΣ (typing_wf_local hA') cd rPA)).
    + pose proof (hPσ := subst_sorted wfΣ hs hPb). cbn in hPσ |- *.
      unfold Gσ in cPQ. rewrite subst_context_vass in cPQ. cbn [length] in cPQ.
      exact (chain_trans (product_chain_lifted wfΣ hNorm hInj hComparison hPσ hHσ
        (prod_chain_relevance wfΣ hNorm hInj hPσ hHσ (chain_sym cED)) (chain_sym cED)
        (transport_typing trv' hQ') cPQ) (chain_sym (transport_chain tr' cQH))).
Qed.

(** The base of the interpolant against a target between [X] and [B]. *)
Lemma direct_base_raise G X P B sX sP (hX : typing Σ G X (tSort sX)) (hP : typing Σ G P (tSort sP))
    (r : Raise Σ G X P) (r' : Raise Σ G X B)
    (shape : Raise Σ G P B + {p & Chain Σ G P (tSort p)}) :
  exists Q, direct_spine_interpolant declarations universes (trans_local G) (trans X) [] (trans P)
      ↦ Some (trans Q) /\
    ∥ ∑ sQ, typing Σ G Q (tSort sQ) × Raise Σ G X Q × Raise Σ G Q B ∥.
Proof using All.
  cbn [direct_spine_interpolant].
  pose proof (wΓ := typing_wf_local hX).
  destruct shape as [rPB|[p cP]].
  - destruct (direct_head_whnf _ _ _ hX) as [HX [runX _]].
    destruct (direct_head_whnf _ _ _ hP) as [HP [runP _]].
    eapply (direct_bind_exists _ _ _ trans); [exact runX|].
    eapply (direct_bind_exists _ _ _ trans); [exact runP|].
    destruct (trans HX); try solve [exists P; split; [apply hasdef_ret|exact (sq (sP; (hP, (r, rPB))))]].
    destruct (trans HP); try solve [exists P; split; [apply hasdef_ret|exact (sq (sP; (hP, (r, rPB))))]].
    destruct (template_sort_leq universes _ _) as [[|]|];
      try solve [exists P; split; [apply hasdef_ret|exact (sq (sP; (hP, (r, rPB))))]].
    exists X. split; [apply hasdef_ret|exact (sq (sX; (hX, (raise_refl Σ G X, r'))))].
  - destruct (PCUICArityRaise.chain_target_sorted_any wfΣ cP sP hP) as [sp hp].
    pose proof (wp := typing_sort_wf wfΣ hp).
    destruct (PCUICArityRaise.raise_to_sort wfΣ hNorm hInj wΓ wp (raise_chain_right Σ r cP))
      as [x [cX lx]].
    destruct (direct_head_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
      G X sX x hX cX) as [x' [runX [ex _]]].
    destruct (direct_head_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
      G P sP p hP cP) as [p' [runP [ep _]]].
    assert (l : leq_sort (global_ext_constraints Σ) x' p').
    { transitivity x; [now apply eq_leq_sort|]. transitivity p; [exact lx|].
      apply eq_leq_sort. now symmetry. }
    eapply (direct_bind_exists _ _ _ trans); [exact runX|].
    eapply (direct_bind_exists _ _ _ trans); [exact runP|].
    cbv beta iota.
    rewrite (TemplateConversionSplitInferred.TemplateConversionTwoContextsInferredTotal.template_sort_leq_complete _ _ l).
    exists X. split; [apply hasdef_ret|exact (sq (sX; (hX, (raise_refl Σ G X, r'))))].
Qed.

(** The base keeps a product target. *)
Lemma direct_base_product G X sX na sa sb A B sP (hX : typing Σ G X (tSort sX))
    (hP : typing Σ G (tProd na sa sb A B) (tSort sP)) :
  direct_spine_interpolant declarations universes (trans_local G) (trans X) []
    (trans (tProd na sa sb A B)) ↦ Some (trans (tProd na sa sb A B)).
Proof using All.
  cbn [direct_spine_interpolant].
  destruct (direct_head_whnf _ _ _ hX) as [HX [runX _]].
  destruct (direct_head_whnf _ _ _ hP) as [HP [runP _]].
  eapply direct_bind_some; [exact runX|]. eapply direct_bind_some; [exact runP|].
  destruct (trans HP) eqn:eP; try (destruct (trans HX); apply hasdef_ret).
  exfalso. rewrite -eP in runP. rewrite eP in runP.
  destruct (direct_head_sort_chain _ _ _ _ hP runP) as [[c] wc].
  exact (PCUICArityRaise.chain_prod_sort_absurd wfΣ hNorm hInj (typing_wf_local hP) wc c).
Qed.

(** The product view of a type raised into a product. *)
Lemma direct_view_raise G X sX na sa sb A B sP (hX : typing Σ G X (tSort sX))
    (hP : typing Σ G (tProd na sa sb A B) (tSort sP)) (r : Raise Σ G X (tProd na sa sb A B)) :
  exists nE sE sC E C,
    direct_product_view declarations universes (trans_local G) (trans X)
      ↦ Some (Ast.tProd nE (trans E) (trans C)) /\
    ∥ ∑ sH, typing Σ G (tProd nE sE sC E C) (tSort sH) × Chain Σ G X (tProd nE sE sC E C) ∥.
Proof using All.
  destruct (direct_head_whnf _ _ _ hX) as [H [runH [[hH [cXH wH]]]]].
  destruct (raise_prod_target wfΣ hNorm hInj hH wH (raise_chain_left Σ (chain_sym cXH) r))
    as (nE & sE & sC & E & C & ->).
  unfold direct_product_view.
  destruct (trans X) eqn:eX;
    try solve [exists nE, sE, sC, E, C; split; [exact runH|exact (sq (sX; (hH, cXH)))]].
  destruct (template_trans_product_inv _ _ _ _ eX) as [sa' [sb' [D [C' [[core eD] eC]]]]].
  destruct (source_surface_core_typing_sort hX) as [sc hc]. rewrite core in hc.
  pose proof (cc := direct_chain_surface_core _ X sX hX). rewrite core in cc.
  exists na0, sa', sb', D, C'. split; [rewrite eD eC; apply hasdef_ret|exact (sq (sc; (hc, cc)))].
Qed.

(** The product view of a type syntactically raised into a product. *)
Lemma direct_view_syn G X sX na sa sb A B sP (hX : typing Σ G X (tSort sX))
    (hP : typing Σ G (tProd na sa sb A B) (tSort sP)) (syn : SynRaise Σ G X (tProd na sa sb A B)) :
  exists nE sE sC E C,
    direct_product_view declarations universes (trans_local G) (trans X)
      ↦ Some (Ast.tProd nE (trans E) (trans C)) /\
    ∥ ∑ sH, typing Σ G (tProd nE sE sC E C) (tSort sH) × Chain Σ G X (tProd nE sE sC E C) ×
      Chain Σ G A E × SynRaise Σ (G ,, vass nE sE E) C B ∥.
Proof using All.
  pose proof (wΓ := typing_wf_local hX).
  remember (tProd na sa sb A B) as T eqn:eT.
  destruct syn as [X0 A0 c|X0 A0 a b c c' w l|A0 nP sD sX0 D X' na' sD' sA D' A' cd c' r]; subst A0.
  - destruct (direct_view_raise G X0 sX na sa sb A B sP hX hP (raise_chain _ _ _ _ c))
      as (nE & sE & sC & E & C & run & [[sH [hH cXH]]]).
    pose proof (ch := chain_trans (chain_sym cXH) c).
    destruct (chain_products_domains wfΣ hNorm hInj hH hP ch) as [_ [_ cE]].
    pose proof (cod := chain_products_codomains wfΣ hNorm hInj hH ch).
    exists nE, sE, sC, E, C. split; [exact run|].
    exact (sq (sH; (hH, (cXH, (chain_sym cE, syn_chain _ _ _ _ cod))))).
  - exfalso. exact (PCUICArityRaise.chain_prod_sort_absurd wfΣ hNorm hInj wΓ w (chain_sym c')).
  - destruct (chain_target_sorted_any wfΣ (chain_sym c') _ hP) as [s' h'].
    destruct (chain_products_domains wfΣ hNorm hInj h' hP c') as [_ [_ cD'A]].
    pose proof (cod := chain_products_codomains wfΣ hNorm hInj h' c').
    destruct (inversion_tProd hX) as [ltD hX'].
    pose proof (wD := typing_wf_local hX').
    pose proof (tr := normal_ctx_transport_vass_chain (na' := na') (s' := sD') wfΣ wD (chain_sym cd)).
    exists nP, sD, sX0, D, X'. split; [apply hasdef_ret|].
    exact (sq (sX; (hX, (chain_nil _ _ _, (chain_trans (chain_sym cD'A) cd,
      syn_chain_right (syn_move_vass wfΣ wD (chain_sym cd) r) (transport_chain tr cod)))))).
Qed.

(** One argument of a spine: against a target between the instance of the
    exposed codomain and the instance of the required codomain, the
    interpolant is a product between the head's type and the required
    product. *)
Lemma direct_spine_step G Bg sg na sA sB A B sP u c Pt sPt nE sE sC E C sH
    (hBg : typing Σ G Bg (tSort sg)) (hP : typing Σ G (tProd na sA sB A B) (tSort sP))
    (hu : typing Σ G u A) (hPt : typing Σ G Pt (tSort sPt))
    (view : direct_product_view declarations universes (trans_local G) (trans Bg)
      ↦ Some (Ast.tProd nE (trans E) (trans C)))
    (hH : typing Σ G (tProd nE sE sC E C) (tSort sH)) (cBg : Chain Σ G Bg (tProd nE sE sC E C))
    (cAE : Chain Σ G A E) (syn : SynRaise Σ (G ,, vass nE sE E) C B)
    (hc : c (trans E) ↦ Some tt)
    (r : Raise Σ G (C {0 := u}) Pt) (shape : Raise Σ G Pt (B {0 := u}) + {p & Chain Σ G Pt (tSort p)}) :
  exists sPb Pb, direct_spine_interpolant declarations universes (trans_local G) (trans Bg)
      [(trans u, c)] (trans Pt) ↦ Some (trans (tProd nE sE sPb E Pb)) /\
    ∥ ∑ sR, typing Σ G (tProd nE sE sPb E Pb) (tSort sR) ×
      Raise Σ G Bg (tProd nE sE sPb E Pb) × Raise Σ G (tProd nE sE sPb E Pb) (tProd na sA sB A B) ∥.
Proof using All.
  pose proof (hu' := chain_retype wfΣ cAE hu).
  destruct (inversion_tProd hH) as [ltE hC].
  destruct (inversion_tProd hP) as [ltA hB].
  pose proof (hs := subslet_ass_tip (na := nE) (sT := sE) hu').
  pose proof (hsA := subslet_ass_tip (na := na) (sT := sA) hu).
  pose proof (hCu := subst_sorted wfΣ (Δ := []) hs hC). cbn in hCu.
  pose proof (hBu := subst_sorted wfΣ (Δ := []) hsA hB). cbn in hBu.
  pose proof (synu := syn_substitution0 wfΣ hu' syn).
  destruct (direct_base_raise G _ Pt _ sC sPt hCu hPt r (syn_raise_raise synu) shape)
    as [Q0 [runQ [[sQ [hQ [rQ1 rQ2]]]]]].
  rewrite trans_subst in runQ; cbn [map] in runQ.
  pose proof (hB' := transport_typing
    (normal_ctx_transport_vass_chain (na' := na) (s' := sA) wfΣ (typing_wf_local hC) (chain_sym cAE)) hB).
  destruct (direct_interpolate_raise G [vass nE sE E] [u] hs (trans C) [] G C sC B sB Q0 sQ
      hC hB' hQ normal_ctx_transport_refl normal_ctx_transport_refl rQ1 rQ2 syn eq_refl)
    as [Pb [run' [[sPb [hPb [rCP [rPB cPQ]]]]]]].
  pose proof (hPu := subst_sorted wfΣ (Δ := []) hs hPb). cbn in hPu.
  destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
      hPu hQ) as [answer [compared agrees]].
  rewrite (proj2 agrees (sq cPQ)) in compared.
  rewrite trans_subst in compared. cbn [map] in compared.
  exists sPb, Pb. split.
  - cbn [direct_spine_interpolant].
    eapply direct_bind_some; [exact view|]. cbv beta iota.
    eapply direct_bind_some; [exact hc|].
    eapply direct_bind_some; [exact runQ|].
    eapply direct_bind_some; [exact run'|].
    eapply direct_bind_some; [exact compared|]. apply hasdef_ret.
  - pose proof (hR := type_Prod Σ _ nE E Pb sE sPb ltE hPb).
    apply sq. eexists. split; [exact hR|split].
    + exact (raise_prod _ _ _ _ nE sE sC E C nE sE sPb E Pb cBg (chain_nil _ _ _) (chain_nil _ _ _) rCP).
    + exact (raise_prod _ _ _ _ nE sE sPb E Pb na sA sB A B (chain_nil _ _ _) cAE (chain_nil _ _ _)
        (raise_move_vass wfΣ (typing_wf_local hB) cAE rPB)).
Qed.
End Spines.

(** The zeta conversion behind the let check: under a definition, a type is
    convertible to its lift after substituting the definition's body. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec PCUICSubstCongr PCUICProofSubstitution PCUICConversionChain PCUICWeakeningTyp PCUICContextConversionTyp.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Zeta.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma zeta_well_subst {Γ na s b D} :
  wf_local Σ (Γ ,, vdef na s b D) ->
  Σ ;;; Γ ,, vdef na s b D ⊢ ((lift0 1 b) ⋅ ↑) : Γ ,, vdef na s b D.
Proof using All.
  intro hw.
  pose proof (hb := unlift_TermTyp (All_local_env_tip hw).2).
  split.
  - intros [|x] decl hn.
    + cbn in hn. injection hn as <-. cbn.
      pose proof (h := weakening Σ Γ [vdef na s b D] b D wfΣ hw hb). cbn in h.
      eapply meta_conv; [exact h|]. sigma. reflexivity.
    + cbn. eapply meta_conv; [exact (type_Rel Σ _ (S x) decl hw hn)|].
      sigma. apply inst_ext. intro k. reflexivity.
  - intros [|x] decl hn c hc.
    + right. cbn in hn. injection hn as <-. cbn in hc. injection hc as <-.
      cbn. sigma. reflexivity.
    + left. exists (S x), decl. split; [reflexivity|]. split; [exact hn|]. rw hc. cbn. split.
      * f_equal. sigma. apply inst_ext. intro k. reflexivity.
      * sigma. apply inst_ext. intro k. reflexivity.
Qed.

Lemma zeta_chain {Γ na s b D T sT} :
  Σ ;;; Γ ,, vdef na s b D |- T : tSort sT ->
  Chain Σ (Γ ,, vdef na s b D) T (lift0 1 (T {0 := b})).
Proof using All.
  intro hT.
  pose proof (hw := typing_wf_local hT).
  assert (cs : conv_subst (Σ := Σ) (Γ ,, vdef na s b D) (Γ ,, vdef na s b D) ids ((lift0 1 b) ⋅ ↑)
    (Γ ,, vdef na s b D) (Γ ,, vdef na s b D)).
  { refine {| cs_wf := hw; cs_wf' := hw; cs_srcwf := hw;
      cs_left := well_subst_identity hw; cs_right := zeta_well_subst hw;
      cs_cc := cumul_ctx_pb_refl hw; cs_src := cumul_ctx_pb_refl hw |}.
    intros [|x] decl hn.
    - cbn in hn. injection hn as <-. cbn. rw subst_ids.
      eapply cumul_rel with (decl := vdef na s b D); [exact hw|reflexivity|reflexivity].
    - cbn. apply cumul_Refl. rw subst_ids. exact (type_Rel Σ _ (S x) decl hw hn). }
  pose proof (c := typing_subst_congr (wfΣ := wfΣ) hT _ _ _ _ _ cs).
  rw !subst_ids in c. cbn in c.
  assert (e : T.[lift0 1 b ⋅ ↑] = lift0 1 (T {0 := b})).
  { rw /subst1 subst0_inst. sigma. apply inst_ext. intros [|k]; reflexivity. }
  rw e in c.
  eapply chain_cons; [exists sT; exact c|apply chain_nil].
Qed.
End Zeta.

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
Import TemplateConversionEnvironmentModel TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBidirectional TemplateRecursiveTyping TemplateAnnotationSearch TemplateDirectCheckApplication TemplateDirectCheck TemplateDirectCheckEliminations TemplateRecovery TemplateCheckCompleteness.
Import TemplateDirectConversionModel TemplateConversionTwoContexts.
Import Util Partial.
Import Equations.
Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICConversionChain PCUICAnnotatedTypingUnique PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICArityRaise.
From MetaRocq.SafeChecker Require Import PCUICRaiseInterpolation PCUICSyntacticRaise.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible PCUICWeakeningTyp.
From MetaRocq.SafeChecker Require Import TemplateCheckCompleteness.
From MetaRocq.PCUIC.Conversion Require Import PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICChainCollapse PCUICNormalSound.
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


Definition direct_rigid (raw : Ast.term) : bool :=
  match raw with
  | Ast.tLambda _ _ _ | Ast.tLetIn _ _ _ _ => false
  | Ast.tApp f (_ :: _) => negb (direct_redex_head f)
  | _ => true
  end.

Lemma direct_check_with_rigid declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes} valid_instance infer raw Γ A :
  direct_rigid raw = true ->
  direct_check_with declarations universes valid_instance infer raw Γ A =
  direct_check declarations universes Γ (infer raw Γ) A.
Proof.
  destruct raw; cbn; try discriminate; try reflexivity.
  destruct (direct_redex_head raw), args; cbn; first [reflexivity|discriminate].
Qed.

Section Ready.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Definition direct_infer_with (settings : direct_complete_settings Σ) :=
  @template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
    settings.(direct_complete_signatures) settings.(direct_complete_backend)
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard).

Definition direct_check_term (settings : direct_complete_settings Σ) :=
  @direct_check_with settings.(direct_complete_declarations) (template_universes Σ)
    settings.(direct_complete_signatures) settings.(direct_complete_backend)
    settings.(direct_complete_instance) (direct_infer_with settings).

(** The readiness of a typed term at its type [A] (note 67): inference returns
    a sorted [B] raising syntactically to [A], chained to [A] when the term is
    rigid unless [A] is a sort, and checking accepts every sorted [P] between
    [B] and [A], or raised from [B] into a sort. *)
Definition direct_ready_spec (settings : direct_complete_settings Σ) Γ t A : Prop :=
  exists B sB,
    ∥ typing Σ Γ B (tSort sB) * (SynRaise Σ Γ B A *
      (direct_rigid (trans t) = true -> Chain Σ Γ B A + {a & Chain Σ Γ A (tSort a)})) ∥ /\
    direct_infer_with settings (trans t) (trans_local Γ) ↦ Some (trans B) /\
    forall P sP, typing Σ Γ P (tSort sP) -> Raise Σ Γ B P ->
      Raise Σ Γ P A + {p & Chain Σ Γ P (tSort p)} ->
      direct_check_term settings (trans t) (trans_local Γ) (trans P) ↦ Some tt.

Definition direct_ready_at (settings : direct_complete_settings Σ) Γ t A : Type :=
  typing Σ Γ t A *
  (@direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures)
    settings.(direct_complete_instance) (trans t) = trans t) *
  direct_ready_spec settings Γ t A.

Lemma direct_ready_at_ready settings Γ t A :
  direct_ready_at settings Γ t A -> direct_ready settings Γ t.
Proof.
  intros [[typed view] spec].
  split; [exact view|]. destruct spec as [B [sB [[[hB [syn _]]] [run _]]]]. exists A, B, sB. split; [|exact run].
  constructor. split; [split; [exact typed|exact hB]|]. exact (syn_raise_raise syn).
Qed.

Lemma direct_ready_at_accepted settings Γ t A :
  direct_ready_at settings Γ t A ->
  direct_check_accepted Σ Γ t (direct_check_term settings (trans t) (trans_local Γ)).
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  intros [[typed _] [B [sB [[[hB [syn _]]] [_ check]]]]] A' s typed' sorted.
  pose proof (c := typing_unique wfΣ _ _ _ _ typed typed').
  apply (check A' s sorted).
  - exact (raise_chain_right Σ (syn_raise_raise syn) c).
  - left. exact (raise_chain _ _ _ _ (chain_sym c)).
Qed.

Lemma direct_ready_rigid settings Γ t A B sB (typed : typing Σ Γ t A)
    (rigid : direct_rigid (trans t) = true) (hB : typing Σ Γ B (tSort sB))
    (run : direct_infer_with settings (trans t) (trans_local Γ) ↦ Some (trans B))
    (raised : Raise Σ Γ B A) (shape : Chain Σ Γ B A + {a & Chain Σ Γ A (tSort a)}) :
  direct_ready_spec settings Γ t A.
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  pose proof (hInj := settings.(direct_complete_injectivity)).
  pose proof (hNorm := settings.(direct_complete_normalization)).
  pose proof (hComparison := settings.(direct_complete_comparison)).
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (translated := settings.(direct_complete_translation)).
  pose proof (conversion := settings.(direct_complete_conversion)).
  pose proof (wΓ := typing_wf_local typed).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sA hA].
  assert (sortwf : forall a, Chain Σ Γ A (tSort a) -> wf_sort Σ a).
  { intros a cA. destruct (chain_target_sorted_any wfΣ cA sA hA) as [sa ha].
    exact (typing_sort_wf wfΣ ha). }
  exists B, sB. split; [|split; [exact run|]].
  - constructor. split; [exact hB|]. split; [|intros _; exact shape].
    destruct shape as [c|[a cA]]; [exact (syn_chain _ _ _ _ c)|].
    destruct (raise_to_sort wfΣ hNorm hInj wΓ (sortwf a cA) (raise_chain_right Σ raised cA)) as [b [cB lb]].
    exact (syn_sort _ _ _ _ _ _ cB (chain_sym cA) (sortwf a cA) lb).
  - intros P sP hP rBP shapeP.
    unfold direct_check_term. rw direct_check_with_rigid; [exact rigid|].
    eapply (direct_check_raise_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
      Γ B P sB sP _ hB hP rBP); [|exact run].
    destruct shapeP as [rPA|[p cP]]; [|right; exists p; exact (sq cP)].
    destruct shape as [cBA|[a cA]].
    + left. constructor. exact (interpolate_chain wfΣ hNorm hInj hComparison hB hP rBP rPA cBA).
    + right. destruct (raise_to_sort wfΣ hNorm hInj wΓ (sortwf a cA) (raise_chain_right Σ rPA cA)) as [p [cP _]].
      exists p. exact (sq cP).
Qed.

Lemma direct_ready_exact settings Γ t A (typed : typing Σ Γ t A)
    (rigid : direct_rigid (trans t) = true)
    (run : direct_infer_with settings (trans t) (trans_local Γ) ↦ Some (trans A)) :
  direct_ready_spec settings Γ t A.
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sA hA].
  exact (direct_ready_rigid settings Γ t A A sA typed rigid hA run (raise_refl _ _ _) (inl (chain_nil _ _ _))).
Qed.

Lemma direct_ready_sorted settings Γ t A a (typed : typing Σ Γ t A)
    (rigid : direct_rigid (trans t) = true) (cA : Chain Σ Γ A (tSort a))
    (accepted : direct_inference_accepts Σ Γ t (direct_infer_with settings (trans t) (trans_local Γ))) :
  direct_ready_spec settings Γ t A.
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  destruct accepted as [A' [B [sB [[[[typed' hB] r]] run]]]].
  exact (direct_ready_rigid settings Γ t A B sB typed rigid hB run
    (raise_chain_right Σ r (typing_unique wfΣ _ _ _ _ typed' typed)) (inr (a; cA))).
Qed.

End Ready.

Definition direct_erasure_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ Γ t (A : term) : Type :=
  forall settings : direct_complete_settings Σ, direct_ready_at settings Γ t A.

Definition direct_complete_judgment {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ Γ (j : judgment) : Type :=
  {s : sort & typing Σ Γ j.(j_typ) (tSort s) * direct_erasure_complete Σ Γ j.(j_typ) (tSort s)} *
  option_default (fun t => direct_erasure_complete Σ Γ t j.(j_typ)) j.(j_term) unit.

Lemma direct_complete_judgment_intro {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ j} :
  lift_typing_conj (typing Σ) (direct_erasure_complete Σ) Γ j -> direct_complete_judgment Σ Γ j.
Proof.
  destruct j as [[t|] A s rel]; intros [term_info [u [type_info conditions]]];
    split; [exists u; exact type_info|exact term_info.2|exists u; exact type_info|exact tt].
Qed.

Section Helpers.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Definition direct_view_with (settings : direct_complete_settings Σ) :=
  @direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance).

Definition direct_check_inputs (settings : direct_complete_settings Σ) Γ (args : list Ast.term) :=
  map (fun a => (direct_view_with settings a, direct_check_term settings a (trans_local Γ))) args.

Lemma direct_arguments_ready {Γ args Δ}
    (typed : ctx_inst (fun Γ t A => typing Σ Γ t A * direct_erasure_complete Σ Γ t A) Γ args Δ)
    (settings : direct_complete_settings Σ) : All (fun a => {A & direct_ready_at settings Γ a A}) args.
Proof.
  induction typed as [|na s A a args Δ [ha ready] tail ih|na s b A args Δ tail ih].
  - constructor.
  - constructor; [exact (A; ready settings)|exact ih].
  - exact ih.
Qed.

Lemma direct_ready_views {Γ args} (settings : direct_complete_settings Σ)
    (ready : All (fun a => {A & direct_ready_at settings Γ a A}) args) :
  map (direct_view_with settings) (map trans args) = map trans args.
Proof. induction ready as [|a args [A [[_ view] _]] _ IH]; cbn; [reflexivity|]. unfold direct_view_with in *. now rw view IH. Qed.

Lemma direct_ready_arguments {Γ args} (settings : direct_complete_settings Σ)
    (ready : All (fun a => {A & direct_ready_at settings Γ a A}) args) :
  All2 (fun a input => trans a = input.1 /\ direct_check_accepted Σ Γ a input.2) args
    (direct_check_inputs settings Γ (map trans args)).
Proof.
  induction ready as [|a args [A ready] _ IH]; cbn; [constructor|].
  constructor; [|exact IH]. split; [symmetry; exact ready.1.2|].
  exact (direct_ready_at_accepted settings Γ a A ready).
Qed.

End Helpers.


(** A redex application checked against [P]: the head is checked against the
    product [S] the last argument's interpolation produces. *)
Lemma direct_redex_check_snoc declarations universes
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes} valid_sort valid_instance guard raw a Γ P S X
    (shape : application_shape raw) (redex : direct_redex_head (application_head raw) = true)
    (infer_raw : template_direct_infer_terms declarations universes valid_sort valid_instance guard raw Γ ↦ Some X)
    (step : direct_spine_interpolant declarations universes Γ X
      [(direct_cast_view declarations valid_instance a,
        direct_check_with declarations universes valid_instance
          (template_direct_infer_terms declarations universes valid_sort valid_instance guard) a Γ)] P ↦ Some S)
    (base : direct_spine_interpolant declarations universes Γ X [] S ↦ Some S)
    (checked : direct_check_with declarations universes valid_instance
      (template_direct_infer_terms declarations universes valid_sort valid_instance guard) raw Γ S ↦ Some tt) :
  direct_check_with declarations universes valid_instance
    (template_direct_infer_terms declarations universes valid_sort valid_instance guard) (Ast.mkApps raw [a]) Γ P ↦ Some tt.
Proof.
  destruct raw; cbn [application_head direct_redex_head] in redex; try discriminate redex.
  - cbn [Ast.mkApps direct_check_with direct_redex_head]. unfold direct_check_spine.
    eapply direct_bind_some; [exact infer_raw|]. eapply direct_bind_some; [exact step|exact checked].
  - cbn [Ast.mkApps direct_check_with direct_redex_head]. unfold direct_check_spine.
    eapply direct_bind_some; [exact infer_raw|]. eapply direct_bind_some; [exact step|exact checked].
  - destruct shape as [notapp nonempty].
    destruct args as [|a0 args]; [cbn in nonempty; lia|].
    assert (redex' : direct_redex_head raw = true)
      by (destruct raw; cbn in notapp, redex |- *; first [discriminate|exact redex]).
    clear redex. rename redex' into redex.
    cbn [Ast.mkApps direct_check_with] in checked |- *. rw redex in checked |- *.
    destruct (direct_bind_inv _ _ _ checked) as [X0 [inferX0 rest]].
    destruct (direct_bind_inv _ _ _ rest) as [R [interp checkR]].
    assert (headless : direct_saturated declarations raw #|a0 :: args| = false).
    { destruct raw; cbn in redex; try discriminate; reflexivity. }
    cbn [template_direct_infer_terms] in infer_raw. rw notapp headless in infer_raw.
    destruct (direct_spine_reaches _ _ _ _ infer_raw) as [X1 [inferX1 reach]].
    pose proof (direct_hasdef_unique _ _ _ inferX0 inferX1) as e. injection e as <-.
    unfold direct_check_spine.
    eapply direct_bind_some; [exact inferX0|].
    eapply direct_bind_some; [|exact checkR].
    rw map_app.
    refine (direct_spine_interpolant_snoc _ _ _ _ _ _ _ _ _ interp).
    intros Y reachY. rw (direct_reaches_unique _ _ _ _ _ reachY reach). split; [exact step|exact base].
Qed.


Lemma direct_rigid_application raw x (shape : application_shape raw) :
  direct_rigid (Ast.mkApps raw [x]) = negb (direct_redex_head (application_head raw)).
Proof.
  destruct raw; try reflexivity.
  destruct shape as [notapp nonempty]. destruct args as [|y args]; [cbn in nonempty; lia|].
  destruct raw; cbn in notapp |- *; first [discriminate|reflexivity].
Qed.

Lemma direct_rigid_head raw (shape : application_shape raw) :
  direct_redex_head (application_head raw) = false -> direct_rigid raw = true.
Proof.
  intros h. destruct raw; cbn in h |- *; try discriminate; try reflexivity.
  destruct shape as [notapp nonempty]. destruct args as [|y args]; [cbn in nonempty; lia|].
  destruct raw; cbn in notapp, h |- *; first [discriminate|reflexivity].
Qed.

Section ReadyCases.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Ltac ready_fields settings :=
  pose proof (wfΣ := settings.(direct_complete_environment));
  pose proof (hInj := settings.(direct_complete_injectivity));
  pose proof (hNorm := settings.(direct_complete_normalization));
  pose proof (hComparison := settings.(direct_complete_comparison));
  pose proof (hHeads := comparison_neutral_injectivity hComparison);
  pose proof (translated := settings.(direct_complete_translation));
  pose proof (conversion := settings.(direct_complete_conversion)).

Lemma direct_ready_chain (settings : direct_complete_settings Σ) Γ t A B (typed : typing Σ Γ t B) (c : Chain Σ Γ A B) :
  direct_ready_at settings Γ t A -> direct_ready_at settings Γ t B.
Proof.
  intros [[_ view] spec]. split; [split; [exact typed|exact view]|].
  destruct spec as [X [sX [[[hX [syn rig]]] [run check]]]].
  exists X, sX. split; [|split; [exact run|]].
  - constructor. split; [exact hX|]. split; [exact (syn_chain_right syn c)|].
    intros rigid. destruct (rig rigid) as [cXA|[a cA]].
    + left. exact (chain_trans cXA c).
    + right. exists a. exact (chain_trans (chain_sym c) cA).
  - intros P sP hP rXP shape. apply (check P sP hP rXP).
    destruct shape as [rPB|sorted]; [left; exact (raise_chain_right Σ rPB (chain_sym c))|right; exact sorted].
Qed.

Lemma direct_ready_up (settings : direct_complete_settings Σ) Γ A s s' (ws' : wf_sort Σ s') (l : leq_sort (global_ext_constraints Σ) s s')
    (typedUp : typing Σ Γ (tUp s s' A) (tSort s')) :
  direct_ready_at settings Γ A (tSort s) -> direct_ready_at settings Γ (tUp s s' A) (tSort s').
Proof.
  ready_fields settings.
  intros [[typed view] spec].
  pose proof (wΓ := typing_wf_local typed).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [ss hs].
  pose proof (ws := typing_sort_wf wfΣ hs).
  split; [split; [exact typedUp|exact view]|].
  destruct spec as [X [sX [[[hX [syn rig]]] [run check]]]].
  exists X, sX. split; [|split; [exact run|]].
  - constructor. split; [exact hX|]. split; [exact (syn_up wfΣ hNorm hInj wΓ ws ws' l syn)|].
    intros _. right. exists s'. exact (chain_nil _ _ _).
  - intros P sP hP rXP shape. apply (check P sP hP rXP). right.
    destruct shape as [rP|sorted]; [|exact sorted].
    destruct (raise_to_sort wfΣ hNorm hInj wΓ ws' rP) as [p [cP _]]. exists p. exact cP.
Qed.

Lemma direct_ready_typed (settings : direct_complete_settings Σ) Γ t A (typed : typing Σ Γ t A) (rigid : direct_rigid (trans t) = true)
    (view : direct_view_with settings (trans t) = trans t)
    (inferred : exists B, ∥ typing Σ Γ t B ∥ /\
      direct_infer_with settings (trans t) (trans_local Γ) ↦ Some (trans B)) :
  direct_ready_at settings Γ t A.
Proof.
  pose proof (wfΣ := settings.(direct_complete_environment)).
  split; [split; [exact typed|exact view]|].
  destruct inferred as [B [[typedB] run]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedB) as [sB hB].
  pose proof (c := typing_unique wfΣ _ _ _ _ typedB typed).
  exact (direct_ready_rigid settings Γ t A B sB typed rigid hB run (raise_chain _ _ _ _ c) (inl c)).
Qed.

Lemma direct_ready_sorted_at (settings : direct_complete_settings Σ) Γ t A a (typed : typing Σ Γ t A)
    (rigid : direct_rigid (trans t) = true)
    (view : direct_view_with settings (trans t) = trans t) (cA : Chain Σ Γ A (tSort a))
    (accepted : direct_inference_accepts Σ Γ t (direct_infer_with settings (trans t) (trans_local Γ))) :
  direct_ready_at settings Γ t A.
Proof.
  split; [split; [exact typed|exact view]|].
  exact (direct_ready_sorted settings Γ t A a typed rigid cA accepted).
Qed.

Lemma direct_ready_lambda (settings : direct_complete_settings Σ) Γ na A b B sa sb
    (typed : typing Σ Γ (tLambda na sa sb A B b) (tProd na sa sb A B))
    (typedA : typing Σ Γ A (tSort sa)) (sortedB : typing Σ (Γ ,, vass na sa A) B (tSort sb))
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (readyA : direct_ready_at settings Γ A (tSort sa))
    (readyb : direct_ready_at settings (Γ ,, vass na sa A) b B) :
  direct_ready_at settings Γ (tLambda na sa sb A B b) (tProd na sa sb A B).
Proof.
  ready_fields settings.
  pose proof (wΓ := typing_wf_local typedA).
  assert (lt : lift_typing typing Σ Γ (j_vass_s na A sa)).
  { split; [exact tt|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel]. }
  assert (wΓA : wf_local Σ (Γ ,, vass na sa A)) by (constructor; [exact wΓ|exact lt]).
  pose proof (acceptedA := (direct_ready_at_ready settings _ _ _ readyA).2).
  pose proof (viewA := readyA.1.2).
  destruct readyb as [[typedb viewb] specb].
  split; [split; [exact typed|]|].
  { cbn [trans]. unfold direct_view_with in *. cbn [direct_cast_view]. now rw viewA viewb. }
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  destruct specb as [Bb [sBb [[[hBb [synb _]]] [runb checkb]]]].
  exists (tProd na sa sBb A Bb), (Sort.sort_of_product sa sBb).
  split; [|split].
  - constructor. split; [apply type_Prod; [exact lt|exact hBb]|]. split.
    + exact (syn_prod _ _ _ na sa sBb A Bb na sa sb A B (chain_nil _ _ _) (chain_nil _ _ _) synb).
    + cbn. discriminate.
  - unfold direct_infer_with in *. cbn [trans template_direct_infer_terms]. unfold direct_view_with in viewA. rw viewA.
    unfold direct_lambda. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact runb|apply hasdef_ret].
  - intros P sP hP rIP shape.
    assert (hI : typing Σ Γ (tProd na sa sBb A Bb) (tSort (Sort.sort_of_product sa sBb)))
      by (apply type_Prod; [exact lt|exact hBb]).
    destruct shape as [rPA|[p cP]]; cycle 1.
    { exfalso.
      destruct (chain_target_sorted_any wfΣ cP sP hP) as [sp hp].
      pose proof (wp := typing_sort_wf wfΣ hp).
      destruct (raise_to_sort wfΣ hNorm hInj wΓ wp (raise_chain_right Σ rIP cP)) as [a [cIa _]].
      destruct (chain_target_sorted_any wfΣ cIa _ hI) as [sa0 ha0].
      exact (chain_prod_sort_absurd wfΣ hNorm hInj wΓ (typing_sort_wf wfΣ ha0) cIa). }
    destruct (direct_head_whnf wfΣ hInj hHeads hNorm hComparison translated conversion Γ P sP hP)
      as [H [runH [[hH [cPH whH]]]]].
    pose proof (rHA := raise_chain_left Σ (chain_sym cPH) rPA).
    destruct (raise_prod_target wfΣ hNorm hInj hH whH rHA) as [na' [sa1 [sb1 [A' [B' ->]]]]].
    pose proof (rIH := raise_chain_right Σ rIP cPH).
    destruct (inversion_tProd hH) as [ltA' hB'].
    destruct (raise_prod_codomain wfΣ hNorm hInj hH (type_Prod _ _ _ _ _ _ _ lt sortedB) ltac:(constructor; [exact wΓ|exact ltA']) rHA) as [cAA' rB'B].
    destruct (raise_prod_codomain wfΣ hNorm hInj hI hH wΓA rIH) as [_ rBbB'].
    pose proof (tr := normal_ctx_transport_vass_chain wfΣ (na' := na') (s' := sa1) wΓA cAA').
    pose proof (hB'A := transport_typing tr hB').
    pose proof (rB'B' := raise_move_vass wfΣ wΓA cAA' rB'B).
    destruct ltA' as [_ [sA' [hA' _]]].
    destruct (@direct_model_types_total cf gc pc pst Σ _ _ conversion Γ A A' _ _ typedA hA') as [answer [runC iff]].
    pose proof (same := proj2 iff (sq cAA')). subst answer.
    unfold direct_check_term. cbn [trans direct_check_with]. unfold direct_view_with in viewA. rw viewA.
    unfold direct_check_lambda. eapply direct_bind_some; [exact runH|]. cbn [trans].
    eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact runC|].
    exact (checkb B' _ hB'A rBbB' (inl rB'B')).
Qed.
Lemma direct_ready_let (settings : direct_complete_settings Σ) Γ na b A t B sa sb
    (typed : typing Σ Γ (tLetIn na sa b A t B) (B {0 := b}))
    (typedA : typing Σ Γ A (tSort sa)) (sortedB : typing Σ (Γ ,, vdef na sa b A) B (tSort sb))
    (rel : relevance_of_sort sa = na.(binder_relevance))
    (readyA : direct_ready_at settings Γ A (tSort sa))
    (readyb : direct_ready_at settings Γ b A)
    (readyt : direct_ready_at settings (Γ ,, vdef na sa b A) t B) :
  direct_ready_at settings Γ (tLetIn na sa b A t B) (B {0 := b}).
Proof.
  ready_fields settings.
  pose proof (wΓ := typing_wf_local typedA).
  pose proof (typedb := readyb.1.1).
  assert (lt : lift_typing typing Σ Γ (Judge (Some b) A (Some sa) (Some na.(binder_relevance)))).
  { split; [exact typedb|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel]. }
  assert (wΓd : wf_local Σ (Γ ,, vdef na sa b A)) by (constructor; [exact wΓ|exact lt]).
  pose proof (acceptedA := (direct_ready_at_ready settings _ _ _ readyA).2).
  pose proof (acceptedb := direct_ready_at_accepted settings _ _ _ readyb).
  pose proof (viewA := readyA.1.2). pose proof (viewb := readyb.1.2).
  destruct readyt as [[typedt viewt] spect].
  split; [split; [exact typed|]|].
  { cbn [trans]. unfold direct_view_with in *. cbn [direct_cast_view]. now rw viewA viewb viewt. }
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ typedA acceptedA)
    as [sa' [readA [la wa]]].
  assert (relevance : eqb (relevance_of_sort sa') na.(binder_relevance) = true).
  { now rw (leq_relevance_eq la) rel eqb_refl. }
  destruct spect as [Bt [sBt [[[hBt [synt _]]] [runt checkt]]]].
  exists (Bt {0 := b}), sBt.
  split; [|split].
  - constructor. split; [exact (PCUICSubstitution.substitution_let hBt)|]. split.
    + exact (syn_substitution wfΣ (Γ' := [vdef na sa b A]) (Δ := []) (PCUICSubslet.subslet_def_tip typedb) synt).
    + cbn. discriminate.
  - unfold direct_infer_with in *. cbn [trans template_direct_infer_terms]. unfold direct_view_with in viewA, viewb.
    rw viewA viewb.
    unfold direct_let. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact (acceptedb _ _ typedb typedA)|].
    eapply direct_bind_some; [exact runt|]. cbn [trans]. rw trans_subst. apply hasdef_ret.
  - intros P sP hP rIP shape.
    pose proof (hP' := PCUICWeakeningTyp.weakening _ Γ [vdef na sa b A] P (tSort sP) wfΣ wΓd hP).
    pose proof (cBt := zeta_chain wfΣ hBt).
    pose proof (cB := zeta_chain wfΣ sortedB).
    pose proof (rW := raise_weakening wfΣ (Γ' := []) (Γ'' := [vdef na sa b A]) wΓd rIP).
    pose proof (rBtP := raise_chain_left Σ cBt rW).
    unfold direct_check_term. cbn [trans direct_check_with]. unfold direct_view_with in viewA, viewb.
    rw viewA viewb.
    unfold direct_check_let. eapply direct_bind_some; [exact readA|]. rw relevance.
    eapply direct_bind_some; [exact (acceptedb _ _ typedb typedA)|].
    rw -trans_lift.
    apply (checkt (lift0 1 P) sP hP' rBtP).
    destruct shape as [rPB|[p cP]].
    + left. pose proof (rPBW := raise_weakening wfΣ (Γ' := []) (Γ'' := [vdef na sa b A]) wΓd rPB).
      exact (raise_chain_right Σ rPBW (chain_sym cB)).
    + right. exists p. exact (chain_weakening_0 wfΣ (Γ' := [vdef na sa b A]) wΓd cP).
Qed.
Lemma direct_ready_app (settings : direct_complete_settings Σ) Γ f na A B sA sB a
    (typed : typing Σ Γ (tApp na sA sB A B f a) (B {0 := a}))
    (hf : typing Σ Γ f (tProd na sA sB A B)) (ha : typing Σ Γ a A)
    (readyf : direct_ready_at settings Γ f (tProd na sA sB A B))
    (readya : direct_ready_at settings Γ a A) :
  direct_ready_at settings Γ (tApp na sA sB A B f a) (B {0 := a}).
Proof.
  ready_fields settings.
  pose proof (wΓ := typing_wf_local ha).
  pose proof (ordinary := typed_function_ordinary_head wfΣ hInj hHeads hNorm hf na sA sB A B hf).
  pose proof (shape := erased_application_shape f).
  pose proof (accepteda := direct_ready_at_accepted settings _ _ _ readya).
  pose proof (viewa := readya.1.2).
  destruct readyf as [[_ viewf] specf].
  assert (eapp : trans (tApp na sA sB A B f a) = Ast.mkApps (trans f) [trans a]) by reflexivity.
  split; [split; [exact typed|]|].
  { rw eapp. unfold direct_view_with in *.
    rw (direct_view_application _ _ _ _ shape ordinary) viewf viewa. reflexivity. }
  destruct specf as [Bf [sBf [[[hBf [synf rigf]]] [runf checkf]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [sP hP].
  destruct (direct_view_syn wfΣ hInj hHeads hNorm hComparison translated conversion Γ Bf sBf na sA sB A B sP hBf hP synf)
    as [nE [sE [sC [E [C [view [[sH [hH [cBf [cAE synC]]]]]]]]]]].
  destruct (inversion_tProd hH) as [ltE hC].
  destruct ltE as [_ [sE' [hE _]]].
  pose proof (haE := chain_retype wfΣ cAE ha).
  pose proof (hc := accepteda E _ haE hE).
  pose proof (hBres := subst_sorted wfΣ (Γ' := [vass nE sE E]) (Δ := []) (PCUICSubslet.subslet_ass_tip haE) hC).
  pose proof (synres := syn_substitution0 wfΣ haE synC).
  assert (runres : direct_infer_with settings (trans (tApp na sA sB A B f a)) (trans_local Γ) ↦ Some (trans (C {0 := a}))).
  { rw eapp. unfold direct_infer_with in *. unfold direct_view_with in viewa.
    rw (direct_infer_application _ _ _ _ _ _ _ _ shape ordinary) viewa.
    unfold direct_apply, direct_application.
    eapply direct_bind_some; [|rw trans_subst; apply hasdef_ret].
    eapply direct_bind_some; [exact runf|].
    eapply direct_bind_some; [exact view|].
    eapply direct_bind_some; [exact hc|apply hasdef_ret]. }
  destruct (direct_redex_head (application_head (trans f))) eqn:redex.
  - exists (C {0 := a}), sC.
    split; [|split; [exact runres|]].
    + constructor. split; [exact hBres|]. split; [exact synres|].
      rw eapp (direct_rigid_application _ _ shape) redex. discriminate.
    + intros Pt sPt hPt rIP shapeP.
      destruct (direct_spine_step wfΣ hInj hHeads hNorm hComparison translated conversion Γ Bf sBf na sA sB A B sP a
        (direct_check_term settings (trans a) (trans_local Γ)) Pt sPt nE sE sC E C sH hBf hP ha hPt view hH cBf cAE synC hc
        rIP shapeP) as [sPb [Pb [step [[sR [hS [rBfS rSP]]]]]]].
      pose proof (base := direct_base_product wfΣ hInj hHeads hNorm hComparison translated conversion Γ Bf sBf nE sE sPb E Pb sR hBf hS).
      pose proof (checked := checkf _ sR hS rBfS (inl rSP)).
      set ca := direct_check_term settings (trans a) (trans_local Γ) in step.
      rw eapp. unfold direct_check_term, direct_infer_with in *. unfold direct_view_with in viewa.
      rw -viewa in step.
      exact (direct_redex_check_snoc _ _ _ _ _ _ _ _ _ _ _ shape redex runf step base checked).
  - pose proof (rigidf := direct_rigid_head _ shape redex).
    assert (rigid : direct_rigid (trans (tApp na sA sB A B f a)) = true).
    { rw eapp (direct_rigid_application _ _ shape) redex. reflexivity. }
    destruct (rigf rigidf) as [cfP|[s0 cs]].
    + pose proof (cod := PCUICSafeConversionElChains.chain_products_codomains wfΣ hNorm hInj hH (chain_trans (chain_sym cBf) cfP)).
      pose proof (ch := chain_substitution wfΣ (Γ' := [vass nE sE E]) (Δ := []) (PCUICSubslet.subslet_ass_tip haE) cod).
      exact (direct_ready_rigid settings Γ _ _ _ _ typed rigid hBres runres (raise_chain _ _ _ _ ch) (inl ch)).
    + exfalso.
      destruct (chain_target_sorted_any wfΣ cs _ hP) as [s1 hs1].
      exact (chain_prod_sort_absurd wfΣ hNorm hInj wΓ (typing_sort_wf wfΣ hs1) cs).
Qed.
End ReadyCases.

Definition direct_complete_branch_condition {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ Γ ci p ps md id ptm i cd br : Type :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (unit * ((typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 * direct_erasure_complete Σ (Γ ,,, cbty.1) br.(bbody) cbty.2) *
    (typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps) * direct_erasure_complete Σ (Γ ,,, cbty.1) cbty.2 (tSort ps)))).

Lemma direct_branches_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ ci p md id k cds brs}
    (typed : All2i (direct_complete_branch_condition Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs)
    (settings : direct_complete_settings Σ) :
  All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs *
  All (fun br => {A & direct_ready_at settings (Γ ,,, inst_case_branch_context p br) br.(bbody) A}) brs.
Proof.
  induction typed as [k|k cd br cds brs [cache [unused [[hb body] [hT ty]]]] tail [typed ready]].
  - split; constructor.
  - split.
    + constructor; [|exact typed]. split; [exact cache|]. split; [exact (typing_wf_local hb)|split; assumption].
    + constructor; [|exact ready]. pose proof (one := body settings).
      rw case_branch_type_fst (case_branch_context_eq (p := p) cache) in one. exact (_; one).
Qed.

Lemma direct_recursive_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ Ξ ds}
    (types : All (on_def_type (direct_complete_judgment Σ) Γ) ds)
    (bodies : All (on_def_body (direct_complete_judgment Σ) Ξ Γ) ds)
    (settings : direct_complete_settings Σ) :
  All (fun d => {A & direct_ready_at settings Γ d.(dtype) A}) ds *
  All (fun d => {A & direct_ready_at settings (Γ ,,, Ξ) d.(dbody) A}) ds.
Proof.
  split.
  - eapply All_impl; [exact types|]. intros d [[u [hu ready]] unused]. exact (_; ready settings).
  - eapply All_impl; [exact bodies|]. intros d [unused ready]. exact (_; ready settings).
Qed.

Definition direct_complete_recursive_inputs {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ}
    (settings : direct_complete_settings Σ) Γ (ds : list (TemplateBasicAst.def Ast.term)) : list direct_recursive_input :=
  map (fun d => (TemplateBasicAst.map_def (direct_view_with settings) (direct_view_with settings) d,
    ((fun _ : unit => direct_infer_with settings d.(TemplateBasicAst.dtype) (trans_local Γ)),
     (fun Ξ => direct_check_term settings d.(TemplateBasicAst.dbody) Ξ)))) ds.

Lemma direct_recursive_inputs_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ Ξ ds}
    (settings : direct_complete_settings Σ)
    (types : All (fun d => {A & direct_ready_at settings Γ d.(dtype) A}) ds)
    (bodies : All (fun d => {A & direct_ready_at settings (Γ ,,, Ξ) d.(dbody) A}) ds) :
  let inputs := direct_complete_recursive_inputs settings Γ (map template_erased_definition ds) in
  (direct_recursive_definitions inputs = map template_erased_definition ds) *
  (All2 (fun i d => direct_inference_accepts Σ Γ d.(dtype) (i.2.1 tt)) inputs ds *
   All2 (fun i d => direct_check_accepted Σ (Γ ,,, Ξ) d.(dbody)
     (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs ds).
Proof.
  induction ds as [|d ds ih] in types, bodies |- *.
  - split; [reflexivity|]. split; constructor.
  - depelim types. depelim bodies. destruct (ih types bodies) as [erased [type_ready body_ready]].
    destruct s as [T readyT]. destruct s0 as [U readyU].
    split.
    + cbn [direct_complete_recursive_inputs direct_recursive_definitions map fst].
      unfold direct_recursive_definitions, direct_complete_recursive_inputs in erased.
      rw erased. f_equal.
      unfold TemplateBasicAst.map_def, template_erased_definition. cbn [TemplateBasicAst.dtype TemplateBasicAst.dbody
        TemplateBasicAst.dname TemplateBasicAst.rarg]. unfold direct_view_with. now rw readyT.1.2 readyU.1.2.
    + split; constructor; try assumption.
      * exact (direct_ready_at_ready settings _ _ _ readyT).2.
      * exact (direct_ready_at_accepted settings _ _ _ readyU).
Qed.

Lemma direct_ready_retype {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ}
    (settings : direct_complete_settings Σ) Γ t A B (hA : typing Σ Γ t A) (hB : typing Σ Γ t B) :
  direct_ready_at settings Γ t A -> direct_ready_at settings Γ t B.
Proof.
  exact (direct_ready_chain settings Γ t A B hB
    (typing_unique settings.(direct_complete_environment) Γ t A B hA hB)).
Qed.

Ltac direct_settings :=
  intros settings; pose (config := settings);
  destruct settings as [[wfΣ' hInj retro hNorm hComparison declarations signature_backend backend translated conversion] valid_sort valid_instance sorts instances guard sound complete];
  cbv beta iota zeta delta [direct_complete_model
    direct_model_declarations direct_model_signatures direct_model_backend
    direct_complete_declarations direct_complete_signatures direct_complete_backend
    direct_complete_sort direct_complete_instance direct_complete_guard];
  pose proof (hHeads := comparison_neutral_injectivity hComparison).

Ltac ready_unfold := unfold direct_view_with, direct_infer_with, direct_check_term.

Ltac old_ready h := exact (direct_ready_at_ready _ _ _ _ h).

Lemma direct_erasure_complete_env {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} :
  env_prop direct_erasure_complete direct_complete_judgment (fun _ _ => unit).
Proof.
  apply typing_ind_env.
  - intros Σ wfΣ Γ j hj. exact (direct_complete_judgment_intro hj).
  - intros. exact tt.
  - intros Σ wfΣ Γ hw n decl lookup ready.
    assert (typed : typing Σ Γ (tRel n) (lift0 (S n) decl.(decl_type))) by now apply type_Rel.
    direct_settings.
    apply (direct_ready_typed config Γ _ _ typed eq_refl eq_refl).
    exists (lift0 (S n) decl.(decl_type)). split; [exact (sq typed)|]. ready_unfold.
    cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
    rw nth_error_map lookup. cbn [option_map trans_decl TemplateBasicAst.decl_type].
    rw trans_lift. apply hasdef_ret.
  - intros Σ wfΣ Γ hw s ready valid.
    assert (typed : typing Σ Γ (tSort s) (tSort (Sort.super s))) by now apply type_Sort.
    direct_settings.
    apply (direct_ready_typed config Γ _ _ typed eq_refl eq_refl).
    exists (tSort (Sort.super s)). split; [exact (sq typed)|]. ready_unfold.
    cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer]. cbn [direct_complete_sort]. rw (proj2 (sorts s) valid). apply hasdef_ret.
  - intros Σ wfΣ Γ hw na A B sa sb ready hdecl [[u [hu domain]] unused] hB codomain.
    pose proof hdecl as declaration. destruct hdecl as [unused' [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    pose proof (typed := type_Prod Σ Γ na A B sa sb declaration hB).
    direct_settings.
    destruct (direct_ready_at_ready config _ _ _ (domain config)) as [viewA acceptA].
    destruct (direct_ready_at_ready config _ _ _ (codomain config)) as [viewB acceptB].
    refine (direct_ready_sorted_at config Γ _ _ _ typed eq_refl _ (chain_nil _ _ _) _).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans direct_cast_view]. now rw viewA viewB.
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms]. rw viewA.
      eapply (direct_product_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion Γ na A B sa sb _ _); eassumption.
  - intros Σ wfΣ Γ hw na A b B sa sb ready hdecl [[u [hu domain]] unused] hB codomain hb bodies settings.
    pose proof hdecl as declaration. destruct hdecl as [unused' [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    exact (direct_ready_lambda settings Γ na A b B sa sb (type_Lambda Σ Γ na A b B sa sb declaration hB hb) hA hB rel
      (direct_ready_retype settings Γ A _ _ hu hA (domain settings)) (bodies settings)).
  - intros Σ wfΣ Γ hw na b A t B sa sb ready hdecl [[u [hu domain]] values] hB codomain hb bodies settings.
    pose proof hdecl as declaration. destruct hdecl as [hvalue [sd [hA [[equal rel]]]]]. cbn in equal, rel. subst sd.
    exact (direct_ready_let settings Γ na b A t B sa sb (type_LetIn Σ Γ na b A t B sa sb declaration hB hb) hA hB rel
      (direct_ready_retype settings Γ A _ _ hu hA (domain settings)) (values settings) (bodies settings)).
  - intros Σ wfΣ Γ hw f na A B sa sb a ready hdecl domain hB codomain hf heads ha arguments settings.
    exact (direct_ready_app settings Γ f na A B sa sb a (type_App Σ Γ f na A B sa sb a hdecl hB hf ha) hf ha
      (heads settings) (arguments settings)).
  - intros Σ wfΣ Γ hw kn u decl global ready declared instance.
    assert (typed : typing Σ Γ (tConst kn u) (decl.(cst_type)@[u])) by (eapply type_Const; eassumption).
    direct_settings.
    apply (direct_ready_typed config Γ _ _ typed eq_refl eq_refl).
    exists (decl.(cst_type)@[u]). split; [exact (sq typed)|]. ready_unfold.
    cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
    exact (direct_constant_complete translated valid_instance instances kn u decl declared instance).
  - intros Σ wfΣ Γ hw ind u args md id declared global ready instance typed. direct_settings.
    pose proof (readyargs := direct_arguments_ready typed config).
    assert (typedargs : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u))).
    { eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1. }
    pose proof (saturated := direct_inductive_saturated wfΣ' translated _ _ _ _ _ _ declared typedargs).
    pose proof (views := direct_ready_views config readyargs).
    pose proof (accepted := direct_inductive_application_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion
      valid_instance instances _ _ _ _ _ _ _ hw declared instance typedargs (direct_ready_arguments config readyargs)).
    pose proof (typedI := type_Ind Σ Γ ind u args md id hw declared instance typedargs).
    apply (direct_ready_typed config Γ _ _ typedI ltac:(destruct args; reflexivity)).
    + ready_unfold. destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps direct_cast_view Ast.isApp direct_global_checked_view];
        cbn [map length] in saturated; unfold direct_global_checked_view; rw saturated; [reflexivity|].
      f_equal. exact views.
    + eexists. split; [exact (sq typedI)|]. ready_unfold.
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
    pose proof (typedC := type_Construct Σ Γ ind k u args md id cd hw declared instance typedargs).
    apply (direct_ready_typed config Γ _ _ typedC ltac:(destruct args; reflexivity)).
    + ready_unfold. destruct args; cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans map length Ast.mkApps direct_cast_view Ast.isApp direct_global_checked_view];
        cbn [map length] in saturated; unfold direct_global_checked_view; rw saturated; [reflexivity|].
      f_equal. exact views.
    + eexists. split; [exact (sq typedC)|]. ready_unfold.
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
    destruct (direct_ready_at_ready config _ _ _ (returns config)) as [viewreturn acceptreturn].
    destruct (direct_ready_at_ready config _ _ _ (scrutinees config)) as [viewc acceptc].
    assert (viewbranches : map (Ast.map_branch (direct_cast_view declarations valid_instance))
      (map template_erased_branch brs) = map template_erased_branch brs).
    { clear -readyBranches. induction readyBranches; [reflexivity|]. cbn [map]. unfold Ast.map_branch, template_erased_branch. cbn [Ast.bbody Ast.bcontext].
      pose proof (projT2 p0).1.2 as viewx. unfold direct_view_with in viewx.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance] in viewx.
      rw viewx. f_equal. exact IHreadyBranches. }
    assert (source : typing Σ Γ (tCase ci p c brs)
      (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
    { eapply type_Case; eassumption. }
    apply (direct_ready_typed config Γ _ _ source eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view
        Ast.map_predicate Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst].
      unfold Ast.map_predicate. cbn [Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst option_map].
      rw viewparams viewindices viewreturn viewc.
      change (Ast.tCase ci (template_erased_predicate p) (trans c)
        (map (Ast.map_branch (direct_cast_view declarations valid_instance)) (map template_erased_branch brs)) = trans (tCase ci p c brs)).
      now rw viewbranches.
    + eexists. split; [exact (sq source)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard
        trans template_direct_infer_terms Ast.map_predicate Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst].
      unfold Ast.map_predicate. cbn [Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.puinst option_map].
      rw viewparams viewindices viewreturn viewc.
      eapply (direct_case_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion valid_instance instances
        Γ ci p c brs md id); try eassumption.
      * pose proof (arguments := direct_ready_arguments config allargs).
        unfold direct_check_inputs, direct_view_with, direct_check_term in arguments. try rw !map_app. try rw !map_app in arguments. exact arguments.
      * clear -readyBranches. induction readyBranches; [constructor|]. cbn [map]. constructor; [|exact IHreadyBranches].
        split; [|exact (direct_ready_at_accepted _ _ _ _ (projT2 p0))]. cbn [fst]. unfold Ast.map_branch, template_erased_branch. cbn [Ast.bbody Ast.bcontext].
        pose proof (projT2 p0).1.2 as viewx. unfold direct_view_with in viewx. now rw viewx.
  - intros Σ wfΣ Γ hw p c u md id cd pd declared args s global ready instance hc scrutinees
      count typed_args hT types sorts_equal. direct_settings.
    destruct (direct_ready_at_ready config _ _ _ (scrutinees config)) as [viewc acceptc].
    pose proof (typedP := type_Proj Σ Γ p c u md id cd pd args s declared instance hc count
      ltac:(eapply ctx_inst_impl; [exact typed_args|]; intros t A pair; exact pair.1) hT sorts_equal).
    apply (direct_ready_typed config Γ _ _ typedP eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view]. now rw viewc.
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard
        trans template_direct_infer_terms]. rw viewc.
      eapply (direct_projection_exact wfΣ' hInj hHeads hNorm hComparison translated conversion Γ p u args s c md id cd pd); eassumption.
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked
      obligations obligations_ready.
    direct_settings.
    destruct (direct_recursive_ready type_ready body_ready config) as [readyTypes readyBodies].
    destruct (direct_recursive_inputs_ready config readyTypes readyBodies) as [erased [acceptedTypes acceptedBodies]].
    pose proof (typedF := type_Fix Σ Γ ds n decl hw guarded lookup types bodies checked obligations).
    apply (direct_ready_typed config Γ _ _ typedF eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view].
      f_equal. unfold direct_recursive_definitions, direct_complete_recursive_inputs, direct_view_with in erased.
      rw map_map in erased. exact erased.
    + exists decl.(dtype). split; [exact (sq typedF)|].
      change (direct_recursive declarations (template_universes Σ) guard (trans_local Γ) false
        (direct_complete_recursive_inputs config Γ (map template_erased_definition ds)) n ↦ Some (trans decl.(dtype))).
      eapply (direct_recursive_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion guard complete Γ false _ ds n decl);
        try eassumption.
      split; assumption.
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked.
    direct_settings.
    destruct (direct_recursive_ready type_ready body_ready config) as [readyTypes readyBodies].
    destruct (direct_recursive_inputs_ready config readyTypes readyBodies) as [erased [acceptedTypes acceptedBodies]].
    pose proof (typedF := type_CoFix Σ Γ ds n decl hw guarded lookup types bodies checked).
    apply (direct_ready_typed config Γ _ _ typedF eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_instance trans direct_cast_view].
      f_equal. unfold direct_recursive_definitions, direct_complete_recursive_inputs, direct_view_with in erased.
      rw map_map in erased. exact erased.
    + exists decl.(dtype). split; [exact (sq typedF)|].
      change (direct_recursive declarations (template_universes Σ) guard (trans_local Γ) true
        (direct_complete_recursive_inputs config Γ (map template_erased_definition ds)) n ↦ Some (trans decl.(dtype))).
      eapply (direct_recursive_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion guard complete Γ true _ ds n decl);
        try eassumption.
      split; assumption.
  - intros Σ wfΣ Γ wfΓ p c cd _ hc hd hinv hyps hypsP. direct_settings.
    pose proof (hc' := hc). unfold primitive_constant in hc'.
    pose proof (typedP := type_Prim Σ Γ p c cd wfΓ hc hd hinv hyps).
    destruct p as [tag m]; destruct m as [i|fl|st|a]; cbn in hc'.
    1: { apply (direct_ready_typed config Γ _ _ typedP eq_refl eq_refl).
      exists (prim_type (primInt; primIntModel i) c). split; [exact (sq typedP)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      try change (trans (tPrim (primInt; primIntModel i))) with (Ast.tInt i). try change (trans_prim trans (primInt; primIntModel i)) with (Ast.tInt i).
      cbn [template_direct_infer_terms template_direct_infer]. unfold direct_scalar_literal.
      try rw template_universes_retroknowledge. rw hc'. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd). rw prim_type_equation_1. apply hasdef_ret. }
    1: { apply (direct_ready_typed config Γ _ _ typedP eq_refl eq_refl).
      exists (prim_type (primFloat; primFloatModel fl) c). split; [exact (sq typedP)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      try change (trans (tPrim (primFloat; primFloatModel fl))) with (Ast.tFloat fl). try change (trans_prim trans (primFloat; primFloatModel fl)) with (Ast.tFloat fl).
      cbn [template_direct_infer_terms template_direct_infer]. unfold direct_scalar_literal.
      try rw template_universes_retroknowledge. rw hc'. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd). rw prim_type_equation_2. apply hasdef_ret. }
    1: { apply (direct_ready_typed config Γ _ _ typedP eq_refl eq_refl).
      exists (prim_type (primString; primStringModel st) c). split; [exact (sq typedP)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans template_direct_infer_terms template_direct_infer].
      try change (trans (tPrim (primString; primStringModel st))) with (Ast.tString st). try change (trans_prim trans (primString; primStringModel st)) with (Ast.tString st).
      cbn [template_direct_infer_terms template_direct_infer]. unfold direct_scalar_literal.
      try rw template_universes_retroknowledge. rw hc'. rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations _ translated) _ _ hd). rw prim_type_equation_3. apply hasdef_ret. }
    depelim hypsP.
    pose proof (viewA := (direct_ready_at_ready config _ _ _ (hty config)).1).
    pose proof (acceptA := direct_ready_at_accepted config _ _ _ (hty config)).
    pose proof (acceptd := direct_ready_at_accepted config _ _ _ (hdef config)).
    pose proof (viewd := (hdef config).1.2).
    unfold direct_view_with in viewd.
    cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard] in viewA, viewd, acceptA, acceptd.
    match type of viewA with ?view _ = _ => assert (viewxs : map view (map trans a.(array_value)) = map trans a.(array_value)) end.
    { induction hvalue as [|x xs px pxs IH]; cbn [map]; [reflexivity|].
      pose proof (e := (px config).1.2). unfold direct_view_with in e. cbn [config direct_complete_model direct_model_declarations direct_complete_declarations direct_complete_instance] in e. rw e IH. reflexivity. }
    apply (direct_ready_typed config Γ _ _ typedP eq_refl).
    + ready_unfold. cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans].
      change (trans_prim trans (primArray; primArrayModel a)) with (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type))).
      cbn [direct_cast_view]. rw viewA viewd viewxs. reflexivity.
    + exists (prim_type (primArray; primArrayModel a) c). split; [exact (sq typedP)|]. ready_unfold.
      cbn [config direct_complete_model direct_model_declarations direct_model_signatures direct_model_backend direct_complete_declarations direct_complete_signatures direct_complete_backend direct_complete_sort direct_complete_instance direct_complete_guard trans].
      change (trans_prim trans (primArray; primArrayModel a)) with (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type))).
      cbn [template_direct_infer_terms]. rw viewA.
      refine (direct_array_literal_accepts wfΣ' hInj hHeads hNorm hComparison translated conversion valid_sort sorts Γ a c cd _ _ _ hc hd hyps acceptA acceptd _).
      clear viewxs. induction hvalue as [|x0 xs0 px0 pxs0 IHw]; cbn [map]; [constructor|]. constructor; [|exact IHw].
      exact (direct_ready_at_accepted config _ _ _ (px0 config)).
  - intros Σ wfΣ Γ hw t A B s ready ht accepted hB types conv settings.
    exact (direct_ready_chain settings Γ t A B (type_Conv Σ Γ t A B s ht hB conv)
      (chain_cons (s; conv) (chain_nil _ _ _)) (accepted settings)).
  - intros Σ wfΣ Γ hw A s s' ready hA readyA ws' l settings.
    exact (direct_ready_up settings Γ A s s' ws' l (type_Up Σ Γ A s s' hA ws' l) (readyA settings)).
  - intros Σ wfΣ Γ hw t A s s' ready ht readyt hA readyA ws' l settings.
    exact (direct_ready_chain settings Γ t A (tUp s s' A) (type_Raise Σ Γ t A s s' ht hA ws' l)
      (chain_raise hA ws' l (chain_nil _ _ _)) (readyt settings)).
  - intros Σ wfΣ Γ hw t A s s' ready ht readyt hA readyA ws' l settings.
    exact (direct_ready_chain settings Γ t (tUp s s' A) A (type_Lower Σ Γ t A s s' ht hA ws' l)
      (chain_lower hA ws' l (chain_nil _ _ _)) (readyt settings)).
Qed.

Theorem template_direct_infer_terms_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  direct_ready settings Γ t.
Proof.
  exact (direct_ready_at_ready settings _ _ _ (env_prop_typing direct_erasure_complete_env Σ
    settings.(direct_complete_environment) Γ t A typed settings)).
Qed.

(** The full readiness: inference returns a sorted type syntactically raising
    to [A], and checking accepts every sorted type between them. *)
Theorem template_direct_terms_ready {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  direct_ready_at settings Γ t A.
Proof.
  exact (env_prop_typing direct_erasure_complete_env Σ settings.(direct_complete_environment)
    Γ t A typed settings).
Qed.


Corollary direct_cast_view_typed_erasure {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  @direct_cast_view settings.(direct_complete_declarations) settings.(direct_complete_signatures) settings.(direct_complete_instance) (trans t) = trans t.
Proof. exact (template_direct_infer_terms_complete settings typed).1. Qed.

(** The inferred type need not reproduce the source's annotations: it is a
    sorted type that raises to the assigned type (TO_REVIEW 64). *)
Corollary template_direct_infer_terms_complete_conversion {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ t A}
    (settings : direct_complete_settings Σ) (typed : typing Σ Γ t A) :
  exists T s,
    @template_direct_infer_terms settings.(direct_complete_declarations) (template_universes Σ)
      settings.(direct_complete_signatures) settings.(direct_complete_backend)
      settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
      (trans t) (trans_local Γ) ↦ Some (trans T) /\
    ∥ typing Σ Γ T (tSort s) ∥ /\ ∥ Raise Σ Γ T A ∥.
Proof.
  destruct (template_direct_terms_ready settings typed) as [_ [T [s [[[sorted [syn _]]] [computed _]]]]].
  exists T, s. split; [exact computed|]. split; [exact (sq sorted)|].
  exact (sq (syn_raise_raise syn)).
Qed.

Section PublicCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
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
    ∥ typing Σ Γ T (tSort s) ∥ /\ ∥ Raise Σ Γ T A ∥.
Proof.
  destruct (template_direct_infer_terms_complete_conversion public_direct_settings typed)
    as [T [s [computed spec]]].
  exists T, s. split; [|exact spec].
  unfold infer_template_direct_guarded. match goal with |- value _ ?d = _ => generalize d end. rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). intro h.
  exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
End PublicCompleteness.
