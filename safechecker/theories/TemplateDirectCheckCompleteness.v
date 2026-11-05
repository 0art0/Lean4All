(* Distributed under the terms of the MIT license. *)
(** * Typed-erasure completeness of direct Template inference *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICCases
  PCUICEquality PCUICConversionBoundary PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversion TemplateConversionFoundations
  TemplateConversionAgreements TemplateBidirectional TemplateRecursiveTyping TemplateAnnotationSearch
  TemplateDirectCheck TemplateDirectCheckAcceptance TemplateDirectCheckAcceptanceHelpers
  TemplateDirectCheckSpines TemplateDirectCheckHeads TemplateDirectCheckRecursive
  TemplateDirectCheckCasts TemplateDirectCheckCase TemplateDirectCheckCaseAcceptance
  TemplateRecoverySkeleton TemplateTypingCompleteness TemplateGlobalApplicationCompleteness.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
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
    pose proof (ordinary := typed_function_ordinary_head wfΣ' hInj hHeads hNorm hf na sa sb A B hf).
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
