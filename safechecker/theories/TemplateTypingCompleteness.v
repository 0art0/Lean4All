(* Distributed under the terms of the MIT license. *)
(** Completeness of annotation recovery for erased, well-typed PCUIC terms. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICGlobalEnv
  PCUICEquality PCUICCtxInst PCUICConversionBoundary PCUICCases PCUICLiftSubst PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICSafeConversionView
  TemplateBidirectional TemplateAnnotationSearch TemplateAnnotationCompleteness
  TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateGlobalHeadCompleteness TemplateGlobalApplicationCompleteness
  TemplateCaseCompleteness TemplateProjectionCompleteness TemplateFixpointCompleteness
  TemplateCaseIntegration TemplateRecursiveIntegration.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma erased_application_shape t : application_shape (trans t).
Proof.
  revert t. fix ih 1. intro t. destruct t as [n|i|n args|s|na sA sB A B|na sA sB A B b|
    na s b A body B|na sA sB A B f a|c u|ind u args|ind k u args|
    ci p c brs|pr u args s c|ds n|ds n|p];
    cbn [trans application_shape]; try exact tt.
  - pose proof (ih f) as shape.
    destruct (trans f); cbn [Ast.mkApps application_shape] in *;
      try (split; [reflexivity|cbn; lia]).
    destruct shape as [head arguments]. split; [exact head|].
    rw List.length_app. cbn. lia.
  - destruct (map trans args); cbn [Ast.mkApps application_shape];
      [exact tt|split; [reflexivity|cbn; lia]].
  - destruct (map trans args); cbn [Ast.mkApps application_shape];
      [exact tt|split; [reflexivity|cbn; lia]].
  - destruct p as [tag value]. destruct value; exact tt.
Qed.

Section FunctionHead.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma erased_function_head {Γ t T} (typed : typing Σ Γ t T) :
  forall na sA sB A B, typing Σ Γ t (tProd na sA sB A B) ->
    canonical_global_head Σ Γ (application_head (trans t)).
Proof.
  depind typed; cbn [trans application_head canonical_global_head];
    try (intros; exact tt).
  - intros. rw application_head_mkApps. eapply IHtyped2; eauto.
  - intros. rw application_head_mkApps. cbn [application_head canonical_global_head].
    exfalso. eapply sort_assigned_not_product; [exact wfΣ|exact hInj| |eassumption].
    eapply type_Ind; eassumption.
  - intros. rw application_head_mkApps. cbn [application_head canonical_global_head].
    exfalso. eapply inductive_assigned_not_product; [exact wfΣ|exact hInj| |eassumption].
    eapply type_Construct; eassumption.
  - intros. eapply IHtyped1; eauto.
Qed.
End FunctionHead.

Definition typed_erasure_reconstruction {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} Σ Γ t A : Type :=
  forall settings : validation_settings Σ,
    annotation_recursive_compatibility (Σ := Σ) ->
    uniform_reconstruction settings.(validation_environment) settings.(validation_injectivity)
      settings.(validation_normalization) settings.(validation_comparison_injectivity)
      settings.(validation_normalizer)
 settings.(validation_guard) Γ (trans t) t A.

Definition typed_erasure_judgment {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} Σ Γ (j : judgment) : Type :=
  {s : sort & typing Σ Γ j.(j_typ) (tSort s) *
    typed_erasure_reconstruction Σ Γ j.(j_typ) (tSort s)} *
  option_default (fun t => typed_erasure_reconstruction Σ Γ t j.(j_typ)) j.(j_term) unit.

Lemma typed_erasure_judgment_intro {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ Γ j} :
  lift_typing_conj (typing Σ) (typed_erasure_reconstruction Σ) Γ j ->
  typed_erasure_judgment Σ Γ j.
Proof.
  destruct j as [[t|] A s rel]; intros [term_info [u [type_info conditions]]];
    split; [exists u; exact type_info|exact term_info.2|
      exists u; exact type_info|exact tt].
Qed.

Lemma erased_arguments_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ Γ args Δ}
    (typed : ctx_inst (fun Γ t A => typing Σ Γ t A *
      typed_erasure_reconstruction Σ Γ t A) Γ args Δ)
    (settings : validation_settings Σ)
    (rec_compat : annotation_recursive_compatibility (Σ := Σ)) :
  uniform_argument_reconstruction settings.(validation_environment) settings.(validation_injectivity)
    settings.(validation_normalization) settings.(validation_comparison_injectivity)
    settings.(validation_normalizer)
 settings.(validation_guard) Γ (map trans args) args.
Proof.
  apply uniform_arguments_from_inference.
  induction typed as [|na s A a args Δ [ha complete] tail ih|na s b A args Δ tail ih].
  - constructor.
  - constructor; [exists A; exact (complete settings rec_compat)|exact ih].
  - exact ih.
Qed.


Definition erasure_branch_condition {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} Σ Γ ci p ps md id ptm i cd br : Type :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (unit * ((typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 *
    typed_erasure_reconstruction Σ (Γ ,,, cbty.1) br.(bbody) cbty.2) *
    (typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps) *
      typed_erasure_reconstruction Σ (Γ ,,, cbty.1) cbty.2 (tSort ps)))).

Lemma erased_branches_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ Γ ci p md id i cds brs}
    (typed : All2i (erasure_branch_condition Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) i cds brs)
    (declared : Alli (fun n cd => declared_constructor Σ (ci.(ci_ind), n) md id cd) i cds)
    (settings : validation_settings Σ)
    (rec_compat : annotation_recursive_compatibility (Σ := Σ)) :
  {inputs : list case_branch_input &
    (map input_constructor inputs = cds) *
    (map input_reference_branch inputs = brs) *
    (map input_raw_branch inputs = map trans_branch brs) *
    Alli (uniform_case_branch_input settings.(validation_environment) settings.(validation_injectivity)
      settings.(validation_normalization) settings.(validation_comparison_injectivity)
      settings.(validation_normalizer)
 settings.(validation_guard) Γ ci md id p) i inputs *
    All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) i cds brs}.
Proof.
  induction typed as [i|i cd br cds brs [names [ctx [[hb body] [hT ty]]]] tail ih]
    in declared |- *.
  - exists []; repeat split; constructor.
  - depelim declared.
    destruct (ih declared) as [inputs [[[[ctors branches] raws] complete] typings]].
    exists ({| input_constructor := cd; input_raw_branch := trans_branch br;
      input_reference_branch := br |} :: inputs).
    repeat split; cbn; try (f_equal; assumption).
    + constructor; [|exact complete]. split; [split; [eassumption|split; [reflexivity|exact names]]|].
      split; [exact (sq hT)|exact (body settings rec_compat)].
    + constructor; [|exact typings]. exact (names, (typing_wf_local hb, (hb, hT))).
Qed.

Lemma erased_recursive_inputs {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ Γ Ξ ds}
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (type_ready : All (on_def_type (typed_erasure_judgment Σ) Γ) ds)
    (body_ready : All (on_def_body (typed_erasure_judgment Σ) Ξ Γ) ds)
    (settings : validation_settings Σ)
    (rec_compat : annotation_recursive_compatibility (Σ := Σ)) :
  All2 (uniform_recursive_input settings.(validation_environment) settings.(validation_injectivity)
    settings.(validation_normalization) settings.(validation_comparison_injectivity)
    settings.(validation_normalizer)
 settings.(validation_guard) Γ Ξ)
    (map trans_definition ds) ds.
Proof.
  induction types as [|d ds [unused [s [hA [equal rel]]]] types ih]
    in type_ready, body_ready |- *.
  - constructor.
  - depelim type_ready. depelim body_ready.
    destruct o as [[u [hu completeA]] unused'].
    destruct o0 as [sorted_body complete_body].
    cbn in equal, rel. subst s.
    constructor; [|now apply ih].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact rel|]. split.
    + eapply uniform_reconstruction_retype; [exact (completeA settings rec_compat)|exact (sq hA)].
    + exact (complete_body settings rec_compat).
Qed.

Lemma erased_definitions_readback ds :
  All2 definition_readback (map trans_definition ds) (map translate_definition ds).
Proof.
  induction ds as [|d ds ih]; constructor; [|exact ih].
  repeat split; apply adapt_refl.
Qed.

Lemma erased_case_parameters {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ ci p md id indices}
    (wfΣ : wf Σ) (declared : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p)
    (typed : ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
      (List.rev (ind_telescope md id p.(puinst)))) :
  ctx_inst (typing Σ) Γ p.(pparams)
    (List.rev (subst_instance p.(puinst) (ind_params md : context))).
Proof.
  unfold ind_telescope in typed.
  rw subst_instance_app_ctx /app_context List.rev_app_distr in typed.
  destruct (ctx_inst_app_inv typed) as [parameters rest].
  assert (count : context_assumptions
      (List.rev (subst_instance p.(puinst) (ind_params md : context))) = #|p.(pparams)|).
  { rw context_assumptions_rev context_assumptions_subst_instance.
    rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (wf_predicate_length_pars shape). }
  clear rest. rw count (firstn_app_left _ _ _ eq_refl) in parameters. exact parameters.
Qed.

Ltac erasure_settings :=
  intros settings rec_compat;
  pose (config := settings);
  destruct settings as [wfΣ' hInj hNorm hComparison normalize guards];
  cbn [validation_environment validation_injectivity validation_normalization
    validation_comparison_injectivity validation_normalizer
    validation_guard] in *.

Lemma typed_erasure_complete_env {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} :
  env_prop (typed_erasure_reconstruction) typed_erasure_judgment (fun _ _ => unit).
Proof.
  apply typing_ind_env.
  - intros Σ wfΣ Γ j hj. exact (typed_erasure_judgment_intro hj).
  - intros. exact tt.
  - intros Σ wfΣ Γ hw n decl lookup ready. erasure_settings.
    exact (uniform_reconstruction_Rel wfΣ' hInj hNorm hComparison normalize
      guards (sq hw) lookup).
  - intros Σ wfΣ Γ hw s ready valid. erasure_settings.
    exact (uniform_reconstruction_Sort wfΣ' hInj hNorm hComparison normalize
      guards Γ s valid).
  - intros Σ wfΣ Γ hw na A B sA sB ready hdecl [[u [hu domain]] unused] hB codomain.
    destruct hdecl as [unused' [sd [hA [equal rel]]]]. cbn in equal, rel. subst sd.
    erasure_settings.
    eapply uniform_reconstruction_Prod; [exact rel| |exact (codomain config rec_compat)].
    eapply uniform_reconstruction_retype; [exact (domain config rec_compat)|exact (sq hA)].
  - intros Σ wfΣ Γ hw na A body B sA sB ready hdecl [[u [hu domain]] unused] hB codomain hb bodies.
    destruct hdecl as [unused' [sd [hA [equal rel]]]]. cbn in equal, rel. subst sd.
    erasure_settings.
    eapply uniform_reconstruction_Lambda; [exact rel|exact (sq hB)| |exact (bodies config rec_compat)].
    eapply uniform_reconstruction_retype; [exact (domain config rec_compat)|exact (sq hA)].
  - intros Σ wfΣ Γ hw na value A body B sA sB ready hdecl [[u [hu domain]] values] hB codomain hb bodies.
    destruct hdecl as [hvalue [sd [hA [equal rel]]]]. cbn in equal, rel. subst sd.
    erasure_settings.
    eapply uniform_reconstruction_LetIn; [exact rel|exact (sq hB)| |exact (values config rec_compat)|exact (bodies config rec_compat)].
    eapply uniform_reconstruction_retype; [exact (domain config rec_compat)|exact (sq hA)].
  - intros Σ wfΣ Γ hw f na A B sA sB a ready hdecl domain hB codomain hf heads ha arguments.
    erasure_settings.
    eapply uniform_reconstruction_general_App; [exact (sq hw)|apply erased_application_shape| |exact (heads config rec_compat)|exact (arguments config rec_compat)].
    exact (erased_function_head wfΣ' hInj hf na sA sB A B hf).
  - intros Σ wfΣ Γ hw c u decl global ready declared instance. erasure_settings.
    exact (uniform_reconstruction_Const wfΣ' hInj hNorm hComparison normalize
      guards Γ c u decl declared instance).
  - intros Σ wfΣ Γ hw ind u args md id declared global ready instance typed. erasure_settings.
    eapply uniform_reconstruction_Ind; [exact declared|exact instance| |].
    + apply sq. eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1.
    + exact (erased_arguments_complete typed config rec_compat).
  - intros Σ wfΣ Γ hw ind k u args md id cd declared global ready instance typed. erasure_settings.
    eapply uniform_reconstruction_Construct; [exact declared|exact instance| |].
    + apply sq. eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1.
    + exact (erased_arguments_complete typed config rec_compat).
  - intros Σ wfΣ Γ hw ci p c brs indices ps md id declared global ready npars names predctx
      predicate instance hwPred hret returns pred_ready elimination relevance typed_args hc scrutinees
      finite ptm wfBrs typed_brs eta index_equal sort_equal hresult results.
    subst indices ps. erasure_settings.
    assert (typedArgs : ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))).
    { eapply ctx_inst_impl; [exact typed_args|]. intros t A pair. exact pair.1. }
    assert (constructors : Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd)
      0 id.(ind_ctors)).
    { apply forall_nth_error_Alli. intros i cd lookup. split; assumption. }
    destruct (erased_branches_complete typed_brs constructors config rec_compat)
      as [inputs [[[[ctors branches] raws] complete_branches] branch_typings]].
    cbn [trans].
    change (uniform_reconstruction wfΣ' hInj hNorm hComparison normalize guards
      Γ (Ast.tCase ci {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
        Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn);
        Ast.pinvert := Some (map trans p.(pindices)) |}
        (trans c) (map trans_branch brs)) (tCase ci p c brs)
      (case_type predctx p p.(pindices) c)).
    rw -raws -branches.
    eapply (uniform_reconstruction_Case wfΣ' hInj hNorm hComparison normalize
      guards Γ (sq hw)); try reflexivity; try eassumption.
    + constructor; assumption || reflexivity.
    + exact (sq (erased_case_parameters wfΣ' declared predicate typedArgs)).
    + exact (sq hret).
    + exact (sq hc).
    + apply sq. constructor; assumption || reflexivity.
    + apply sq. constructor; [now rw branches|rw branches; exact branch_typings].
    + destruct (erased_arguments_complete typed_args config rec_compat) as [bound success].
      exists bound. intros fuel enough Γ' contexts.
      pose proof (success fuel enough Γ' contexts) as args_ready. rw map_app in args_ready.
      exact (All2_app_inv _ _ _ _ _ _ _ (length_map trans p.(pparams)) args_ready).1.
    + exact (returns config rec_compat).
    + exact (scrutinees config rec_compat).
  - intros Σ wfΣ Γ hw p c u md id cd pd declared args s global ready instance hc scrutinees
      length typed_args hT types sorts. erasure_settings.
    eapply uniform_reconstruction_Proj; try eassumption;
      [exact (sq hw)|exact (sq hc)|exact (sq hT)|exact (scrutinees config rec_compat)].
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked.
    erasure_settings.
    pose proof (selected_body := All_nth_error _ _ ds n decl bodies lookup).
    pose proof (hwΞ := typing_wf_local (unlift_TermTyp selected_body)).
    eapply (@uniform_reconstruction_Recursive cf gc gcc Σ wfΣ' hInj hNorm hComparison normalize
      guards rec_compat Fix Γ (sq hw) (map trans_definition ds) ds n decl).
    + exact (sq hwΞ).
    + apply sq. eapply type_Fix; eassumption.
    + exact lookup.
    + apply erased_definitions_readback.
    + exact (erased_recursive_inputs types type_ready body_ready config rec_compat).
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked.
    erasure_settings.
    pose proof (selected_body := All_nth_error _ _ ds n decl bodies lookup).
    pose proof (hwΞ := typing_wf_local (unlift_TermTyp selected_body)).
    eapply (@uniform_reconstruction_Recursive cf gc gcc Σ wfΣ' hInj hNorm hComparison normalize
      guards rec_compat CoFix Γ (sq hw) (map trans_definition ds) ds n decl).
    + exact (sq hwΞ).
    + apply sq. eapply type_CoFix; eassumption.
    + exact lookup.
    + apply erased_definitions_readback.
    + exact (erased_recursive_inputs types type_ready body_ready config rec_compat).
  - intros Σ wfΣ Γ hw t A B s ready ht complete hB types conv. erasure_settings.
    eapply uniform_reconstruction_retype; [exact (complete config rec_compat)|].
    apply sq. eapply type_Cumul; eassumption.
Qed.

Theorem typed_erasure_inference_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ Γ t A}
    (settings : validation_settings Σ)
    (rec_compat : annotation_recursive_compatibility (Σ := Σ))
    (typed : typing Σ Γ t A) :
  uniform_reconstruction settings.(validation_environment) settings.(validation_injectivity)
    settings.(validation_normalization) settings.(validation_comparison_injectivity)
    settings.(validation_normalizer)
 settings.(validation_guard) Γ (trans t) t A.
Proof.
  exact (env_prop_typing typed_erasure_complete_env Σ settings.(validation_environment)
    Γ t A typed settings rec_compat).
Qed.
