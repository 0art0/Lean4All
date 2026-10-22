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
  TemplateCaseIntegration TemplateRecursiveIntegration TemplateTypingCompleteness
  TemplateRecoverySkeleton TemplateRecoveryCaseSkeleton TemplateJointRecoverySkeleton
  TemplateRecursiveAnnotationCompleteness PCUICGuardAnnotationInterface.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition annotated_erasure_reconstruction {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} Σ Γ t A : Type :=
  forall settings : validation_settings Σ,
    uniform_reconstruction settings.(validation_environment) settings.(validation_injectivity)
      settings.(validation_normalization) settings.(validation_comparison_injectivity)
      settings.(validation_normalizer)
 settings.(validation_guard) Γ (trans t) t A *
    uniform_recovery_skeleton settings Γ t.

Definition annotated_erasure_judgment {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} Σ Γ (j : judgment) : Type :=
  {s : sort & typing Σ Γ j.(j_typ) (tSort s) *
    annotated_erasure_reconstruction Σ Γ j.(j_typ) (tSort s)} *
  option_default (fun t => annotated_erasure_reconstruction Σ Γ t j.(j_typ)) j.(j_term) unit.

Lemma annotated_erasure_judgment_intro {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ Γ j} :
  lift_typing_conj (typing Σ) (annotated_erasure_reconstruction Σ) Γ j ->
  annotated_erasure_judgment Σ Γ j.
Proof.
  destruct j as [[t|] A s rel]; intros [term_info [u [type_info conditions]]];
    split; [exists u; exact type_info|exact term_info.2|
      exists u; exact type_info|exact tt].
Qed.

Lemma annotated_arguments_complete {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ Γ args Δ}
    (typed : ctx_inst (fun Γ t A => typing Σ Γ t A *
      annotated_erasure_reconstruction Σ Γ t A) Γ args Δ)
    (settings : validation_settings Σ) :
  uniform_argument_reconstruction settings.(validation_environment) settings.(validation_injectivity)
    settings.(validation_normalization) settings.(validation_comparison_injectivity)
    settings.(validation_normalizer)
 settings.(validation_guard) Γ (map trans args) args.
Proof.
  apply uniform_arguments_from_inference.
  induction typed as [|na s A a args Δ [ha complete] tail ih|na s b A args Δ tail ih].
  - constructor.
  - constructor; [exists A; exact (complete settings).1|exact ih].
  - exact ih.
Qed.


Definition annotated_branch_condition {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} Σ Γ ci p ps md id ptm i cd br : Type :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (unit * ((typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 *
    annotated_erasure_reconstruction Σ (Γ ,,, cbty.1) br.(bbody) cbty.2) *
    (typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps) *
      annotated_erasure_reconstruction Σ (Γ ,,, cbty.1) cbty.2 (tSort ps)))).

Lemma annotated_branches_complete {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ Γ ci p md id i cds brs}
    (typed : All2i (annotated_branch_condition Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) i cds brs)
    (declared : Alli (fun n cd => declared_constructor Σ (ci.(ci_ind), n) md id cd) i cds)
    (settings : validation_settings Σ) :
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
      split; [exact (sq hT)|exact (body settings).1].
    + constructor; [|exact typings]. exact (names, (typing_wf_local hb, (hb, hT))).
Qed.

Lemma annotated_recursive_inputs {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ Γ Ξ ds}
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (type_ready : All (on_def_type (annotated_erasure_judgment Σ) Γ) ds)
    (body_ready : All (on_def_body (annotated_erasure_judgment Σ) Ξ Γ) ds)
    (settings : validation_settings Σ) :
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
    + eapply uniform_reconstruction_retype; [exact (completeA settings).1|exact (sq hA)].
    + exact (complete_body settings).1.
Qed.


Lemma annotated_arguments_shapes {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ Γ args Δ}
    (typed : ctx_inst (fun Γ t A => typing Σ Γ t A *
      annotated_erasure_reconstruction Σ Γ t A) Γ args Δ)
    (settings : validation_settings Σ) :
  All (uniform_recovery_skeleton settings Γ) args.
Proof.
  induction typed as [|na s A a args Δ [ha complete] tail ih|na s b A args Δ tail ih].
  - constructor.
  - constructor; [exact (complete settings).2|exact ih].
  - exact ih.
Qed.

Lemma annotated_recursive_shapes {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ Γ Ξ ds}
    (type_ready : All (on_def_type (annotated_erasure_judgment Σ) Γ) ds)
    (body_ready : All (on_def_body (annotated_erasure_judgment Σ) Ξ Γ) ds)
    (settings : validation_settings Σ) :
  All (fun d => uniform_recovery_skeleton settings Γ d.(dtype)) ds *
  All (fun d => uniform_recovery_skeleton settings (Γ ,,, Ξ) d.(dbody)) ds.
Proof.
  split.
  - eapply All_impl; [exact type_ready|].
    intros d [[u [typed complete]] unused]. exact (complete settings).2.
  - eapply All_impl; [exact body_ready|].
    intros d [unused complete]. exact (complete settings).2.
Qed.

Lemma annotated_branches_shapes {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ Γ ci p md id i cds brs}
    (typed : All2i (annotated_branch_condition Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) i cds brs)
    (declared : Alli (fun n cd => declared_constructor Σ (ci.(ci_ind), n) md id cd) i cds)
    (settings : validation_settings Σ) :
  All2i (fun i cd br => eventually
    (case_branch_skeleton_ready settings Γ ci md id p i cd br)) i cds brs.
Proof.
  induction typed as [i|i cd br cds brs [names [ctx [[hb body] [hT ty]]]] tail ih]
    in declared |- *.
  - constructor.
  - depelim declared. constructor; [|exact (ih declared)].
    destruct (body settings).2 as [bound ready].
    exists bound. intros fuel enough.
    split; [assumption|]. split; [exact names|].
    rw case_branch_type_fst in hb.
    split; [exact (typing_wf_local hb)|exact (ready fuel enough)].
Qed.

Ltac annotated_settings :=
  intros settings;
  pose (config := settings);
  destruct settings as [wfΣ' hInj hNorm hComparison normalize guards];
  cbn [validation_environment validation_injectivity validation_normalization
    validation_comparison_injectivity validation_normalizer validation_guard] in *.

Lemma annotated_erasure_complete_env {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  env_prop (annotated_erasure_reconstruction) annotated_erasure_judgment (fun _ _ => unit).
Proof.
  apply typing_ind_env.
  - intros Σ wfΣ Γ j hj. exact (annotated_erasure_judgment_intro hj).
  - intros. exact tt.
  - intros Σ wfΣ Γ hw n decl lookup ready. annotated_settings. split.
    { exact (uniform_reconstruction_Rel wfΣ' hInj hNorm hComparison normalize
      guards (sq hw) lookup).
    }
    { exists 0. intros fuel enough Γ' contexts hw' result found.
      exact (recovered_reference_skeleton config fuel Γ' hw' n result found). }
  - intros Σ wfΣ Γ hw s ready valid. annotated_settings. split.
    { exact (uniform_reconstruction_Sort wfΣ' hInj hNorm hComparison normalize
      guards Γ s valid).
    }
    { exists 0. intros fuel enough Γ' contexts hw' result found.
      exact (recovered_sort_skeleton config fuel Γ' hw' s result found). }
  - intros Σ wfΣ Γ hw na A B sA sB ready hdecl [[u [hu domain]] unused] hB codomain.
    pose proof (source_declaration := hdecl).
    destruct hdecl as [unused' [sd [hA [equal rel]]]]. cbn in equal, rel. subst sd.
    annotated_settings. split.
    { eapply uniform_reconstruction_Prod; [exact rel| |exact (codomain config).1].
    eapply uniform_reconstruction_retype; [exact (domain config).1|exact (sq hA)].
    }
    { eapply (uniform_product_skeleton_joint config).
      * eapply type_Prod; eassumption.
      * eapply uniform_reconstruction_retype; [exact (domain config).1|exact (sq hA)].
      * exact (domain config).2.
      * exact (codomain config).2. }
  - intros Σ wfΣ Γ hw na A body B sA sB ready hdecl [[u [hu domain]] unused] hB codomain hb bodies.
    pose proof (source_declaration := hdecl).
    destruct hdecl as [unused' [sd [hA [equal rel]]]]. cbn in equal, rel. subst sd.
    annotated_settings. split.
    { eapply uniform_reconstruction_Lambda; [exact rel|exact (sq hB)| |exact (bodies config).1].
    eapply uniform_reconstruction_retype; [exact (domain config).1|exact (sq hA)].
    }
    { eapply (uniform_lambda_skeleton_joint config).
      * eapply type_Lambda; eassumption.
      * eapply uniform_reconstruction_retype; [exact (domain config).1|exact (sq hA)].
      * exact (domain config).2.
      * exact (bodies config).2. }
  - intros Σ wfΣ Γ hw na value A body B sA sB ready hdecl [[u [hu domain]] values] hB codomain hb bodies.
    pose proof (source_declaration := hdecl).
    destruct hdecl as [hvalue [sd [hA [equal rel]]]]. cbn in equal, rel. subst sd.
    annotated_settings. split.
    { eapply uniform_reconstruction_LetIn; [exact rel|exact (sq hB)| |exact (values config).1|exact (bodies config).1].
    eapply uniform_reconstruction_retype; [exact (domain config).1|exact (sq hA)].
    }
    { eapply (uniform_let_skeleton_joint config).
      * eapply type_LetIn; eassumption.
      * eapply uniform_reconstruction_retype; [exact (domain config).1|exact (sq hA)].
      * exact (values config).1.
      * exact (domain config).2.
      * exact (values config).2.
      * exact (bodies config).2. }
  - intros Σ wfΣ Γ hw f na A B sA sB a ready hdecl domain hB codomain hf heads ha arguments.
    annotated_settings. split.
    { eapply uniform_reconstruction_general_App; [exact (sq hw)|apply erased_application_shape| |exact (heads config).1|exact (arguments config).1].
    exact (erased_function_head wfΣ' hInj hf na sA sB A B hf).
    }
    { eapply (uniform_application_skeleton_joint config).
      * eapply type_App; eassumption.
      * exact (heads config).1.
      * exact (heads config).2.
      * exact (arguments config).2. }
  - intros Σ wfΣ Γ hw c u decl global ready declared instance. annotated_settings. split.
    { exact (uniform_reconstruction_Const wfΣ' hInj hNorm hComparison normalize
      guards Γ c u decl declared instance).
    }
    { exists 0. intros fuel enough Γ' contexts hw' result found.
      eapply recovered_constant_skeleton. exact found. }
  - intros Σ wfΣ Γ hw ind u args md id declared global ready instance typed. annotated_settings. split.
    { eapply uniform_reconstruction_Ind; [exact declared|exact instance| |].
    + apply sq. eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1.
    + exact (annotated_arguments_complete typed config).
    }
    { eapply (uniform_inductive_skeleton_joint config).
      * eapply type_Ind; try eassumption.
        eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1.
      * exact (annotated_arguments_complete typed config).
      * exact (annotated_arguments_shapes typed config). }
  - intros Σ wfΣ Γ hw ind k u args md id cd declared global ready instance typed. annotated_settings. split.
    { eapply uniform_reconstruction_Construct; [exact declared|exact instance| |].
    + apply sq. eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1.
    + exact (annotated_arguments_complete typed config).
    }
    { eapply (uniform_constructor_skeleton_joint config).
      * eapply type_Construct; try eassumption.
        eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1.
      * exact (annotated_arguments_complete typed config).
      * exact (annotated_arguments_shapes typed config). }
  - intros Σ wfΣ Γ hw ci p c brs indices ps md id declared global ready npars names predctx
      predicate instance hwPred hret returns pred_ready elimination relevance typed_args hc scrutinees
      finite ptm wfBrs typed_brs eta index_equal sort_equal hresult results.
    subst indices ps. annotated_settings. split.
    { assert (typedArgs : ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))).
    { eapply ctx_inst_impl; [exact typed_args|]. intros t A pair. exact pair.1. }
    assert (constructors : Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd)
      0 id.(ind_ctors)).
    { apply forall_nth_error_Alli. intros i cd lookup. split; assumption. }
    destruct (annotated_branches_complete typed_brs constructors config)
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
    + destruct (annotated_arguments_complete typed_args config) as [bound success].
      exists bound. intros fuel enough Γ' contexts.
      pose proof (success fuel enough Γ' contexts) as args_ready. rw map_app in args_ready.
      exact (All2_app_inv _ _ _ _ _ _ _ (length_map trans p.(pparams)) args_ready).1.
    + exact (returns config).1.
    + exact (scrutinees config).1.
    }
    { assert (typedArgs : ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
        (List.rev (ind_telescope md id p.(puinst)))).
      { eapply ctx_inst_impl; [exact typed_args|]. intros t A pair. exact pair.1. }
      assert (constructors : Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd)
          0 id.(ind_ctors)).
      { apply forall_nth_error_Alli. intros i cd lookup. split; assumption. }
      destruct (annotated_branches_complete typed_brs constructors config)
        as [inputs [[[[ctors branches] raws] complete_branches] branch_typings]].
      unshelve epose (source := ({| case_source_block := md; case_source_body := id;
          case_source_sort := p.(psort); case_source_indices := p.(pindices);
          case_source_declared := declared; case_source_scrutinee := hc;
          case_source_return := hret; case_source_conditions := _;
          case_source_branches := _ |} : recovery_case_source (Σ := Σ) Γ ci p c brs)).
      { constructor; assumption || reflexivity. }
      { constructor; assumption. }
      eapply (uniform_case_skeleton_joint config Γ ci p c brs source).
      * destruct (annotated_arguments_complete typed_args config) as [bound argument_success].
        exists bound. intros fuel enough Γ' contexts.
        pose proof (success := argument_success fuel enough Γ' contexts). rw map_app in success.
        exact (All2_app_inv _ _ _ _ _ _ _ (length_map trans p.(pparams)) success).1.
      * pose proof (shapes := annotated_arguments_shapes typed_args config).
        exact (All_app shapes).1.
      * exact (returns config).2.
      * exact (scrutinees config).2.
      * exact (annotated_branches_shapes typed_brs constructors config). }
  - intros Σ wfΣ Γ hw p c u md id cd pd declared args s global ready instance hc scrutinees
      length typed_args hT types sorts. annotated_settings. split.
    { eapply uniform_reconstruction_Proj; try eassumption;
      [exact (sq hw)|exact (sq hc)|exact (sq hT)|exact (scrutinees config).1].
    }
    { eapply (uniform_projection_skeleton config). exact (scrutinees config).2. }
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked.
    annotated_settings. split.
    { pose proof (selected_body := All_nth_error _ _ ds n decl bodies lookup).
    pose proof (hwΞ := typing_wf_local (unlift_TermTyp selected_body)).
    eapply (@uniform_reconstruction_Recursive_annotations cf gc gcc Σ config Fix Γ (sq hw) ds n decl).
    + exact (sq hwΞ).
    + apply sq. eapply type_Fix; eassumption.
    + exact lookup.
    + apply erased_definitions_readback.
    + exact (annotated_recursive_inputs types type_ready body_ready config).
    + exact (annotated_recursive_shapes type_ready body_ready config).1.
    + exact (annotated_recursive_shapes type_ready body_ready config).2.
    }
    { eapply (uniform_recursive_skeleton_children config Fix Γ hw ds n).
      * exact types.
      * exact bodies.
      * exact (annotated_recursive_shapes type_ready body_ready config).1.
      * exact (annotated_recursive_shapes type_ready body_ready config).2.
      * exact (annotated_recursive_inputs types type_ready body_ready config). }
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready checked.
    annotated_settings. split.
    { pose proof (selected_body := All_nth_error _ _ ds n decl bodies lookup).
    pose proof (hwΞ := typing_wf_local (unlift_TermTyp selected_body)).
    eapply (@uniform_reconstruction_Recursive_annotations cf gc gcc Σ config CoFix Γ (sq hw) ds n decl).
    + exact (sq hwΞ).
    + apply sq. eapply type_CoFix; eassumption.
    + exact lookup.
    + apply erased_definitions_readback.
    + exact (annotated_recursive_inputs types type_ready body_ready config).
    + exact (annotated_recursive_shapes type_ready body_ready config).1.
    + exact (annotated_recursive_shapes type_ready body_ready config).2.
    }
    { eapply (uniform_recursive_skeleton_children config CoFix Γ hw ds n).
      * exact types.
      * exact bodies.
      * exact (annotated_recursive_shapes type_ready body_ready config).1.
      * exact (annotated_recursive_shapes type_ready body_ready config).2.
      * exact (annotated_recursive_inputs types type_ready body_ready config). }
  - intros Σ wfΣ Γ hw t A B s ready ht complete hB types conv. annotated_settings. split.
    { eapply uniform_reconstruction_retype; [exact (complete config).1|].
    apply sq. eapply type_Cumul; eassumption.    }
    { exact (complete config).2. }
Qed.

Theorem annotated_erasure_inference_complete {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ Γ t A}
    (settings : validation_settings Σ) (typed : typing Σ Γ t A) :
  uniform_reconstruction settings.(validation_environment) settings.(validation_injectivity)
    settings.(validation_normalization) settings.(validation_comparison_injectivity)
    settings.(validation_normalizer) settings.(validation_guard) Γ (trans t) t A *
  uniform_recovery_skeleton settings Γ t.
Proof.
  exact (env_prop_typing annotated_erasure_complete_env Σ settings.(validation_environment)
    Γ t A typed settings).
Qed.

Theorem typed_erasure_inference_complete_guard {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ Γ t A}
    (settings : validation_settings Σ)
    (typed : typing Σ Γ t A) :
  uniform_reconstruction settings.(validation_environment) settings.(validation_injectivity)
    settings.(validation_normalization) settings.(validation_comparison_injectivity)
    settings.(validation_normalizer) settings.(validation_guard) Γ (trans t) t A.
Proof. exact (@annotated_erasure_inference_complete cf gc gcc Σ Γ t A settings typed).1. Qed.

Theorem typed_recovery_skeleton_guard {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
    (settings : validation_settings Σ) t :
  forall Γ T, typing Σ Γ t T -> uniform_recovery_skeleton settings Γ t.
Proof.
  intros Γ T typed.
  exact (@annotated_erasure_inference_complete cf gc gcc Σ Γ t T settings typed).2.
Qed.
