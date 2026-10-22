(* Distributed under the terms of the MIT license. *)
(** Computational structure retained by recovery of erased PCUIC terms. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICSize
  PCUICLiftSubst PCUICClosed PCUICTyping PCUICAnnotatedSpine PCUICCtxInst
  PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICCumulativitySpec PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICClosedTyp PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICContextSubst PCUICEquality PCUICUnivSubst.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateAnnotationCompleteness TemplateElaborationCompleteness
  TemplateTypingCompleteness TemplateGlobalHeadCompleteness TemplateGlobalApplicationCompleteness
  TemplateFixpointCompleteness TemplateRecoveryBinders TemplateRecoveryOccurrence PCUICPositivityAnnotations
  TemplateRecoverySkeleton TemplateRecoveryCaseSkeleton TemplateCaseCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section JointSkeleton.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).
Local Abbreviation guards := settings.(validation_guard).
Local Abbreviation search := (infer_template (sq wfΣ) (sq hInj) (sq hNorm)
  (sq hComparison) normalize guards).
Local Abbreviation uniform := (uniform_reconstruction wfΣ hInj hNorm hComparison normalize guards).
Local Abbreviation uniform_shapes := (uniform_recovery_skeleton settings).
Local Abbreviation uniform_arguments :=
  (uniform_argument_reconstruction wfΣ hInj hNorm hComparison normalize guards).
Lemma uniform_product_skeleton_joint Γ na sA sB A B T
    (typed : typing Σ Γ (tProd na sA sB A B) T)
    (domain_complete : uniform Γ (trans A) A (tSort sA))
    (domains : uniform_shapes Γ A)
    (bodies : uniform_shapes (Γ ,, vass na sA A) B) :
  uniform_shapes Γ (tProd na sA sB A B).
Proof.
  destruct domains as [domain_bound domain_transport].
  destruct bodies as [body_bound body_transport].
  destruct (domain_complete) as [agreement_bound agreements].
  exists (S (Nat.max agreement_bound (Nat.max domain_bound body_bound))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (recovered_product_shape settings fuel Γ' hw na (trans A) (trans B) result found)
    as [domain [domain_found [A' [sA' [hwB [body [body_found [sameA [sB' shape]]]]]]]]].
  destruct (agreements fuel ltac:(lia) Γ' contexts hw) as [other [other_found agreement]].
  rw domain_found in other_found. injection other_found as same. subst other.
  assert (sorted : ∥ typing Σ Γ' A' (tSort sA') ∥).
  { destruct hwB as [hwB]. exact (sq (skeleton_assumption_sorting hwB)). }
  assert (body_contexts : ∥ conv_ctx Σ (Γ' ,, vass na sA' A') (Γ ,, vass na sA A) ∥).
  { destruct contexts as [contexts]. destruct agreement as [agreement]. destruct sorted as [sorted].
    rw -sameA in agreement. apply sq.
    exact (recovered_assumption_context wfΣ hInj hNorm contexts agreement sorted). }
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  - rw sameA. exact (domain_transport fuel ltac:(lia) Γ' contexts hw domain domain_found).
  - exact (body_transport fuel ltac:(lia) _ body_contexts hwB body body_found).
Qed.

Lemma uniform_lambda_skeleton_joint Γ na sA sB A B b T
    (typed : typing Σ Γ (tLambda na sA sB A B b) T)
    (domain_complete : uniform Γ (trans A) A (tSort sA))
    (domains : uniform_shapes Γ A)
    (bodies : uniform_shapes (Γ ,, vass na sA A) b) :
  uniform_shapes Γ (tLambda na sA sB A B b).
Proof.
  assert (body_typed : typing Σ (Γ ,, vass na sA A) b B).
  { clear domains bodies domain_complete. depind typed; eauto. }
  pose proof (domain_typed := skeleton_assumption_sorting (typing_wf_local body_typed)).
  destruct domains as [domain_bound domain_transport].
  destruct bodies as [body_bound body_transport].
  destruct (domain_complete)
    as [agreement_bound agreements].
  exists (S (Nat.max agreement_bound (Nat.max domain_bound body_bound))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (recovered_lambda_shape settings fuel Γ' hw na (trans A) (trans b) result found)
    as [domain [domain_found [sA' [hwbody [body [body_found [sB' [B' shape]]]]]]]].
  destruct (agreements fuel ltac:(lia) Γ' contexts hw) as [other [other_found agreement]].
  rw domain_found in other_found. injection other_found as same. subst other.
  assert (body_contexts : ∥ conv_ctx Σ
    (Γ' ,, vass na sA' domain.π1) (Γ ,, vass na sA A) ∥).
  { destruct contexts as [contexts]. destruct agreement as [agreement]. destruct hwbody as [hwbody].
    apply sq. exact (recovered_assumption_context wfΣ hInj hNorm contexts agreement
      (skeleton_assumption_sorting hwbody)). }
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  - exact (domain_transport fuel ltac:(lia) Γ' contexts hw domain domain_found).
  - exact (body_transport fuel ltac:(lia) _ body_contexts hwbody body body_found).
Qed.

Lemma uniform_application_skeleton_joint Γ na sA sB A B f a T
    (typed : typing Σ Γ (tApp na sA sB A B f a) T)
    (head_complete : uniform Γ (trans f) f (tProd na sA sB A B))
    (heads : uniform_shapes Γ f)
    (arguments : uniform_shapes Γ a) :
  uniform_shapes Γ (tApp na sA sB A B f a).
Proof.
  pose proof (head_typed := annotated_app_head typed).
  pose proof (ordinary := typed_function_ordinary_head wfΣ hInj head_typed
    na sA sB A B head_typed).
  destruct (head_complete)
    as [inference_bound inferences].
  destruct heads as [head_bound heads]. destruct arguments as [arg_bound arguments].
  exists (S (Nat.max inference_bound (Nat.max head_bound arg_bound))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (inferences (if Ast.isApp (trans f) then S fuel else fuel)
    ltac:(destruct (Ast.isApp (trans f)); lia) Γ' contexts hw)
    as [prefix [prefix_found compared]].
  destruct (recovered_application_shape settings fuel Γ' hw (trans f) (trans a) prefix result
    (erased_application_shape f) ordinary prefix_found found)
    as [argument [argument_found [na' [sA' [sB' [A' [B' shape]]]]]]].
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  - exact (heads (if Ast.isApp (trans f) then S fuel else fuel)
      ltac:(destruct (Ast.isApp (trans f)); lia) Γ' contexts hw prefix prefix_found).
  - exact (arguments fuel ltac:(lia) Γ' contexts hw argument argument_found).
Qed.

Lemma uniform_let_skeleton_joint Γ na s b A body cache T
    (typed : typing Σ Γ (tLetIn na s b A body cache) T)
    (domain_complete : uniform Γ (trans A) A (tSort s))
    (value_complete : uniform Γ (trans b) b A)
    (domains : uniform_shapes Γ A)
    (values : uniform_shapes Γ b)
    (bodies : uniform_shapes (Γ ,, vdef na s b A) body) :
  uniform_shapes Γ (tLetIn na s b A body cache).
Proof.
  destruct domains as [annotation_bound annotation_transport].
  destruct values as [value_bound value_transport].
  destruct bodies as [body_bound body_transport].
  destruct (annotated_let_body typed) as [decl body_typed].
  destruct decl as [b_typed [u [A_typed [equal rel]]]]. cbn in equal. subst u.
  destruct (domain_complete)
    as [domain_bound domains].
  destruct (value_complete)
    as [value_agreement_bound agreements].
  exists (S (Nat.max domain_bound (Nat.max value_agreement_bound (Nat.max annotation_bound (Nat.max value_bound body_bound))))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (skeleton_let_provenance settings fuel Γ' hw na (trans b) (trans A) (trans body) result found)
    as [domain [domain_found [value [value_found [A' [s' [sameA
      [hwbody [recovered [body_found [cache' shape]]]]]]]]]]].
  destruct (domains fuel ltac:(lia) Γ' contexts hw) as [other [other_found domain_agreement]].
  rw domain_found in other_found. injection other_found as same. subst other.
  destruct (agreements fuel ltac:(lia) Γ' contexts hw) as [other [other_found value_agreement]].
  rw value_found in other_found. injection other_found as same. subst other.
  assert (sorted : ∥ typing Σ Γ' A' (tSort s') ∥).
  { destruct hwbody as [hwbody]. exact (sq (skeleton_definition_sorting hwbody)). }
  assert (body_contexts : ∥ conv_ctx Σ
    (Γ' ,, vdef na s' value.π1 A') (Γ ,, vdef na s b A) ∥).
  { destruct contexts as [contexts]. destruct domain_agreement as [domain_agreement].
    destruct value_agreement as [value_agreement]. destruct sorted as [sorted].
    rw -sameA in domain_agreement. apply sq.
    exact (recovered_definition_context settings.(validation_environment)
      settings.(validation_injectivity) settings.(validation_normalization)
      contexts domain_agreement value_agreement sorted). }
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  - exact (value_transport fuel ltac:(lia) Γ' contexts hw value value_found).
  - rw sameA. exact (annotation_transport fuel ltac:(lia) Γ' contexts hw domain domain_found).
  - exact (body_transport fuel ltac:(lia) _ body_contexts hwbody recovered body_found).
Qed.

Lemma uniform_inductive_skeleton_joint Γ ind u args T
    (typed : typing Σ Γ (tInd ind u args) T)
    (arguments_complete : uniform_arguments Γ (map trans args) args)
    (inputs : All (uniform_shapes Γ) args) :
  uniform_shapes Γ (tInd ind u args).
Proof.
  destruct (skeleton_inductive_data typed)
    as [declared_block [declared_body [declared [instance arguments]]]].
  destruct arguments_complete as [bound ready].
  pose proof (input_ready := inputs).
  destruct (eventually_all _ args input_ready) as [shape_bound shapes].
  exists (S (Nat.max bound shape_bound)). intros fuel enough Γ' contexts hw result found.
  destruct fuel as [|fuel]; [lia|].
  assert (typed_arguments : ∥ ctx_inst (typing Σ) Γ' args
      (List.rev (ind_telescope declared_block declared_body u)) ∥).
  { exact (sq3 (fun c g a => ctx_inst_cumul_ctx (wfΣ := settings.(validation_environment)) a
      (conv_ctx_cumul_ctx c) g) contexts hw (sq arguments)). }
  destruct (saturated_inductive_complete settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (search fuel) hw declared instance typed_arguments (ready fuel ltac:(lia) Γ' contexts))
    as [saturated [saturated_found compared]].
  assert (public_found : search (S fuel) Γ' hw (trans (tInd ind u args)) = Some saturated).
  { cbn [trans]. destruct (map trans args) as [|raw raws].
    - cbn [Ast.mkApps infer_template]. now rw saturated_found.
    - cbn [Ast.mkApps infer_template]. unfold infer_application.
      cbn [when_verified Ast.isApp]. rw saturated_found.
      destruct saturated as [t [A certificates]]. reflexivity. }
  rw public_found in found. injection found as same. subst result.
  destruct (saturated_inductive_application_shape settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (search fuel) hw declared saturated saturated_found)
    as [recovered [[shape recovered_typed] subjects]].
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  exact (actual_argument_skeletons settings fuel Γ Γ' contexts hw args recovered
    (shapes fuel ltac:(lia)) subjects).
Qed.

Lemma uniform_constructor_skeleton_joint Γ ind k u args T
    (typed : typing Σ Γ (tConstruct ind k u args) T)
    (arguments_complete : uniform_arguments Γ (map trans args) args)
    (inputs : All (uniform_shapes Γ) args) :
  uniform_shapes Γ (tConstruct ind k u args).
Proof.
  destruct (skeleton_constructor_data typed)
    as [declared_block [declared_body [cd [declared [instance arguments]]]]].
  destruct arguments_complete as [bound ready].
  pose proof (input_ready := inputs).
  destruct (eventually_all _ args input_ready) as [shape_bound shapes].
  exists (S (Nat.max bound shape_bound)). intros fuel enough Γ' contexts hw result found.
  destruct fuel as [|fuel]; [lia|].
  assert (typed_arguments : ∥ ctx_inst (typing Σ) Γ' args
      (List.rev (cstr_telescope ind declared_block cd u)) ∥).
  { exact (sq3 (fun c g a => ctx_inst_cumul_ctx (wfΣ := settings.(validation_environment)) a
      (conv_ctx_cumul_ctx c) g) contexts hw (sq arguments)). }
  destruct (saturated_constructor_complete settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (search fuel) hw declared instance typed_arguments (ready fuel ltac:(lia) Γ' contexts))
    as [saturated [saturated_found compared]].
  assert (public_found : search (S fuel) Γ' hw (trans (tConstruct ind k u args)) = Some saturated).
  { cbn [trans]. destruct (map trans args) as [|raw raws].
    - cbn [Ast.mkApps infer_template]. now rw saturated_found.
    - cbn [Ast.mkApps infer_template]. unfold infer_application.
      cbn [when_verified Ast.isApp]. rw saturated_found.
      destruct saturated as [t [A certificates]]. reflexivity. }
  rw public_found in found. injection found as same. subst result.
  destruct (saturated_constructor_application_shape settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (search fuel) hw declared saturated saturated_found)
    as [recovered [[shape recovered_typed] subjects]].
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  exact (actual_argument_skeletons settings fuel Γ Γ' contexts hw args recovered
    (shapes fuel ltac:(lia)) subjects).
Qed.

Theorem uniform_case_skeleton_joint Γ ci p c brs (source : recovery_case_source (Σ := Σ) Γ ci p c brs)
    (arguments_complete : uniform_arguments Γ (map trans p.(pparams)) p.(pparams))
    (parameters : All (uniform_recovery_skeleton settings Γ) p.(pparams))
    (returns : uniform_recovery_skeleton settings
      (Γ ,,, case_predicate_context ci.(ci_ind) source.(case_source_block) source.(case_source_body) p)
      p.(preturn))
    (scrutinees : uniform_recovery_skeleton settings Γ c)
    (branches : All2i (fun i cd br => eventually
      (case_branch_skeleton_ready settings Γ ci source.(case_source_block) source.(case_source_body) p i cd br))
      0 source.(case_source_body).(ind_ctors) brs) :
  uniform_recovery_skeleton settings Γ (tCase ci p c brs).
Proof.
  destruct source as [md id ps indices declared hc hret side typed_branches].
  cbn in returns, branches.
  destruct side as [npars predicate instance hwPred cached elimination relevance
    typedArgs finite eta indices_eq sort_eq].
  pose proof (source_parameters := erased_case_parameters wfΣ declared predicate typedArgs).
  destruct arguments_complete as [argument_bound arguments_ready].
  destruct (eventually_all _ p.(pparams) parameters) as [parameter_bound parameter_shapes].
  destruct returns as [return_bound return_shapes].
  destruct scrutinees as [scrutinee_bound scrutinee_shapes].
  destruct (eventually_all2i _ _ _ _ branches) as [branch_bound branch_shapes].
  exists (S (Nat.max argument_bound (Nat.max parameter_bound
    (Nat.max return_bound (Nat.max scrutinee_bound branch_bound))))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  assert (comparisons : forall params,
    All2 (inferred_argument_subject (search fuel) Γ' hw) (map trans p.(pparams)) params ->
    ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥).
  { intros params actual.
    assert (typed_parameters : ∥ ctx_inst (typing Σ) Γ' p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥).
    { exact (sq3 (fun c g a => ctx_inst_cumul_ctx (wfΣ := wfΣ) a
        (conv_ctx_cumul_ctx c) g) contexts hw (sq source_parameters)). }
    destruct typed_parameters as [typed_parameters].
    exact (actual_argument_comparisons settings (search fuel) Γ' hw p.(pparams) params _
      typed_parameters (arguments_ready fuel ltac:(lia) Γ' contexts) actual). }
  cbn [trans infer_template] in found.
  eapply (infer_case_skeleton settings (search fuel) Γ' hw ci p c brs md id result declared);
    [| | | |exact found].
  - intros inferred accepted. exact (scrutinee_shapes fuel ltac:(lia) Γ' contexts hw inferred accepted).
  - intros params actual. exact (actual_argument_skeletons settings fuel Γ Γ' contexts hw
      p.(pparams) params (parameter_shapes fuel ltac:(lia)) actual).
  - intros params actual cache names hwReturn inferred accepted.
    pose (p' := {| puinst := p.(puinst); pparams := params; pcontext := p.(pcontext);
      preturn := p.(preturn); psort := p.(psort); pindices := p.(pindices) |}).
    assert (new_context : case_predicate_context_gen ci.(ci_ind) md id params p.(puinst)
      (map decl_name cache) = inst_case_context params p.(puinst) p.(pcontext)).
    { rw names. change (case_predicate_context ci.(ci_ind) md id p' = inst_case_predicate_context p').
      exact (case_predicate_context_eq (p := p') cached). }
    assert (return_contexts : ∥ conv_ctx Σ
      (Γ' ,,, case_predicate_context_gen ci.(ci_ind) md id params p.(puinst) (map decl_name cache))
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p) ∥).
    { pose proof (compared := comparisons params actual).
      destruct contexts as [contexts]. destruct hw as [hw]. pose proof (new_wf := hwReturn). destruct new_wf as [new_wf].
      destruct compared as [compared].
      destruct (context_conversion_extension wfΣ contexts hw hwPred) as [old_wf old_contexts].
      rw new_context in new_wf |- *.
      rw (case_predicate_context_eq cached) in old_wf, old_contexts |- *.
      pose proof (parameter_contexts := predicate_context_conversion_from_parameters wfΣ hw
        declared instance cached compared old_wf new_wf).
      apply sq. eapply (conv_ctx_trans (wfΣ := wfΣ));
        [exact new_wf|exact old_wf| |exact old_contexts].
      exact (conv_ctx_sym (wfΣ := wfΣ) old_wf new_wf parameter_contexts). }
    exact (return_shapes fuel ltac:(lia) _ return_contexts hwReturn inferred accepted).
  - intros params actual p' instances params_eq.
    pose proof (ready := branch_shapes fuel ltac:(lia)).
    clear found result typed_branches branches branch_shapes.
    induction ready as [i|i cd br cds brs [decl [cache [branch_wf body_shape]]] rest ih];
      [constructor|].
    constructor; [|exact ih]. intros new_cache names hwBody inferred accepted.
    assert (new_context : case_branch_context ci.(ci_ind) md p' (map decl_name new_cache) cd =
      inst_case_context params p.(puinst) br.(bcontext)).
    { rw names (case_branch_context_eq (p := p') (br := br) cache).
      unfold inst_case_branch_context. now rw instances params_eq. }
    assert (body_contexts : ∥ conv_ctx Σ
      (Γ' ,,, case_branch_context ci.(ci_ind) md p' (map decl_name new_cache) cd)
      (Γ ,,, case_branch_context ci.(ci_ind) md p (map decl_name br.(bcontext)) cd) ∥).
    { pose proof (compared := comparisons params actual).
      destruct contexts as [contexts]. destruct hw as [hw]. pose proof (new_wf := hwBody). destruct new_wf as [new_wf].
      destruct compared as [compared].
      destruct (context_conversion_extension wfΣ contexts hw branch_wf) as [old_wf old_contexts].
      rw new_context in new_wf |- *.
      rw (case_branch_context_eq (p := p) (br := br) cache) in old_wf, old_contexts |- *.
      pose proof (parameter_contexts := branch_context_conversion_from_parameters wfΣ hw
        decl instance cache compared old_wf new_wf).
      apply sq. eapply (conv_ctx_trans (wfΣ := wfΣ));
        [exact new_wf|exact old_wf| |exact old_contexts].
      exact (conv_ctx_sym (wfΣ := wfΣ) old_wf new_wf parameter_contexts). }
    exact (body_shape _ body_contexts hwBody inferred accepted).
Qed.
End JointSkeleton.
