(* Distributed under the terms of the MIT license. *)
(** Recovered recursive blocks retain their computational types and bodies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary PCUICCumulativitySpec PCUICCases.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateAnnotationCompleteness TemplateElaborationCompleteness
  TemplateTypingCompleteness TemplateGlobalApplicationCompleteness TemplateGlobalHeadCompleteness TemplateCaseCompleteness
  TemplateFixpointCompleteness TemplateRecursiveTyping TemplateRecoveryOccurrence TemplateRecoverySkeleton
  PCUICPositivityAnnotations PCUICPositivitySkeleton.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition recursive_type_skeleton (d d' : def sort term) : Type :=
  (d.(dname) = d'.(dname)) * ((d.(rarg) = d'.(rarg)) *
    same_computational_annotations d.(dtype) d'.(dtype)).
Definition recursive_definition_skeleton (d d' : def sort term) : Type :=
  recursive_type_skeleton d d' * same_computational_annotations d.(dbody) d'.(dbody).

Lemma recursive_skeleton_map ds ds'
    (same : All2 recursive_definition_skeleton ds ds') :
  map skeleton_def ds = map skeleton_def ds'.
Proof.
  induction same as [|d d' ds ds' [[names [arguments types]] bodies] tail ih]; cbn;
    [reflexivity|].
  f_equal; [|exact ih].
  unfold skeleton_def, map_def_su. unfold same_computational_annotations in types, bodies.
  now rw names arguments types bodies.
Qed.

Section Subjects.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).
Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Lemma recover_definition_types_skeleton Γ hw ds result
    (subjects : All (fun d => forall inferred,
      infer Γ hw (trans d.(dtype)) = Some inferred ->
      same_computational_annotations d.(dtype) inferred.π1) ds)
    (found : recover_definition_types (sq wfΣ) normalize infer Γ hw
      (map trans_definition ds) = Some result) :
  All2 recursive_type_skeleton ds result.π1.
Proof.
  induction ds as [|[name ty body arg sd] ds ih] in subjects, result, found |- *.
  - cbn [recover_definition_types] in found. injection found as equal. subst result. constructor.
  - depelim subjects. cbn [List.map trans_definition BasicAst.dtype BasicAst.dbody BasicAst.dname BasicAst.rarg TemplateBasicAst.dtype TemplateBasicAst.dname TemplateBasicAst.rarg recover_definition_types] in found.
    destruct (infer Γ hw (trans ty)) as [inferred|] eqn:inferred_found;
      [|discriminate found].
    destruct (expose_sort (sq wfΣ) normalize inferred) as [[A [sortA sorted]]|] eqn:sorted_found;
      [|discriminate found].
    pose proof (same := expose_sort_retains_subject wfΣ normalize inferred
      (existT _ A (existT _ sortA sorted)) sorted_found).
    destruct (Classes.eq_dec (relevance_of_sort sortA) (binder_relevance name));
      [|discriminate found].
    destruct (recover_definition_types (sq wfΣ) normalize infer Γ hw (map trans_definition ds))
      as [[out certificate]|] eqn:tail_found; [|discriminate found].
    injection found as equal. subst result. constructor.
    + split; [reflexivity|]. split; [reflexivity|]. cbn.
      cbn in same. rw same. apply s. exact inferred_found.
    + exact (ih _ subjects eq_refl).
Qed.

Lemma recover_definition_bodies_skeleton Γ hw Ξ hwΞ source ds types typed result
    (signatures : All2 recursive_type_skeleton source ds)
    (subjects : All (fun d => forall inferred,
      infer (Γ ,,, Ξ) hwΞ (trans d.(dbody)) = Some inferred ->
      same_computational_annotations d.(dbody) inferred.π1) source)
    (found : recover_definition_bodies (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer Γ hw Ξ hwΞ (map trans_definition source) ds types typed = Some result) :
  All2 recursive_definition_skeleton source result.π1.
Proof.
  induction signatures as [|d d' source ds signature signatures ih]
    in subjects, types, typed, result, found |- *.
  - cbn [recover_definition_bodies] in found. injection found as equal. subst result. constructor.
  - depelim subjects. destruct d as [name ty source_body arg sd].
    cbn [List.map trans_definition BasicAst.dtype BasicAst.dbody BasicAst.dname BasicAst.rarg TemplateBasicAst.dbody TemplateBasicAst.dtype TemplateBasicAst.dname TemplateBasicAst.rarg recover_definition_bodies] in found.
    destruct (infer (Γ ,,, Ξ) hwΞ (trans source_body)) as [[body [A hbody]]|] eqn:body_found;
      [|discriminate found].
    match type of found with
    | context [check_metadata_inferred ?a ?b ?c ?e ?f ?cert ?inferred] =>
      destruct (check_metadata_inferred a b c e f cert inferred); [|discriminate found]
    end.
    match type of found with
    | context [recover_definition_bodies _ _ _ _ _ _ _ _ _ _ _ _ ?rest_types ?rest_typed] =>
      destruct (recover_definition_bodies (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
        normalize infer Γ hw Ξ hwΞ (map trans_definition source) ds rest_types rest_typed)
        as [[out certificate]|] eqn:tail_found; [|discriminate found];
      pose proof (tail := ih rest_types rest_typed _ subjects tail_found)
    end.
    injection found as equal. subst result. constructor; [|exact tail].
    split; [exact signature|]. cbn.
    exact (s (existT _ body (existT _ A hbody)) body_found).
Qed.
Lemma infer_recursive_skeleton Γ hw kind source n result
    (type_subjects : All (fun d => forall inferred,
      infer Γ hw (trans d.(dtype)) = Some inferred ->
      same_computational_annotations d.(dtype) inferred.π1) source)
    (body_subjects : forall ds certificate hwΞ,
      recover_definition_types (sq wfΣ) normalize infer Γ hw (map trans_definition source) =
        Some (existT _ ds certificate) ->
      All2 recursive_type_skeleton source ds ->
      All (fun d => forall inferred,
        infer (Γ ,,, fix_context ds) hwΞ (trans d.(dbody)) = Some inferred ->
        same_computational_annotations d.(dbody) inferred.π1) source)
    (found : infer_recursive (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer settings.(validation_guard) Γ hw kind (map trans_definition source) n = Some result) :
  same_computational_annotations
    (match kind with Fix => tFix source n | CoFix => tCoFix source n end) result.π1.
Proof.
  unfold infer_recursive in found.
  destruct (recover_definition_types (sq wfΣ) normalize infer Γ hw (map trans_definition source))
    as [[ds certificate]|] eqn:types_found; [|discriminate found].
  pose proof (signatures := recover_definition_types_skeleton Γ hw source
    (existT _ ds certificate) type_subjects types_found).
  match type of found with
  | context [recover_definition_bodies _ _ _ _ _ _ _ _ _ ?hwΞ _ _ ?types ?typed] =>
    pose proof (subjects := body_subjects ds certificate hwΞ eq_refl signatures);
    destruct (recover_definition_bodies (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer Γ hw (fix_context ds) hwΞ (map trans_definition source) ds types typed)
      as [[out result_certificate]|] eqn:bodies_found; [|discriminate found];
    pose proof (bodies := recover_definition_bodies_skeleton Γ hw (fix_context ds) hwΞ
      source ds types typed (existT _ out result_certificate) signatures subjects bodies_found)
  end.
  destruct (settings.(validation_guard) kind Γ out); [|discriminate found].
  destruct (from_some_result _ _ _ found) as [selected [lookup accepted]].
  destruct kind; cbn in accepted |- *;
    destruct (when_verified_result _ _ _ accepted) as [checked returned];
    injection returned as equal; subst result;
    unfold same_computational_annotations; cbn;
    f_equal; exact (recursive_skeleton_map _ _ bodies).
Qed.
End Subjects.

Section Recovery.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ)
  (recursive_compatibility : annotation_recursive_compatibility (Σ := Σ)).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).
Local Abbreviation guards := settings.(validation_guard).
Local Abbreviation search := (infer_template (sq wfΣ) (sq hInj) (sq hNorm)
  (sq hComparison) normalize guards).

Lemma source_recursive_reconstruction Γ Ξ ds
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds) :
  All2 (uniform_recursive_input wfΣ hInj hNorm hComparison
    normalize guards Γ Ξ) (map trans_definition ds) ds.
Proof.
  induction types as [|d ds head tail ih] in bodies |- *.
  - constructor.
  - inversion bodies as [|? ? body body_tail]; subst.
    destruct head as [unused [u [typed [equal relevance]]]].
    cbn in equal, relevance. subst u.
    constructor; [|exact (ih body_tail)].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact relevance|]. split.
    + exact (typed_erasure_inference_complete settings recursive_compatibility typed).
    + exact (typed_erasure_inference_complete settings recursive_compatibility (unlift_TermTyp body)).
Qed.

Lemma uniform_recursive_raw_skeleton Γ (hwΓ : wf_local Σ Γ) kind ds n
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
    (type_shapes : All (fun d => uniform_recovery_skeleton settings Γ d.(dtype)) ds)
    (body_shapes : All (fun d => uniform_recovery_skeleton settings
      (Γ ,,, fix_context ds) d.(dbody)) ds) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw result,
    search fuel Γ' hw
      (match kind with Fix => Ast.tFix (map trans_definition ds) n
                     | CoFix => Ast.tCoFix (map trans_definition ds) n end) = Some result ->
    same_computational_annotations
      (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end) result.π1).
Proof.
  pose proof (inputs := source_recursive_reconstruction Γ (fix_context ds) ds types bodies).
  destruct (recover_recursive_types_complete wfΣ hInj hNorm hComparison normalize guards
    Γ (fix_context ds) (map trans_definition ds) ds inputs) as [type_bound type_ready].
  destruct (eventually_all _ ds type_shapes) as [type_shape_bound type_ready_shapes].
  destruct (eventually_all _ ds body_shapes) as [body_shape_bound body_ready_shapes].
  pose proof (source_context := recursive_context_certificate wfΣ Γ ds types hwΓ).
  exists (S (Nat.max type_bound (Nat.max type_shape_bound body_shape_bound))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  assert (found' : infer_recursive (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    normalize (search fuel) guards Γ' hw kind (map trans_definition ds) n = Some result).
  { destruct kind; exact found. }
  eapply (infer_recursive_skeleton settings (search fuel) Γ' hw kind ds n result);
    [| |exact found'].
  - eapply All_impl; [exact (type_ready_shapes fuel ltac:(lia))|].
    intros d shape inferred accepted. exact (shape Γ' contexts hw inferred accepted).
  - intros out certificate hwΞ out_found signatures.
    destruct (type_ready fuel ltac:(lia) Γ' contexts hw) as [other [other_found compared]].
    rw out_found in other_found. injection other_found as equal. subst other. cbn in compared.
    assert (recursive_contexts : ∥ conv_ctx Σ
      (Γ' ,,, fix_context out) (Γ ,,, fix_context ds) ∥).
    { destruct contexts as [contexts]. destruct hw as [hw].
      destruct hwΞ as [hwΞ].
      destruct (context_conversion_extension wfΣ contexts hw source_context) as [old_wf old_contexts].
      destruct (recursive_context_conversion wfΣ Γ' ds out old_wf compared) as [block_contexts].
      apply sq. eapply (conv_ctx_trans (wfΣ := wfΣ));
        [exact hwΞ|exact old_wf| |exact old_contexts].
      exact (conv_ctx_sym (wfΣ := wfΣ) old_wf hwΞ block_contexts). }
    eapply All_impl; [exact (body_ready_shapes fuel ltac:(lia))|].
    intros d shape inferred accepted.
    exact (shape _ recursive_contexts hwΞ inferred accepted).
Qed.

Theorem uniform_recursive_skeleton Γ (hwΓ : wf_local Σ Γ) kind ds n
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
    (type_shapes : All (fun d => uniform_recovery_skeleton settings Γ d.(dtype)) ds)
    (body_shapes : All (fun d => uniform_recovery_skeleton settings
      (Γ ,,, fix_context ds) d.(dbody)) ds) :
  uniform_recovery_skeleton settings Γ
    (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end).
Proof.
  destruct kind.
  - exact (uniform_recursive_raw_skeleton Γ hwΓ Fix ds n types bodies type_shapes body_shapes).
  - exact (uniform_recursive_raw_skeleton Γ hwΓ CoFix ds n types bodies type_shapes body_shapes).
Qed.
End Recovery.
