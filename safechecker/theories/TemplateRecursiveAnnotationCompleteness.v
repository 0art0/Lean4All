(* Distributed under the terms of the MIT license. *)
(** Recursive reconstruction from actual computational invariants, rather than
    the legacy readback-only compatibility premise. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICLiftSubst PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICGuardCondition PCUICClosedTyp.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional
  TemplateRecursiveTyping TemplateAnnotationSearch TemplateAnnotationCompleteness
  TemplateMetadataCompleteness TemplateElaborationCompleteness TemplateCaseCompleteness
  TemplateFixpointCompleteness TemplateRecoverySkeleton TemplateRecoveryRecursiveSkeleton
  PCUICPositivitySkeleton PCUICGuardAnnotationInterface.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (settings : validation_settings Σ).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).
Local Abbreviation guards := settings.(validation_guard).
Local Abbreviation search := (infer_template (sq wfΣ) (sq hInj) (sq hNorm)
  (sq hComparison) normalize guards).
Local Abbreviation uniform := (uniform_reconstruction wfΣ hInj hNorm hComparison normalize guards).

Theorem uniform_reconstruction_Recursive_annotations
     kind Γ (hwΓ : ∥ wf_local Σ Γ ∥)
    ds n d
    (hwRecursive : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
    (typed : ∥ typing Σ Γ (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end)
      d.(dtype) ∥)
    (lookup : nth_error ds n = Some d)
    (readback : All2 definition_readback (map trans_definition ds) (map translate_definition ds))
    (inputs : All2 (uniform_recursive_input wfΣ hInj hNorm hComparison normalize guards Γ (fix_context ds)) (map trans_definition ds) ds)
    (type_shapes : All (fun d => uniform_recovery_skeleton settings Γ d.(dtype)) ds)
    (body_shapes : All (fun d => uniform_recovery_skeleton settings
      (Γ ,,, fix_context ds) d.(dbody)) ds) :
  uniform Γ (match kind with Fix => Ast.tFix (map trans_definition ds) n | CoFix => Ast.tCoFix (map trans_definition ds) n end)
    (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end) d.(dtype).
Proof.
  assert (sourceChecks : guard kind Σ Γ ds * recursive_wellformed (Σ := Σ) kind ds).
  { pose proof (tp := typed). destruct tp as [typed0].
    destruct kind; cbn in typed0 |- *.
    - destruct (inversion_tFix (wfΣ := wfΣ) typed0) as [decl [hw [guarded [found [types [bodies checked]]]]]].
      split; assumption.
    - destruct (inversion_tCoFix (wfΣ := wfΣ) typed0) as [decl [hw [guarded [found [types [bodies checked]]]]]].
      split; assumption. }
  destruct sourceChecks as [sourceGuard sourceWellformed].
  destruct (recover_recursive_types_complete wfΣ hInj hNorm hComparison normalize guards Γ (fix_context ds) (map trans_definition ds) ds inputs)
    as [type_bound type_ready].
  destruct (recover_recursive_bodies_complete wfΣ hInj hNorm hComparison normalize guards Γ (fix_context ds) (map trans_definition ds) ds hwRecursive inputs)
    as [body_bound body_ready].
  destruct (eventually_all _ ds type_shapes) as [type_shape_bound type_shape_ready].
  destruct (eventually_all _ ds body_shapes) as [body_shape_bound body_shape_ready].
  exists (S (Nat.max (Nat.max type_bound body_bound)
    (Nat.max type_shape_bound body_shape_bound))).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  (* the reference derivation is transported along the recovered context
     conversion, so what it yields is propositional *)
  pose proof (typedSource := sq3 (fun c g h =>
    context_conversion_typing (wfΣ := wfΣ) c g h) contexts hwΓ' typed).
  assert (sourceCertificates : guard kind Σ Γ' ds *
    (∥ All (on_def_type (lift_typing1 (typing Σ)) Γ') ds ∥ *
      (∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ') ds ∥ *
        recursive_wellformed (Σ := Σ) kind ds))).
  { pose proof (ts := typedSource). destruct ts as [typedSource0].
    destruct kind; cbn in typedSource0 |- *.
    - destruct (inversion_tFix (wfΣ := wfΣ) typedSource0)
        as [decl [hw [guarded [found [types [bodies checked]]]]]].
      split; [exact guarded|]. split; [exact (sq types)|].
      split; [exact (sq bodies)|exact checked].
    - destruct (inversion_tCoFix (wfΣ := wfΣ) typedSource0)
        as [decl [hw [guarded [found [types [bodies checked]]]]]].
      split; [exact guarded|]. split; [exact (sq types)|].
      split; [exact (sq bodies)|exact checked]. }
  destruct sourceCertificates as [oldGuard [oldTypes [oldBodies oldChecked]]].
  pose proof (extension := sq3 (fun c g w =>
    context_conversion_extension wfΣ c g w) contexts hwΓ' hwRecursive).
  pose proof (hwOldRecursive := map_squash (fun e => e.1) extension).
  pose proof (recursiveContexts := map_squash (fun e => e.2) extension).
  destruct (type_ready fuel ltac:(lia) Γ' contexts hwΓ') as [typesResult [typesFound typesCompared]].
  destruct typesResult as [ds' hds']. cbn in typesCompared.
  pose proof (typeRules := map_squash (fun h => h.2) hds').
  pose proof (readTypes := map_squash (fun h => h.1) hds').
  pose proof (hwNewRecursive := sq2 (fun t g =>
    recursive_context_certificate wfΣ Γ' ds' t g) typeRules hwΓ').
  assert (blockContexts : ∥ conv_ctx Σ (Γ' ,,, fix_context ds) (Γ' ,,, fix_context ds') ∥).
  { pose proof (hw := hwOldRecursive). destruct hw as [hwOld0].
    exact (recursive_context_conversion wfΣ Γ' ds ds' hwOld0 typesCompared). }
  assert (size : #|fix_context ds'| = #|fix_context ds|).
  { rw !fix_context_length. exact (eq_sym (All2_length typesCompared)). }
  assert (type_skeletons : All2 recursive_type_skeleton ds ds').
  { eapply (recover_definition_types_skeleton settings (search fuel) Γ' hwΓ' ds
      (existT _ ds' hds'));
      [|exact typesFound].
    eapply All_impl; [exact (type_shape_ready fuel ltac:(lia))|].
    intros def shape result found. exact (shape Γ' contexts hwΓ' result found). }
  assert (body_contexts : ∥ conv_ctx Σ
      (Γ' ,,, fix_context ds') (Γ ,,, fix_context ds) ∥).
  { destruct blockContexts as [blocks]. destruct recursiveContexts as [original].
    destruct hwNewRecursive as [new_wf]. destruct hwOldRecursive as [old_wf].
    apply sq. eapply (conv_ctx_trans (wfΣ := wfΣ));
      [exact new_wf|exact old_wf| |exact original].
    exact (conv_ctx_sym (wfΣ := wfΣ) old_wf new_wf blocks). }
  (* the bodies walk runs on the certificates the function itself built *)
  unfold inference_agreement.
  destruct kind; cbn [infer_template]; unfold infer_recursive; rw typesFound.
  all: match goal with
       | |- context [recover_definition_bodies _ _ _ _ _ _ _ _ ?Ξ0 ?hwΞ0 _ ?ds0 ?tr ?tt] =>
         destruct (body_ready fuel ltac:(lia) Γ' contexts hwΓ' Ξ0 hwΞ0 blockContexts size
           ds0 tr tt typesCompared) as [bodyResult [bodiesFound bodiesCompared]]
       end.
  all: rw bodiesFound.
  all: destruct bodyResult as [out hout]; cbn in bodiesCompared.
  all: pose proof (readOut := map_squash (fun h => h.1) hout).
  all: pose proof (signature := map_squash (fun h => h.2.1) hout).
  all: pose proof (outTypes := map_squash (fun h => h.2.2.1) hout).
  all: pose proof (outBodies := map_squash (fun h => h.2.2.2) hout).
  all: assert (block_skeleton : map skeleton_def ds = map skeleton_def out)
    by (apply recursive_skeleton_map;
        match type of bodiesFound with
        | recover_definition_bodies _ _ _ _ _ _ ?base ?basewf ?rec ?recwf _ ?defs ?types ?typed = Some ?result =>
          eapply (recover_definition_bodies_skeleton settings (search fuel)
            base basewf rec recwf ds defs types typed result)
        end;
        [exact type_skeletons| |exact bodiesFound];
        eapply All_impl; [exact (body_shape_ready fuel ltac:(lia))|];
        intros def shape result found;
        exact (shape _ body_contexts _ result found)).
  all: match type of sourceGuard with
       | guard ?kind _ _ _ =>
         assert (newChecks : guard kind Σ Γ' out * recursive_wellformed (Σ := Σ) kind out)
           by (destruct contexts as [contexts0];
               exact (guard_annotation_checks kind Σ Γ Γ' ds out contexts0 block_skeleton
                 sourceGuard sourceWellformed))
       end.
  all: destruct newChecks as [newGuard newChecked].
  all: destruct (All2_nth_error_Some n d bodiesCompared lookup) as [d' [lookup' selected]].
  all: assert (blockComparison : ∥ cumul_mfixpoint
    (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) (compare_sort Σ Conv) Γ' ds out ∥)
    by (apply All2_sq; eapply All2_impl; [exact bodiesCompared|];
        intros def def' [[names [arguments [sorts types]]] bodies];
        pose proof (tps := types); destruct tps as [types0];
        pose proof (bds := bodies); destruct bds as [bodies0]; apply sq;
        assert (binding : eq_binder_annot def.(dname) def'.(dname)) by (now rw names);
        exact (types0, (bodies0, (arguments, (binding, sorts))))).
  all: assert (newBodiesAt : ∥ All (on_def_body (lift_typing1 (typing Σ))
    (fix_context out) Γ') out ∥)
    by (pose proof (sig := signature); destruct sig as [signature0];
        pose proof (ob := outBodies); destruct ob as [outBodies0]; apply sq;
        now rw -(recursive_signature_context _ out signature0)).
  all: destruct (guards _ Γ' out) as [accepted|rejected]; try contradiction.
  all: eapply from_some_complete; [exact lookup'|]; intro selected_lookup.
  all: cbn [recursive_wellformed] in newChecked.
  all: eapply when_verified_complete; [exact newChecked|]; intro checked.
  all: eexists; split; [reflexivity|].
  all: pose proof (blk := blockComparison); destruct blk as [blockComparison0].
  all: pose proof (nb := newBodiesAt); destruct nb as [newBodies0].
  all: pose proof (ot := outTypes); destruct ot as [outTypes0].
  all: pose proof (ctx := hwΓ'); destruct ctx as [hwΓ'0].
  all: pose proof (olds := oldTypes); destruct olds as [oldTypes0].
  all: pose proof (oldb := oldBodies); destruct oldb as [oldBodies0].
  all: apply sq.
  - eapply cumul_Fix; eassumption.
  - eapply cumul_CoFix; eassumption.
Qed.

Lemma uniform_recursive_skeleton_children_raw Γ (hwΓ : wf_local Σ Γ) kind ds n
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
    (type_shapes : All (fun d => uniform_recovery_skeleton settings Γ d.(dtype)) ds)
    (body_shapes : All (fun d => uniform_recovery_skeleton settings
      (Γ ,,, fix_context ds) d.(dbody)) ds)
    (inputs : All2 (uniform_recursive_input wfΣ hInj hNorm hComparison
      normalize guards Γ (fix_context ds)) (map trans_definition ds) ds) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw result,
    search fuel Γ' hw
      (match kind with Fix => Ast.tFix (map trans_definition ds) n
                     | CoFix => Ast.tCoFix (map trans_definition ds) n end) = Some result ->
    same_computational_annotations
      (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end) result.π1).
Proof.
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

Theorem uniform_recursive_skeleton_children kind Γ (hwΓ : wf_local Σ Γ) ds n
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
    (type_shapes : All (fun d => uniform_recovery_skeleton settings Γ d.(dtype)) ds)
    (body_shapes : All (fun d => uniform_recovery_skeleton settings
      (Γ ,,, fix_context ds) d.(dbody)) ds)
    (inputs : All2 (uniform_recursive_input wfΣ hInj hNorm hComparison
      normalize guards Γ (fix_context ds)) (map trans_definition ds) ds) :
  uniform_recovery_skeleton settings Γ
    (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end).
Proof.
  destruct kind.
  - exact (uniform_recursive_skeleton_children_raw Γ hwΓ Fix ds n
      types bodies type_shapes body_shapes inputs).
  - exact (uniform_recursive_skeleton_children_raw Γ hwΓ CoFix ds n
      types bodies type_shapes body_shapes inputs).
Qed.

End Completeness.
