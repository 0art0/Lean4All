(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of recursive definition reconstruction *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality PCUICLiftSubst
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICAlphaAdmissible
  PCUICGuardCondition PCUICClosedTyp.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional TemplateRecursiveTyping
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateCaseCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))

  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize.
Local Abbreviation search := (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
  normalize guards).
Local Abbreviation uniform := (uniform_reconstruction wfΣ hInj hNorm hComparison normalize guards).

Definition recursive_type_agreement Γ (d d' : def sort term) : Type :=
  (d.(dname) = d'.(dname)) * ((d.(rarg) = d'.(rarg)) *
    (compare_sort Σ Conv d.(dsort) d'.(dsort) *
      ∥ cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ∥)).

Definition uniform_recursive_input Γ Ξ (raw : TemplateBasicAst.def Ast.term) (d : def sort term) : Type :=
  (raw.(TemplateBasicAst.dname) = d.(dname)) *
  ((raw.(TemplateBasicAst.rarg) = d.(rarg)) *
   (isSortRel d.(dsort) d.(dname).(binder_relevance) *
    (uniform Γ raw.(TemplateBasicAst.dtype) d.(dtype) (tSort d.(dsort)) *
     uniform (Γ ,,, Ξ) raw.(TemplateBasicAst.dbody) d.(dbody) (lift0 #|Ξ| d.(dtype))))).

Theorem recover_recursive_types_complete Γ Ξ raws ds
    (inputs : All2 (uniform_recursive_input Γ Ξ) raws ds) :
  eventually (fun fuel => forall Γ' (contexts : ∥ conv_ctx Σ Γ' Γ ∥)
      (hwΓ' : ∥ wf_local Σ Γ' ∥),
    {result & (recover_definition_types (sq wfΣ) normalize
        (search fuel) Γ' hwΓ' raws = Some result) *
      All2 (recursive_type_agreement Γ') ds result.π1}).
Proof.
  induction inputs as [|raw d raws ds [names [rargs [relevance [[bound ready] body]]]] tail ih].
  - exists 0. intros fuel enough Γ' contexts hwΓ'. eexists. split; [reflexivity|constructor].
  - destruct raw as [raw_name raw_type raw_body raw_rarg]. cbn in names, rargs.
    subst raw_name raw_rarg.
    destruct ih as [tail_bound tail_ready]. exists (Nat.max bound tail_bound).
    intros fuel enough Γ' contexts hwΓ'.
    destruct (ready fuel ltac:(lia) Γ' contexts hwΓ') as [inferred [found compared]].
    destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize
      inferred compared)) as [[A [s hA]] [sorted [subjects sorts]]].
    assert (rel : relevance_of_sort s = d.(dname).(binder_relevance)).
    { pose proof (sub := subjects). destruct sub as [subjects0].
      pose proof (hs := hA). destruct hs as [[hA0 readA]].
      exact (reconstructed_domain_relevance wfΣ hInj hNorm subjects0 hA0 relevance). }
    cbn [recover_definition_types]. rw found sorted.
    cbn -[Classes.eq_dec recover_definition_types].
    match goal with |- context [match ?test with left _ => _ | right _ => _ end] =>
      destruct test as [checked|invalid]; [|contradiction]
    end.
    destruct (tail_ready fuel ltac:(lia) Γ' contexts hwΓ') as [result [accepted comparisons]].
    rw accepted. destruct result as [out hout]. cbn in comparisons |- *.
    eexists. split; [reflexivity|].
    constructor; [|exact comparisons].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact sorts|exact subjects].
Qed.

(** Convert the recursive contexts using the declaration type comparisons.
    Bodies are not needed to build either context. *)
Lemma recursive_context_conversion Γ ds ds'
    (hw : wf_local Σ (Γ ,,, fix_context ds))
    (compared : All2 (recursive_type_agreement Γ) ds ds') :
  ∥ conv_ctx Σ (Γ ,,, fix_context ds) (Γ ,,, fix_context ds') ∥.
Proof.
  assert (build : forall Θ Θ', ∥ conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ∥ ->
    wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| ds) ->
    ∥ conv_ctx Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| ds)
      (Γ ,,, Θ' ,,, fix_context_gen #|Θ| ds') ∥).
  { clear hw. induction compared as [|d d' ds ds' [names [rargs [sorts types]]] tail ih]; intros Θ Θ' contexts hwL.
    - exact contexts.
    - rw recursive_context_cons in hwL.
      pose proof (headWf := wf_local_app_l _ _ _ hwL).
      pose proof (prefixWf := (All_local_env_tip headWf).1).
      rw !recursive_context_cons.
      apply (ih (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
        (Θ' ,, vass d'.(dname) d'.(dsort) (lift0 #|Θ| d'.(dtype)))); [|exact hwL].
      pose proof (tps := types). destruct tps as [types0].
      pose proof (ctxs := contexts). destruct ctxs as [contexts0].
      pose proof (lifted := weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := Θ) prefixWf
        (wf_local_closed_context (cumulSpec0_wf_local types0)) types0).
      apply sq.
      eapply reconstruction_context_assumption;
        [exact wfΣ|exact contexts0| |exact sorts|exact lifted].
      now rw names. }
  exact (build [] [] (sq (cumul_ctx_pb_refl (wf_local_app_l _ _ _ hw))) hw).
Qed.

Definition recursive_definition_agreement Γ Ξ (d d' : def sort term) : Type :=
  recursive_type_agreement Γ d d' *
  ∥ cumulSpec0 typing Σ (Γ ,,, Ξ) Conv d.(dbody) d'.(dbody) (lift0 #|Ξ| d.(dtype)) ∥.

Lemma recovered_recursive_body Γ Ξ raw d
    (hwΞ : ∥ wf_local Σ (Γ ,,, Ξ) ∥)
    (complete : uniform (Γ ,,, Ξ) raw d.(dbody) (lift0 #|Ξ| d.(dtype))) :
  eventually (fun fuel => forall Γ' (contexts : ∥ conv_ctx Σ Γ' Γ ∥)
      (hwΓ' : ∥ wf_local Σ Γ' ∥) Ξ'
    (hwΞ' : ∥ wf_local Σ (Γ' ,,, Ξ') ∥)
    (recursive_contexts : ∥ conv_ctx Σ (Γ' ,,, Ξ) (Γ' ,,, Ξ') ∥)
    (size : #|Ξ'| = #|Ξ|) d'
    (types : recursive_type_agreement Γ' d d'),
    {inferred & (search fuel (Γ' ,,, Ξ') hwΞ' raw = Some inferred) *
      ((forall expected : ∥ typing Σ (Γ' ,,, Ξ')
          (lift0 #|Ξ'| d'.(dtype)) (tSort d'.(dsort)) ∥,
        {certificate & check_metadata_inferred (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
          normalize
          expected (existT _ inferred.π2.π1 (map_squash fst inferred.π2.π2))
          = Some certificate}) *
       ∥ cumulSpec0 typing Σ (Γ' ,,, Ξ) Conv d.(dbody) inferred.π1
         (lift0 #|Ξ| d.(dtype)) ∥)}).
Proof.
  destruct complete as [bound ready]. exists bound.
  intros fuel enough Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size d'
    [names [rargs [sorts types]]].
  pose proof (extension := sq3 (fun c g w =>
    context_conversion_extension wfΣ c g w) contexts hwΓ' hwΞ).
  pose proof (oldContexts := map_squash (fun e => e.2) extension).
  pose proof (hwOld := map_squash (fun e => e.1) extension).
  pose proof (newToSource := sq4 (fun g o n r =>
    conv_ctx_trans (wfΣ := wfΣ) g o (conv_ctx_sym (wfΣ := wfΣ) o g r) n)
    hwΞ' hwOld oldContexts recursive_contexts).
  destruct (ready fuel enough _ newToSource hwΞ') as [inferred [found compared]].
  assert (retyped : ∥ cumulSpec0 typing Σ (Γ' ,,, Ξ') Conv d.(dbody) inferred.π1
    (lift0 #|Ξ'| d'.(dtype)) ∥).
  { pose proof (cmp := compared). destruct cmp as [compared0].
    pose proof (ctx := hwΓ'). destruct ctx as [hwΓ'0].
    pose proof (ctx' := hwΞ'). destruct ctx' as [hwΞ'0].
    pose proof (tps := types). destruct tps as [types0].
    pose proof (lifted := weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := Ξ') hwΞ'0
      (wf_local_closed_context hwΓ'0) types0).
    rw size in lifted.
    assert (sourceAtExpected : typing Σ (Γ' ,,, Ξ') d.(dbody) (lift0 #|Ξ'| d'.(dtype))).
    { rw size.
      eapply type_Cumul;
        [exact (cumul_typing wfΣ _ Conv _ _ _ compared0).1| |exact lifted].
      exact (cumul_typing wfΣ _ Conv _ _ _ lifted).2. }
    exact (sq (reconstructed_subject_retype wfΣ compared0 sourceAtExpected)). }
  exists inferred. split; [exact found|]. split.
  { intro expected.
    exact (answers (check_metadata_inferred_complete wfΣ hInj hNorm hComparison normalize
      expected inferred.π2.π1
      (map_squash fst inferred.π2.π2)
      (map_squash (fun h => (cumul_typing wfΣ _ Conv _ _ _ h).2) retyped))). }
  exact (sq3 (fun r o c =>
    context_conversion_cumulSpec0 (wfΣ := wfΣ) r o c)
    recursive_contexts hwOld compared).
Qed.

Theorem recover_recursive_bodies_complete Γ Ξ raws ds
    (hwΞ : ∥ wf_local Σ (Γ ,,, Ξ) ∥)
    (inputs : All2 (uniform_recursive_input Γ Ξ) raws ds) :
  eventually (fun fuel => forall Γ' (contexts : ∥ conv_ctx Σ Γ' Γ ∥)
      (hwΓ' : ∥ wf_local Σ Γ' ∥) Ξ'
    (hwΞ' : ∥ wf_local Σ (Γ' ,,, Ξ') ∥)
    (recursive_contexts : ∥ conv_ctx Σ (Γ' ,,, Ξ) (Γ' ,,, Ξ') ∥)
    (size : #|Ξ'| = #|Ξ|) ds'
    (readTypes : ∥ All2 definition_type_readback raws ds' ∥)
    (typed : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ') ds' ∥)
    (compared : All2 (recursive_type_agreement Γ') ds ds'),
    {result & (recover_definition_bodies (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        (search fuel) Γ' hwΓ' Ξ' hwΞ' raws ds' readTypes typed = Some result) *
      All2 (recursive_definition_agreement Γ' Ξ) ds result.π1}).
Proof.
  induction inputs as [|raw d raws ds [names [rargs [relevance [types bodies]]]] tail ih].
  - exists 0. intros fuel enough Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size ds'
      readTypes typed compared.
    depelim compared. eexists. split; [reflexivity|constructor].
  - destruct (recovered_recursive_body Γ Ξ raw.(TemplateBasicAst.dbody) d hwΞ bodies) as [bound ready].
    destruct ih as [tail_bound tail_ready]. exists (Nat.max bound tail_bound).
    intros fuel enough Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size ds' readTypes typed compared.
    depelim compared.
    pose proof (headType := map_squash All_hd typed).
    pose proof (tailTypes := map_squash All_tl typed).
    pose proof (headRead := map_squash all2_hd readTypes).
    pose proof (tailRead := map_squash all2_tl readTypes).
    cbn [recover_definition_bodies recursive_types_split].
    match goal with
    | typeComparison : recursive_type_agreement _ _ ?d' |- _ =>
      destruct (ready fuel ltac:(lia) Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size d'
        typeComparison) as [inferred [found [checks subjects]]]
    end.
    rw found. destruct inferred as [body [A hpf]]. cbn in subjects.
    match goal with
    | |- context [check_metadata_inferred _ _ _ _ _ ?expected _] =>
      destruct (checks expected) as [certificate accepted]
    end.
    rw accepted.
    (* the recursive call's own certificates are the ones to use *)
    match goal with
    | comparisons : All2 (recursive_type_agreement _) _ ?ds0 |- _ =>
      match goal with
      | |- context [recover_definition_bodies _ _ _ _ _ _ _ _ _ _ _ _ ?tr ?tt] =>
        destruct (tail_ready fuel ltac:(lia) Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size
          ds0 tr tt comparisons) as [result [restFound restCompared]]
      end
    end.
    rw restFound. destruct result as [out hout]. cbn in restCompared.
    eexists. split; [reflexivity|]. constructor; [|exact restCompared].
    split; [assumption|exact subjects].
Qed.

Definition recursive_wellformed kind ds : bool :=
  match kind with Fix => wf_fixpoint Σ ds | CoFix => wf_cofixpoint Σ ds end.

(** These hypotheses concern the kernel's abstract guard and its syntactic
    recursive-block checks. They supply neither typing nor search success.
    This readback-only premise is too strong for general guarded recursion:
    [TemplateRecursiveCompatibilityTests] proves that it excludes guarded
    cofix blocks with a saturated, nonempty inductive result. Equal erasures
    also admit an unsaturated application, rejected by [check_one_cofix].
    [PCUICRecursiveSkeleton] proves the syntactic transport with matching
    computational skeletons instead. The completeness results below remain
    conditional on this premise; they do not establish its realizability. *)
Definition annotation_recursive_compatibility : Type :=
  forall kind Γ Γ' raw ds out,
    conv_ctx Σ Γ' Γ ->
    All2 definition_readback raw (map translate_definition ds) ->
    All2 definition_readback raw (map translate_definition out) ->
    guard kind Σ Γ ds -> recursive_wellformed kind ds ->
    guard kind Σ Γ' out * recursive_wellformed kind out.

Theorem uniform_reconstruction_Recursive
    (compatible : annotation_recursive_compatibility) kind Γ (hwΓ : ∥ wf_local Σ Γ ∥)
    raw ds n d
    (hwRecursive : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
    (typed : ∥ typing Σ Γ (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end)
      d.(dtype) ∥)
    (lookup : nth_error ds n = Some d)
    (readback : All2 definition_readback raw (map translate_definition ds))
    (inputs : All2 (uniform_recursive_input Γ (fix_context ds)) raw ds) :
  uniform Γ (match kind with Fix => Ast.tFix raw n | CoFix => Ast.tCoFix raw n end)
    (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end) d.(dtype).
Proof.
  assert (sourceChecks : guard kind Σ Γ ds * recursive_wellformed kind ds).
  { pose proof (tp := typed). destruct tp as [typed0].
    destruct kind; cbn in typed0 |- *.
    - destruct (inversion_tFix typed0) as [decl [hw [guarded [found [types [bodies checked]]]]]].
      split; assumption.
    - destruct (inversion_tCoFix typed0) as [decl [hw [guarded [found [types [bodies checked]]]]]].
      split; assumption. }
  destruct sourceChecks as [sourceGuard sourceWellformed].
  destruct (recover_recursive_types_complete Γ (fix_context ds) raw ds inputs)
    as [type_bound type_ready].
  destruct (recover_recursive_bodies_complete Γ (fix_context ds) raw ds hwRecursive inputs)
    as [body_bound body_ready].
  exists (S (Nat.max type_bound body_bound)).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  (* the reference derivation is transported along the recovered context
     conversion, so what it yields is propositional *)
  pose proof (typedSource := sq3 (fun c g h =>
    context_conversion_typing (wfΣ := wfΣ) c g h) contexts hwΓ' typed).
  assert (sourceCertificates : guard kind Σ Γ' ds *
    (∥ All (on_def_type (lift_typing1 (typing Σ)) Γ') ds ∥ *
      (∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ') ds ∥ *
        recursive_wellformed kind ds))).
  { pose proof (ts := typedSource). destruct ts as [typedSource0].
    destruct kind; cbn in typedSource0 |- *.
    - destruct (inversion_tFix typedSource0)
        as [decl [hw [guarded [found [types [bodies checked]]]]]].
      split; [exact guarded|]. split; [exact (sq types)|].
      split; [exact (sq bodies)|exact checked].
    - destruct (inversion_tCoFix typedSource0)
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
    exact (recursive_context_conversion Γ' ds ds' hwOld0 typesCompared). }
  assert (size : #|fix_context ds'| = #|fix_context ds|).
  { rw !fix_context_length. exact (eq_sym (All2_length typesCompared)). }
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
  all: assert (newChecks : guard _ Σ Γ' out * recursive_wellformed _ out)
    by (pose proof (ro := readOut); destruct ro as [readOut0];
        pose proof (ctxs := contexts); destruct ctxs as [contexts0];
        exact (compatible _ Γ Γ' raw ds out contexts0 readback readOut0
          sourceGuard sourceWellformed)).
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

End Completeness.
