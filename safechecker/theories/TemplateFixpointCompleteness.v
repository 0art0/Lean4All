(* Distributed under the terms of the MIT license. *)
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
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search := (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation uniform := (uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).

Definition recursive_type_agreement Γ (d d' : def sort term) : Type :=
  (d.(dname) = d'.(dname)) * ((d.(rarg) = d'.(rarg)) *
    (compare_sort Σ Conv d.(dsort) d'.(dsort) *
      cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))).

Definition uniform_recursive_input Γ Ξ (raw : TemplateBasicAst.def Ast.term) (d : def sort term) : Type :=
  (raw.(TemplateBasicAst.dname) = d.(dname)) *
  ((raw.(TemplateBasicAst.rarg) = d.(rarg)) *
   (isSortRel d.(dsort) d.(dname).(binder_relevance) *
    (uniform Γ raw.(TemplateBasicAst.dtype) d.(dtype) (tSort d.(dsort)) *
     uniform (Γ ,,, Ξ) raw.(TemplateBasicAst.dbody) d.(dbody) (lift0 #|Ξ| d.(dtype))))).

Theorem recover_recursive_types_complete Γ Ξ raws ds
    (inputs : All2 (uniform_recursive_input Γ Ξ) raws ds) :
  eventually (fun fuel => forall Γ' (contexts : conv_ctx Σ Γ' Γ) (hwΓ' : wf_local Σ Γ'),
    {result & (recover_definition_types wfΣ hInj normalize head_fuel (search fuel) Γ' hwΓ' raws = Some result) *
      All2 (recursive_type_agreement Γ') ds result.π1}).
Proof.
  induction inputs as [|raw d raws ds [names [rargs [relevance [[bound ready] body]]]] tail ih].
  - exists 0. intros fuel enough Γ' contexts hwΓ'. eexists. split; [reflexivity|constructor].
  - destruct raw as [raw_name raw_type raw_body raw_rarg]. cbn in names, rargs.
    subst raw_name raw_rarg.
    destruct ih as [tail_bound tail_ready]. exists (Nat.max bound tail_bound).
    intros fuel enough Γ' contexts hwΓ'.
    destruct (ready fuel ltac:(lia) Γ' contexts hwΓ') as [inferred [found compared]].
    destruct (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel inferred compared)
      as [[A [s [hA readA]]] [sorted [subjects sorts]]].
    pose proof (rel := reconstructed_domain_relevance wfΣ hInj hNorm subjects hA relevance).
    cbn [recover_definition_types]. rw found sorted.
    cbn -[Classes.eq_dec recover_definition_types].
    match goal with |- context [match ?test with left _ => _ | right _ => _ end] =>
      destruct test as [checked|invalid]; [|contradiction]
    end.
    destruct (tail_ready fuel ltac:(lia) Γ' contexts hwΓ') as [result [accepted comparisons]].
    rw accepted. destruct result as [out [readTypes typeRules]]. cbn in comparisons |- *.
    eexists. split; [reflexivity|].
    constructor; [repeat split; cbn; try reflexivity; assumption|exact comparisons].
Qed.

(** Convert the recursive contexts using the declaration type comparisons.
    Bodies are not needed to build either context. *)
Lemma recursive_context_conversion Γ ds ds'
    (hw : wf_local Σ (Γ ,,, fix_context ds))
    (compared : All2 (recursive_type_agreement Γ) ds ds') :
  conv_ctx Σ (Γ ,,, fix_context ds) (Γ ,,, fix_context ds').
Proof.
  assert (build : forall Θ Θ', conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ->
    wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| ds) ->
    conv_ctx Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| ds)
      (Γ ,,, Θ' ,,, fix_context_gen #|Θ| ds')).
  { clear hw. induction compared as [|d d' ds ds' [names [rargs [sorts types]]] tail ih]; intros Θ Θ' contexts hwL.
    - exact contexts.
    - rw recursive_context_cons in hwL.
      pose proof (headWf := wf_local_app_l _ _ _ hwL).
      pose proof (prefixWf := (All_local_env_tip headWf).1).
      pose proof (lifted := weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := Θ) prefixWf
        (wf_local_closed_context (cumulSpec0_wf_local types)) types).
      rw !recursive_context_cons.
      apply (ih (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
        (Θ' ,, vass d'.(dname) d'.(dsort) (lift0 #|Θ| d'.(dtype)))); [|exact hwL].
      eapply reconstruction_context_assumption; [exact wfΣ|exact contexts| |exact sorts|exact lifted].
      now rw names. }
  exact (build [] [] (cumul_ctx_pb_refl (wf_local_app_l _ _ _ hw)) hw).
Qed.

Definition recursive_definition_agreement Γ Ξ (d d' : def sort term) : Type :=
  recursive_type_agreement Γ d d' *
  cumulSpec0 typing Σ (Γ ,,, Ξ) Conv d.(dbody) d'.(dbody) (lift0 #|Ξ| d.(dtype)).

Lemma recovered_recursive_body Γ Ξ raw d
    (hwΞ : wf_local Σ (Γ ,,, Ξ))
    (complete : uniform (Γ ,,, Ξ) raw d.(dbody) (lift0 #|Ξ| d.(dtype))) :
  eventually (fun fuel => forall Γ' (contexts : conv_ctx Σ Γ' Γ) (hwΓ' : wf_local Σ Γ') Ξ'
    (hwΞ' : wf_local Σ (Γ' ,,, Ξ'))
    (recursive_contexts : conv_ctx Σ (Γ' ,,, Ξ) (Γ' ,,, Ξ'))
    (size : #|Ξ'| = #|Ξ|) d'
    (types : recursive_type_agreement Γ' d d')
    (expected : typing Σ (Γ' ,,, Ξ') (lift0 #|Ξ'| d'.(dtype)) (tSort d'.(dsort))),
    {inferred & (search fuel (Γ' ,,, Ξ') hwΞ' raw = Some inferred) *
      ({certificate & check_metadata_inferred wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        expected (existT _ inferred.π2.π1 inferred.π2.π2.1) = Some certificate} *
       cumulSpec0 typing Σ (Γ' ,,, Ξ) Conv d.(dbody) inferred.π1 (lift0 #|Ξ| d.(dtype)))}).
Proof.
  destruct complete as [bound ready]. exists bound.
  intros fuel enough Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size d' [names [rargs [sorts types]]] expected.
  destruct (context_conversion_extension wfΣ contexts hwΓ' hwΞ) as [hwOld oldContexts].
  pose proof (newToOld := conv_ctx_sym (wfΣ := wfΣ) hwOld hwΞ' recursive_contexts).
  pose proof (newToSource := conv_ctx_trans (wfΣ := wfΣ) hwΞ' hwOld newToOld oldContexts).
  destruct (ready fuel enough _ newToSource hwΞ') as [inferred [found compared]].
  pose proof (lifted := weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := Ξ') hwΞ'
    (wf_local_closed_context hwΓ') types).
  rw size in lifted.
  assert (sourceAtExpected : typing Σ (Γ' ,,, Ξ') d.(dbody) (lift0 #|Ξ'| d'.(dtype))).
  { rw size. eapply type_Cumul; [exact (cumul_typing wfΣ _ Conv _ _ _ compared).1| |exact lifted].
    exact (cumul_typing wfΣ _ Conv _ _ _ lifted).2. }
  pose proof (retyped := reconstructed_subject_retype wfΣ compared sourceAtExpected).
  destruct (check_metadata_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    expected (existT _ inferred.π2.π1 inferred.π2.π2.1) (cumul_typing wfΣ _ Conv _ _ _ retyped).2)
    as [certificate accepted].
  exists inferred. split; [exact found|]. split; [now exists certificate|].
  exact (context_conversion_cumulSpec0 (wfΣ := wfΣ) recursive_contexts hwOld compared).
Qed.

Theorem recover_recursive_bodies_complete Γ Ξ raws ds
    (hwΞ : wf_local Σ (Γ ,,, Ξ))
    (inputs : All2 (uniform_recursive_input Γ Ξ) raws ds) :
  eventually (fun fuel => forall Γ' (contexts : conv_ctx Σ Γ' Γ) (hwΓ' : wf_local Σ Γ') Ξ'
    (hwΞ' : wf_local Σ (Γ' ,,, Ξ'))
    (recursive_contexts : conv_ctx Σ (Γ' ,,, Ξ) (Γ' ,,, Ξ'))
    (size : #|Ξ'| = #|Ξ|) ds'
    (readTypes : All2 definition_type_readback raws ds')
    (typed : All (on_def_type (lift_typing1 (typing Σ)) Γ') ds')
    (compared : All2 (recursive_type_agreement Γ') ds ds'),
    {result & (recover_definition_bodies wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        (search fuel) Γ' hwΓ' Ξ' hwΞ' raws ds' readTypes typed = Some result) *
      All2 (recursive_definition_agreement Γ' Ξ) ds result.π1}).
Proof.
  induction inputs as [|raw d raws ds [names [rargs [relevance [types bodies]]]] tail ih].
  - exists 0. intros fuel enough Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size ds' readTypes typed compared.
    depelim readTypes. eexists. split; [reflexivity|constructor].
  - destruct (recovered_recursive_body Γ Ξ raw.(TemplateBasicAst.dbody) d hwΞ bodies) as [bound ready].
    destruct ih as [tail_bound tail_ready]. exists (Nat.max bound tail_bound).
    intros fuel enough Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size ds' readTypes typed compared.
    depelim readTypes. depelim typed. depelim compared.
    match goal with
    | h : definition_type_readback _ _ |- _ => destruct h as [readName [readRarg readType]]
    end.
    cbn [recover_definition_bodies recursive_types_split].
    match goal with
    | typeRule : on_def_type _ _ ?d', typeComparison : recursive_type_agreement _ _ ?d' |- _ =>
      destruct (ready fuel ltac:(lia) Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size d' typeComparison
        (recursive_lifted_type wfΣ hwΞ' typeRule))
        as [inferred [found [[certificate accepted] subjects]]]
    end.
    rw found. destruct inferred as [body [A [ht readBody]]]. cbn in accepted, subjects |- *.
    rw accepted.
    match goal with
    | typeRules : All (on_def_type _ _) ?ds', comparisons : All2 (recursive_type_agreement _) _ ?ds',
      readTypes : All2 definition_type_readback _ ?ds' |- _ =>
      destruct (tail_ready fuel ltac:(lia) Γ' contexts hwΓ' Ξ' hwΞ' recursive_contexts size
        ds' readTypes typeRules comparisons) as [result [restFound restCompared]]
    end.
    rw restFound. destruct result as [out [readOut [same [outTypes outBodies]]]]. cbn in restCompared |- *.
    eexists. split; [reflexivity|]. constructor; [|exact restCompared].
    split; [assumption|exact subjects].
Qed.

Definition recursive_wellformed kind ds : bool :=
  match kind with Fix => wf_fixpoint Σ ds | CoFix => wf_cofixpoint Σ ds end.

(** These hypotheses concern the kernel's abstract guard and its syntactic
    recursive-block checks. They supply neither typing nor search success. *)
Definition annotation_recursive_compatibility : Type :=
  forall kind Γ Γ' raw ds out,
    conv_ctx Σ Γ' Γ ->
    All2 definition_readback raw (map translate_definition ds) ->
    All2 definition_readback raw (map translate_definition out) ->
    guard kind Σ Γ ds -> recursive_wellformed kind ds ->
    guard kind Σ Γ' out * recursive_wellformed kind out.

Theorem uniform_reconstruction_Recursive
    (compatible : annotation_recursive_compatibility) kind Γ (hwΓ : wf_local Σ Γ)
    raw ds n d
    (hwRecursive : wf_local Σ (Γ ,,, fix_context ds))
    (typed : typing Σ Γ (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end) d.(dtype))
    (lookup : nth_error ds n = Some d)
    (readback : All2 definition_readback raw (map translate_definition ds))
    (inputs : All2 (uniform_recursive_input Γ (fix_context ds)) raw ds) :
  uniform Γ (match kind with Fix => Ast.tFix raw n | CoFix => Ast.tCoFix raw n end)
    (match kind with Fix => tFix ds n | CoFix => tCoFix ds n end) d.(dtype).
Proof.
  assert (sourceChecks : guard kind Σ Γ ds * recursive_wellformed kind ds).
  { destruct kind; cbn in typed |- *.
    - destruct (inversion_tFix typed) as [decl [hw [guarded [found [types [bodies checked]]]]]].
      split; assumption.
    - destruct (inversion_tCoFix typed) as [decl [hw [guarded [found [types [bodies checked]]]]]].
      split; assumption. }
  destruct sourceChecks as [sourceGuard sourceWellformed].
  destruct (recover_recursive_types_complete Γ (fix_context ds) raw ds inputs) as [type_bound type_ready].
  destruct (recover_recursive_bodies_complete Γ (fix_context ds) raw ds hwRecursive inputs) as [body_bound body_ready].
  exists (S (Nat.max type_bound body_bound)).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  pose proof (typedSource := context_conversion_typing (wfΣ := wfΣ) contexts hwΓ' typed).
  assert (sourceCertificates : guard kind Σ Γ' ds *
    (All (on_def_type (lift_typing1 (typing Σ)) Γ') ds *
      (All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ') ds * recursive_wellformed kind ds))).
  { destruct kind; cbn in typedSource |- *.
    - destruct (inversion_tFix typedSource) as [decl [hw [guarded [found [types [bodies checked]]]]]].
      repeat split; assumption.
    - destruct (inversion_tCoFix typedSource) as [decl [hw [guarded [found [types [bodies checked]]]]]].
      repeat split; assumption. }
  destruct sourceCertificates as [oldGuard [oldTypes [oldBodies oldChecked]]].
  destruct (context_conversion_extension wfΣ contexts hwΓ' hwRecursive) as [hwOldRecursive recursiveContexts].
  destruct (type_ready fuel ltac:(lia) Γ' contexts hwΓ') as [typesResult [typesFound typesCompared]].
  destruct typesResult as [ds' [readTypes typeRules]]. cbn in typesCompared.
  pose (hwNewRecursive := recursive_context_certificate wfΣ Γ' ds' typeRules hwΓ').
  pose proof (blockContexts := recursive_context_conversion Γ' ds ds' hwOldRecursive typesCompared).
  assert (size : #|fix_context ds'| = #|fix_context ds|).
  { rw !fix_context_length. exact (eq_sym (All2_length typesCompared)). }
  destruct (body_ready fuel ltac:(lia) Γ' contexts hwΓ' (fix_context ds') hwNewRecursive blockContexts
    size ds' readTypes typeRules typesCompared) as [bodyResult [bodiesFound bodiesCompared]].
  destruct bodyResult as [out [readOut [same [outTypes outBodies]]]]. cbn in bodiesCompared.
  destruct (compatible kind Γ Γ' raw ds out contexts readback readOut sourceGuard sourceWellformed)
    as [newGuard newChecked].
  destruct (All2_nth_error_Some n d bodiesCompared lookup) as [d' [lookup' selected]].
  assert (blockComparison : cumul_mfixpoint
    (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) (compare_sort Σ Conv) Γ' ds out).
  { eapply All2_impl; [exact bodiesCompared|].
    intros def def' [[names [arguments [sorts types]]] bodies].
    assert (binding : eq_binder_annot def.(dname) def'.(dname)) by now rw names.
    exact (types, (bodies, (arguments, (binding, sorts)))). }
  assert (newBodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ') out).
  { now rw -(recursive_signature_context ds' out same). }
  unfold inference_agreement.
  destruct kind; cbn [infer_template]; unfold infer_recursive;
    rw typesFound bodiesFound;
    destruct (guards _ Γ' out) as [accepted|rejected]; try contradiction.
  all: eapply from_some_complete; [exact lookup'|]; intro selected_lookup.
  all: cbn [recursive_wellformed] in newChecked.
  all: eapply when_verified_complete; [exact newChecked|]; intro checked.
  all: eexists; split; [reflexivity|].
  - eapply cumul_Fix; eassumption.
  - eapply cumul_CoFix; eassumption.
Qed.

End Completeness.
