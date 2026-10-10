(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of declaration-certified case recovery *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst
  PCUICConversionBoundary PCUICGlobalEnv PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp PCUICWeakeningTyp PCUICSubstCongr PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICSubslet PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch
  TemplateCaseTyping TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateGlobalHeadCompleteness TemplateGlobalApplicationCompleteness TemplateCaseCompleteness
  TemplateProjectionCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The side conditions of a case are recovered propositionally, so their
    argument walk has to be read out of the squash. *)
Lemma side_arguments {cf : checker_flags} {wfl ty Σ Γ ci p ps md id indices predctx}
    (h : case_side_conditions wfl ty Σ Γ ci p ps md id indices predctx) :
  ctx_inst (ty Σ) Γ (p.(pparams) ++ indices)
    (List.rev (ind_telescope md id p.(puinst))).
Proof. destruct h. assumption. Qed.

(** Opening a squash is only possible in a proposition, so a list of
    squashed facts has to be turned into one squashed list first. *)
Lemma alli_sq {A} {P : nat -> A -> Type} {i l}
    (h : Alli (fun n x => ∥ P n x ∥) i l) : ∥ Alli P i l ∥.
Proof.
  induction h as [n|n x l head tail ih]; [apply sq; constructor|].
  pose proof (hd := head). destruct hd as [head0].
  pose proof (tl := ih). destruct tl as [tail0].
  apply sq. constructor; [exact head0|exact tail0].
Qed.

Section UniformBranchRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (reads : SortReaderComplete (sq wfΣ) (sq hInj) normalize head_fuel)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** The recursive bound is uniform over both converted ambient contexts and
    reconstructed predicates. The expected-type transport is derived from
    declaration typing and the return comparison. *)
Theorem uniform_reconstructed_branch_body {Γ ci md id p i cd br raw}
    (hwΓ : ∥ wf_local Σ Γ ∥)
    (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (hret : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)) ∥) :
  let ptm := case_motive (case_predicate_context ci.(ci_ind) md id p) p in
  let source := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  ∥ typing Σ (Γ ,,, source.1) source.2 (tSort p.(psort)) ∥ ->
  uniform_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards
    (Γ ,,, source.1) raw br.(bbody) source.2 ->
  eventually (fun fuel => forall Γ' (contexts : ∥ conv_ctx Σ Γ' Γ ∥)
      (hwΓ' : ∥ wf_local Σ Γ' ∥)
    params' ret' ps'
    (parameters : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥),
    let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
      preturn := ret'; psort := ps'; pindices := p.(pindices) |} in
    let target := case_branch_type ci.(ci_ind) md id p' br
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i cd in
    ∥ typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps') ∥ ->
    ∥ cumulSpec0 typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) ret' (tSort p.(psort)) ∥ ->
    forall hwTarget,
    {result & (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel guards fuel (Γ' ,,, target.1) hwTarget raw = Some result) *
      ∥ cumulSpec0 typing Σ (Γ' ,,, target.1) Conv br.(bbody) result.π1 target.2 ∥}).
Proof.
  intros ptm source sorted [bound complete].
  exists bound. intros fuel enough Γ' contexts hwΓ' params' ret' ps' parameters p' target
    hret' returns hwTarget.
  (* the recovered context conversions are propositions, so the transports
     along them are too *)
  pose proof (predicateExt := sq3 (fun c g w =>
    context_conversion_extension wfΣ c g w) contexts hwΓ'
    (map_squash typing_wf_local hret)).
  pose proof (hwPredicate := map_squash (fun e => e.1) predicateExt).
  pose proof (predicateContexts := map_squash (fun e => e.2) predicateExt).
  pose proof (sourceExt := sq3 (fun c g w =>
    context_conversion_extension wfΣ c g w) contexts hwΓ'
    (map_squash typing_wf_local sorted)).
  pose proof (hwSource := map_squash (fun e => e.1) sourceExt).
  pose proof (sourceContexts := map_squash (fun e => e.2) sourceExt).
  assert (targetContexts : ∥ conv_ctx Σ (Γ' ,,, target.1) (Γ ,,, source.1) ∥).
  { pose proof (ctx := hwΓ'). destruct ctx as [hwΓ'0].
    pose proof (hp := hwPredicate). destruct hp as [hwPredicate0].
    pose proof (hs := hwSource). destruct hs as [hwSource0].
    pose proof (sc := sourceContexts). destruct sc as [sourceContexts0].
    pose proof (ht := hwTarget). destruct ht as [hwTarget0].
    pose proof (pc := predicateContexts). destruct pc as [predicateContexts0].
    pose proof (par := parameters). destruct par as [parameters0].
    pose proof (srt := sorted). destruct srt as [sorted0].
    pose proof (hr := hret). destruct hr as [hret0].
    pose proof (sortedΓ' := context_conversion_typing (wfΣ := wfΣ) sourceContexts0
      hwSource0 sorted0).
    pose proof (oldConstructor := canonical_branch_constructor_from_sorted_branch wfΣ
      hwΓ'0 declared shape instance (cumul_ctx_inst_left parameters0) cache cached
      hwPredicate0 sortedΓ').
    cbn zeta in oldConstructor. rw (case_branch_context_eq cached) in oldConstructor.
    destruct (reconstructed_branch_constructor wfΣ hwΓ'0 declared instance cached
      parameters0 oldConstructor)
      as [[newConstructor constructorComparison] [branchContexts heads]].
    assert (branchContexts' : conv_ctx Σ (Γ' ,,, source.1) (Γ' ,,, target.1)).
    { unfold source, target. rw !case_branch_type_fst
        (case_branch_context_eq (p := p) cached) (case_branch_context_eq (p := p') cached).
      exact branchContexts. }
    apply sq.
    eapply conv_ctx_trans; [exact hwTarget0|exact hwSource0| |exact sourceContexts0].
    apply conv_ctx_sym; [exact hwSource0|exact hwTarget0|exact branchContexts']. }
  destruct (complete fuel enough (Γ' ,,, target.1) targetContexts hwTarget)
    as [result [found compared]].
  exists result. split; [exact found|].
  pose proof (ctx := hwΓ'). destruct ctx as [hwΓ'0].
  pose proof (hp := hwPredicate). destruct hp as [hwPredicate0].
  pose proof (hs := hwSource). destruct hs as [hwSource0].
  pose proof (sc := sourceContexts). destruct sc as [sourceContexts0].
  pose proof (pc := predicateContexts). destruct pc as [predicateContexts0].
  pose proof (cmp := compared). destruct cmp as [compared0].
  pose proof (par := parameters). destruct par as [parameters0].
  pose proof (ret := returns). destruct ret as [returns0].
  pose proof (srt := sorted). destruct srt as [sorted0].
  pose proof (hrt := hret). destruct hrt as [hret0].
  pose proof (hr := hret'). destruct hr as [hret'0]. apply sq.
  pose proof (hretΓ' := context_conversion_typing (wfΣ := wfΣ) predicateContexts0
    hwPredicate0 hret0).
  pose proof (sortedΓ' := context_conversion_typing (wfΣ := wfΣ) sourceContexts0
    hwSource0 sorted0).
  pose proof (types := reconstructed_branch_type_conversion wfΣ hInj hNorm hwΓ'0 declared
    shape instance cache cached parameters0 hretΓ' returns0 hret'0 sortedΓ').
  eapply cumul_Cumul;
    [exact compared0|exact (cumul_typing wfΣ _ Conv _ _ _ types).2|exact types].
Qed.
End UniformBranchRecovery.

Section DeclarationBranchRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (reads : SortReaderComplete (sq wfΣ) (sq hInj) normalize head_fuel)
  (infer : forall (fuel : nat) Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).

Definition declaration_branch_input Γ ci md id p reference ptm i input : Type :=
  let cd := input.(input_constructor) in
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let source := case_branch_type ci.(ci_ind) md id reference br ptm i cd in
  let target := case_branch_type ci.(ci_ind) md id p br
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd in
  (declared_constructor Σ (ci.(ci_ind), i) md id cd *
    ((raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
      eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))) *
  (typing Σ (Γ ,,, source.1) source.2 (tSort reference.(psort)) *
    eventually (fun fuel => forall hwΔ,
      {result & (infer fuel (Γ ,,, target.1) hwΔ raw.(Ast.bbody) = Some result) *
        ∥ cumulSpec0 typing Σ (Γ ,,, target.1) Conv br.(bbody) result.π1 target.2 ∥})).

(** This is the branch walk used by case recovery. Its sorting callback is
    the declaration certificate builder, and its uniform bound depends only
    on the recursive branch body bounds. *)
Theorem recover_declared_branches_eventual Γ (hwΓ : ∥ wf_local Σ Γ ∥) ci md id p
    reference_params reference_sort ptm inputs i
    (shape : wf_predicate md id p)
    (parameters : ∥ ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (compared : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ reference_params p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (returns : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)) ∥) :
  let reference := {| puinst := p.(puinst); pparams := reference_params;
    pcontext := p.(pcontext); preturn := p.(preturn); psort := reference_sort; pindices := p.(pindices) |} in
  ∥ wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id reference) ∥ ->
  Alli (declaration_branch_input Γ ci md id p reference ptm) i inputs ->
  eventually (fun fuel => forall context_certificates,
    {result & (recover_typed_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel
        (infer fuel) Γ hwΓ ci md id p (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i
        (map input_constructor inputs) (map input_raw_branch inputs) context_certificates
        (declared_branch_type_checker (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
          conversion_budget head_fuel
          Γ hwΓ ci.(ci_ind) md id p parameters instance returns) = Some result) *
      All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci.(ci_ind) md id p
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) i inputs result.π1}).
Proof.
  intros reference hwReference source.
  pose (sorter := declared_branch_type_checker (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    normalize conversion_budget head_fuel
    Γ hwΓ ci.(ci_ind) md id p parameters instance returns).
  assert (ready : Alli (fun n input => eventually (fun fuel =>
    certified_branch_inference_ready (Σ := Σ) (infer fuel) Γ ci md id p
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) sorter n input)) i inputs).
  { eapply Alli_impl; [exact source|]. intros n input [[declared names] [sorted [bound bodies]]].
    exists bound. intros fuel enough. split; [|exact (bodies fuel enough)].
    split; [exact names|]. intros cached hwΔ.
    unfold sorter.
    apply (declared_branch_type_checker_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel); [exact declared|].
    intro declaration.
    refine (certify_reconstructed_case_branch_type wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads Γ hwΓ ci md id p reference_params reference_sort
      shape parameters compared instance cache returns _ _ declaration _ cached hwΔ
      _ _ hwReference (sq sorted)). }
  destruct (eventually_alli _ _ _ ready) as [bound complete].
  exists bound. intros fuel enough context_certificates.
  exact (recover_certified_branches_complete wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel reads (infer fuel) Γ ci md id p
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
    inputs i sorter (complete fuel enough) context_certificates hwΓ).
Qed.
End DeclarationBranchRecovery.

Section UniformDeclarationBranchRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (reads : SortReaderComplete (sq wfΣ) (sq hInj) normalize head_fuel)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition reconstructed_branch_body_ready Γ ci md id p i input fuel : Type :=
  forall Γ' (contexts : ∥ conv_ctx Σ Γ' Γ ∥) (hwΓ' : ∥ wf_local Σ Γ' ∥) params' ret' ps'
    (compared : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥),
  let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
    preturn := ret'; psort := ps'; pindices := p.(pindices) |} in
  let target := case_branch_type ci.(ci_ind) md id p' input.(input_reference_branch)
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i input.(input_constructor) in
  ∥ typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps') ∥ ->
  ∥ cumulSpec0 typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
    Conv p.(preturn) ret' (tSort p.(psort)) ∥ ->
  forall hwTarget,
  {result & (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
    conversion_budget head_fuel guards
    fuel (Γ' ,,, target.1) hwTarget input.(input_raw_branch).(Ast.bbody) = Some result) *
    ∥ cumulSpec0 typing Σ (Γ' ,,, target.1) Conv
      input.(input_reference_branch).(bbody) result.π1 target.2 ∥}.

Definition uniform_case_branch_input Γ ci md id p i input : Type :=
  let cd := input.(input_constructor) in
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let source := case_branch_type ci.(ci_ind) md id p br
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd in
  (declared_constructor Σ (ci.(ci_ind), i) md id cd *
    ((raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
      eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))) *
  (∥ typing Σ (Γ ,,, source.1) source.2 (tSort p.(psort)) ∥ *
    uniform_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards
      (Γ ,,, source.1) raw.(Ast.bbody) br.(bbody) source.2).

(** Uniform branch induction hypotheses suffice for the concrete declaration
    callback used by [infer_case]. There is one bound for every reconstructed
    ambient context, parameter list, return term and return sort. *)
Theorem recover_uniform_declared_branches Γ (hwΓ : ∥ wf_local Σ Γ ∥) ci md id p inputs i
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (hret : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)) ∥)
    (source : Alli (uniform_case_branch_input Γ ci md id p) i inputs) :
  eventually (fun fuel => forall Γ' (contexts : ∥ conv_ctx Σ Γ' Γ ∥)
      (hwΓ' : ∥ wf_local Σ Γ' ∥)
    params' ret' ps' indices'
    (parameters : ∥ ctx_inst (typing Σ) Γ' params'
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (compared : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥),
    let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
      preturn := ret'; psort := ps'; pindices := indices' |} in
    forall (checked_instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
      (hret' : ∥ typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p') ret'
        (tSort ps') ∥),
    ∥ cumulSpec0 typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) ret' (tSort p.(psort)) ∥ ->
    forall cds (constructor_list : map input_constructor inputs = cds) context_certificates,
    {result & (recover_typed_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel
        (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget
          head_fuel guards fuel)
        Γ' hwΓ' ci md id p' (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i
        cds (map input_raw_branch inputs) context_certificates
        (declared_branch_type_checker (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
          conversion_budget head_fuel
          Γ' hwΓ' ci.(ci_ind) md id p' parameters checked_instance hret') = Some result) *
      All2i (branch_reconstruction_agreement (Σ := Σ) Γ' ci.(ci_ind) md id p'
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) i inputs result.π1}).
Proof.
  assert (bodies : Alli (fun n input => eventually
    (reconstructed_branch_body_ready Γ ci md id p n input)) i inputs).
  { eapply Alli_impl; [exact source|]. intros n input [[declared [names cached]] [sorted complete]].
    exact (uniform_reconstructed_branch_body wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel guards hwΓ declared shape instance cache cached hret sorted complete). }
  destruct (eventually_alli _ _ _ bodies) as [bound bodiesReady].
  exists bound. intros fuel enough Γ' contexts hwΓ' params' ret' ps' indices' parameters compared p' checked_instance hret' returns
    cds constructor_list. subst cds. intro context_certificates.
  pose proof (predicateExt := sq3 (fun c g w =>
    context_conversion_extension wfΣ c g w) contexts hwΓ'
    (map_squash typing_wf_local hret)).
  pose proof (hwPredicate := map_squash (fun e => e.1) predicateExt).
  pose proof (predicateContexts := map_squash (fun e => e.2) predicateExt).
  assert (shape' : wf_predicate md id p').
  { destruct shape as [count names]. split; [|exact names]. cbn.
    pose proof (cmp := compared). destruct cmp as [compared0].
    pose proof (length := All2_length (cumul_ctx_inst_All2 compared0)).
    cbn in count. lia. }
  eapply (recover_certified_branches_complete wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel reads).
  pose proof (combined := Alli_mix source (bodiesReady fuel enough)).
  eapply Alli_impl; [exact combined|].
  intros n input [[[declared names] [sorted recursive]] body].
  split; [|exact (body Γ' contexts hwΓ' params' ret' ps' compared hret' returns)].
  split; [exact names|]. intros cached hwTarget.
  apply declared_branch_type_checker_complete; [exact declared|]. intro declaration.
  pose proof (sourceExt := sq3 (fun c g w =>
    context_conversion_extension wfΣ c g w) contexts hwΓ'
    (map_squash typing_wf_local sorted)).
  pose proof (sortedΓ' := sq3 (fun e c s =>
    context_conversion_typing (wfΣ := wfΣ) e.2 e.1 s) sourceExt sourceExt sorted).
  eapply (certify_reconstructed_case_branch_type wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel reads); try eassumption;
    try exact compared; try exact hwPredicate; try exact sortedΓ'.
Qed.
End UniformDeclarationBranchRecovery.

Section UniformCaseRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (reads : SortReaderComplete (sq wfΣ) (sq hInj) normalize head_fuel)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search :=
  (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel guards).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).
Local Abbreviation uniform_args :=
  (uniform_argument_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).

(** The fuel bound is uniform across convertible ambient contexts and the
    annotations produced by recursive recovery. The resulting case expression
    is compared at the source result type. *)
Theorem uniform_reconstruction_Case Γ (hwΓ : ∥ wf_local Σ Γ ∥) ci rawp p rawc c inputs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (raw_instance : rawp.(Ast.puinst) = p.(puinst))
    (raw_names : rawp.(Ast.pcontext) = map decl_name p.(pcontext))
    (constructors : map input_constructor inputs = id.(ind_ctors))
    (constraints : case_annotation_constraints (Σ := Σ) ci p p.(psort) md id p.(pindices))
    (parameters : ∥ ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (hret : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)) ∥)
    (hc : ∥ typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (side : ∥ case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
      md id p.(pindices) (case_predicate_context ci.(ci_ind) md id p) ∥)
    (branches : ∥ case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) (map input_reference_branch inputs) ∥)
    (parameter_complete : uniform_args Γ rawp.(Ast.pparams) p.(pparams))
    (return_complete : uniform (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      rawp.(Ast.preturn) p.(preturn) (tSort p.(psort)))
    (scrutinee_complete : uniform Γ rawc c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (branch_complete : Alli (uniform_case_branch_input wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel guards Γ ci md id p) 0 inputs) :
  uniform Γ (Ast.tCase ci rawp rawc (map input_raw_branch inputs))
    (tCase ci p c (map input_reference_branch inputs))
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c).
Proof.
  destruct rawp as [raw_u raw_params raw_context raw_return].
  cbn in raw_instance, raw_names |- *. subst raw_u raw_context.
  pose proof constraints as shapes.
  destruct shapes as [npars shape instance cached elimination relevance finite eta indices sort].
  destruct parameter_complete as [parameter_bound parameter_ready].
  destruct return_complete as [return_bound return_ready].
  destruct scrutinee_complete as [scrutinee_bound scrutinee_ready].
  destruct (recover_uniform_declared_branches wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel reads guards
    Γ hwΓ ci md id p inputs 0 shape instance cached hret branch_complete) as [branch_bound branch_ready].
  exists (S (Nat.max parameter_bound (Nat.max return_bound (Nat.max scrutinee_bound branch_bound)))).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  (* every transport along a recovered context conversion is a proposition *)
  pose proof (hcΓ' := sq3 (fun c0 g h =>
    context_conversion_typing (wfΣ := wfΣ) c0 g h) contexts hwΓ' hc).
  pose proof (predicateExt := sq3 (fun c0 g w =>
    context_conversion_extension wfΣ c0 g w) contexts hwΓ'
    (map_squash typing_wf_local hret)).
  pose proof (hwPredicateΓ' := map_squash (fun e => e.1) predicateExt).
  pose proof (predicateContexts := map_squash (fun e => e.2) predicateExt).
  pose proof (hretΓ' := sq3 (fun c0 g h =>
    context_conversion_typing (wfΣ := wfΣ) c0 g h) predicateContexts hwPredicateΓ' hret).
  pose proof (parametersΓ' := sq3 (fun i c0 g =>
    ctx_inst_cumul_ctx (wfΣ := wfΣ) i (conv_ctx_cumul_ctx c0) g) parameters contexts hwΓ').
  pose proof (fullArgumentsΓ' := sq3 (fun i c0 g =>
    ctx_inst_cumul_ctx (wfΣ := wfΣ) i (conv_ctx_cumul_ctx c0) g)
    (map_squash side_arguments side) contexts hwΓ').
  destruct (scrutinee_ready fuel ltac:(lia) Γ' contexts hwΓ') as [scrutinee [scrutinee_found scrutinees]].
  pose proof declared as lookup.
  unshelve eapply declared_inductive_to_gen in lookup; tea.
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ ci.(ci_ind) = Some (md, id)) in lookup.
  unfold inference_agreement. cbn [infer_template]. unfold infer_case.
  eapply from_some_complete; [exact lookup|]. intro lookup_certificate.
  rw scrutinee_found.
  destruct scrutinee as [c' [I hpf]].
  destruct (exposure_of_reader (sq wfΣ) (sq hInj) normalize reads Γ' I
    (is_type_of_typing (sq wfΣ) (map_squash fst hpf))) as [[head exposed] head_found].
  pose proof (head_agreement := reconstructed_inductive_head wfΣ hInj normalize head_fuel
    (existT _ c' (existT _ I hpf)) scrutinees head exposed head_found).
  cbn in head_found. rw head_found.
  (* the exposed head is data: the certificates only name its inductive *)
  assert (headShape : match head with tInd _ _ _ => true | _ => false end = true).
  { destruct head_agreement as [[u1 [args1 [md0 [id0 [same rest]]]]]].
    rw same. reflexivity. }
  destruct head as [n0|i0|ev l0|s0|na0 sA0 sB0 A0 B0|na0 sA0 sB0 A0 B0 t0
    |na0 sB0 b0 B0 t0 T0|na0 sA0 sB0 A0 B0 f0 a0|k0 ui0|ind0 u0 args0
    |ind0 n0 ui0 args0|ci0 p0 c0 brs0|p0 ui0 params0 s0 c0|mfix0 idx0
    |mfix0 idx0|prim0];
    try discriminate headShape.
  assert (facts : (ind0 = ci.(ci_ind)) /\
    consistent_instance_ext Σ md.(ind_universes) p.(puinst) /\
    consistent_instance_ext Σ md.(ind_universes) u0 /\
    cmp_universe_instance (compare_universe Σ Conv) p.(puinst) u0 /\
    ∥ cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ' (p.(pparams) ++ p.(pindices)) args0
      (List.rev (ind_telescope md id p.(puinst))) ∥).
  { destruct head_agreement
      as [[u1 [args1 [md0' [id0' [same [declared0 [cu0 [cu0' [instances arguments]]]]]]]]]].
    injection same as e1 e2 e3. subst u1 args1.
    assert (declarations : md0' = md /\ id0' = id).
    { exact (declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
    destruct declarations as [-> ->].
    split; [exact e1|]. split; [exact cu0|]. split; [exact cu0'|].
    split; [exact instances|exact (sq arguments)]. }
  destruct facts as [same_ind [sourceInstance [exposedInstance [instances exposedArguments]]]].
  subst ind0. cbn -[Classes.eq_dec check_metadata_inferred].
  destruct (Classes.eq_dec ci.(ci_ind) ci.(ci_ind)) as [same|different]; [|contradiction].
  assert (identity : same = eq_refl) by (apply UIP_dec; exact Classes.eq_dec).
  subst same. cbn -[instance_dec walk_arguments certify_predicate_context check_metadata_inferred].
  (* the inductive's parameter telescope is read off the squashed walk *)
  match goal with
  | |- context [argument_certificates _ ?cert] =>
    destruct (argument_certificates_complete wfΣ cert) as [parameterCertificates reading]
  end.
  rw reading.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) p.(puinst)) as [valid|invalid]; [|contradiction].
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ ?tel ?hwTel _] =>
    destruct (walk_converted_arguments_complete wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      reads (search fuel) parametersΓ' (parameter_ready fuel ltac:(lia) Γ' contexts)
      #|tel| ltac:(reflexivity)
      hwΓ' hwTel) as [params_result [params_found params_compared]]
  end.
  rw List.length_rev in params_found.
  rw params_found. destruct params_result as [params hparams].
  cbn -[check_metadata_inferred] in params_compared |- *.
  pose proof (typedParams := map_squash fst hparams).
  assert (typedComparison : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params
    (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥).
  { pose proof (cmp := params_compared). destruct cmp as [compared0]. apply sq.
    eapply cumul_ctx_inst_impl; [exact compared0|]. intros a a' A conversion.
    exact (conversion, cumul_typing wfΣ _ Conv _ _ _ conversion). }
  pose proof (restored := recover_context_cache eq_refl cached).
  rw restored.
  match goal with
  | |- context [match ?test with left _ => _ | right _ => _ end] =>
    destruct test as [names|invalid]; [|contradiction]
  end.
  destruct (context_names_dec p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    as [cache|invalid]; [|contradiction].
  assert (canonicalPredicate : ∥ wf_local Σ
    (Γ' ,,, inst_case_context p.(pparams) p.(puinst) (ind_predicate_context ci.(ci_ind) md id)) ∥).
  { pose proof (named := hwPredicateΓ'). destruct named as [named0]. apply sq.
    eapply wf_local_alpha_app; [apply inst_case_context_alpha; exact cached|].
    rw (case_predicate_context_eq cached) in named0. exact named0. }
  match goal with
  | |- context [certify_predicate_context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?hd ?hu ?pars ?cache0] =>
    destruct (certify_reconstructed_predicate_context wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      reads Γ' hwΓ' ci.(ci_ind) md id p.(puinst) p.(pparams) params p.(pcontext)
      hd hu pars typedComparison cache0 canonicalPredicate) as [hwNewPredicate predicate_found]
  end.
  rw predicate_found.
  pose (paramPredicate := {| puinst := p.(puinst); pparams := params; pcontext := p.(pcontext);
    preturn := p.(preturn); psort := p.(psort); pindices := p.(pindices) |}).
  assert (newNamed : ∥ wf_local Σ (Γ' ,,, inst_case_predicate_context paramPredicate) ∥).
  { pose proof (rec := hwNewPredicate). destruct rec as [recovered]. apply sq.
    change (wf_local Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id paramPredicate)) in recovered.
    now rw (case_predicate_context_eq (p := paramPredicate) cache) in recovered. }
  assert (parameterContexts : ∥ conv_ctx Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ' ,,, case_predicate_context ci.(ci_ind) md id paramPredicate) ∥).
  { pose proof (g := hwΓ'). destruct g as [hwΓ'0].
    pose proof (old := hwPredicateΓ'). destruct old as [oldNamed].
    pose proof (new := newNamed). destruct new as [newNamed0].
    pose proof (cmp := typedComparison). destruct cmp as [typedComparison0].
    rw (case_predicate_context_eq cached) in oldNamed. apply sq.
    rw (case_predicate_context_eq cached) (case_predicate_context_eq (p := paramPredicate) cache).
    exact (predicate_context_conversion_from_parameters wfΣ hwΓ'0 declared valid cache
      typedComparison0 oldNamed newNamed0). }
  assert (newToSource : ∥ conv_ctx Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id paramPredicate)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p) ∥).
  { pose proof (new := hwNewPredicate). destruct new as [hwNew].
    pose proof (old := hwPredicateΓ'). destruct old as [hwOld].
    pose proof (par := parameterContexts). destruct par as [parameterContexts0].
    pose proof (pre := predicateContexts). destruct pre as [predicateContexts0]. apply sq.
    exact (conv_ctx_trans (wfΣ := wfΣ) hwNew hwOld
      (conv_ctx_sym (wfΣ := wfΣ) hwOld hwNew parameterContexts0) predicateContexts0). }
  destruct (return_ready fuel ltac:(lia) _ newToSource hwNewPredicate)
    as [inferredret [return_found return_compared]].
  rw return_found.
  destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel reads
    inferredret return_compared)) as [[ret [ps hsorted]] [return_sorted [returnsAtNew sorts]]].
  rw return_sorted. cbn -[check_metadata_inferred] in returnsAtNew, sorts |- *.
  pose proof (typedReturn := map_squash fst hsorted).
  pose (p' := {| puinst := p.(puinst); pparams := params; pcontext := p.(pcontext);
    preturn := ret; psort := ps; pindices := List.skipn ci.(ci_npar) args0 |}).
  assert (count : #|params| = #|p.(pparams)|).
  { pose proof (cmp := typedComparison). destruct cmp as [typedComparison0].
    exact (eq_sym (All2_length (cumul_ctx_inst_All2 typedComparison0))). }
  destruct (check_case_shape_complete (reconstructed_case_constraints (ret' := ret) (indices' := List.skipn ci.(ci_npar) args0) constraints count sorts))
    as [newShape shape_found].
  rw shape_found.
  pose proof (returnsAtOld := sq3 (fun c0 g r =>
    context_conversion_cumulSpec0 (wfΣ := wfΣ) c0 g r) parameterContexts hwPredicateΓ' returnsAtNew).
  assert (sourceCount : #|p.(pparams)| = ci.(ci_npar)).
  { destruct shape as [length _]. now rw -npars. }
  (* the full argument list is read off the checker's own certificates *)
  match goal with
  | |- context [argument_certificates _ ?cert] =>
    destruct (argument_certificates_complete wfΣ cert) as [argumentCertificates argumentReading]
  end.
  rw argumentReading.
  assert (knownArguments : ∥ All (fun a => ∑ A, typing Σ Γ' a A)
    (params ++ List.skipn ci.(ci_npar) args0) ∥).
  { apply All_sq. apply All_app_inv.
    - eapply All_impl; [exact argumentCertificates|].
      intros a h. exact (map_squash (fun t => existT _ h.π1 t) h.π2).
    - eapply All_impl; [exact (All_skipn (n := ci.(ci_npar)) parameterCertificates)|].
      intros a h. exact (map_squash (fun t => existT _ h.π1 t) h.π2). }
  assert (mixed : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' (p.(pparams) ++ p.(pindices))
    (params ++ List.skipn ci.(ci_npar) args0) (List.rev (ind_telescope md id p.(puinst))) ∥).
  { pose proof (full := fullArgumentsΓ'). destruct full as [fullArgs].
    pose proof (cmp := typedComparison). destruct cmp as [typedComparison0].
    pose proof (exp := exposedArguments). destruct exp as [exposedArgs].
    pose proof (kn := knownArguments). destruct kn as [known0]. apply sq.
    exact (reconstructed_case_argument_walk wfΣ sourceCount fullArgs typedComparison0
      exposedArgs known0). }
  assert (rightWalk : ∥ ctx_inst (typing Σ) Γ' (params ++ List.skipn ci.(ci_npar) args0)
    (List.rev (ind_telescope md id p.(puinst))) ∥).
  { pose proof (g := hwΓ'). destruct g as [hwΓ'0].
    pose proof (mx := mixed). destruct mx as [mixed0]. apply sq.
    exact (cumul_ctx_inst_subslet (wfΣ := wfΣ)
      (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ'0 declared instance).1 mixed0).1. }
  match goal with
  | |- context [check_argument_certificates _ _ _ _ _ _ _ _ _ _ ?tel ?hwTel ?args ?known] =>
    destruct (answers (check_argument_certificates_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads Γ' hwΓ' tel args rightWalk #|tel| ltac:(reflexivity)
      hwTel known)) as [checkedArgs args_found]
  end.
  rw List.length_rev in args_found. rw args_found.
  assert (sameInstance : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p.(puinst))
    by (apply cmp_universe_instance_refl; intro z; reflexivity).
  assert (newScrutinee : ∥ typing Σ Γ' c'
    (tInd ci.(ci_ind) p.(puinst) (params ++ List.skipn ci.(ci_npar) args0)) ∥).
  { pose proof (g := hwΓ'). destruct g as [hwΓ'0].
    pose proof (mx := mixed). destruct mx as [mixed0].
    pose proof (rwk := rightWalk). destruct rwk as [rightWalk0].
    pose proof (sc := scrutinees). destruct sc as [scrutinees0]. apply sq.
    assert (headComparison : cumulSpec0 typing Σ Γ' Conv
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
      (tInd ci.(ci_ind) p.(puinst) (params ++ List.skipn ci.(ci_npar) args0))
      (tSort id.(ind_sort)@[p.(puinst)])).
    { eapply cumul_Ind; tea. eapply cumul_ctx_inst_impl; [exact mixed0|].
      intros a a' A [comparison typed]. exact comparison. }
    eapply type_Cumul; [exact (cumul_typing wfΣ _ Conv _ _ _ scrutinees0).2| |exact headComparison].
    eapply type_Ind; tea. }
  match goal with
  | |- context [check_metadata_inferred _ _ _ _ _ _ _ ?expected ?inferred] =>
    destruct inferred as [Ic hIc];
    destruct (answers (check_metadata_inferred_complete wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel reads expected Ic hIc newScrutinee)) as [checkedc scrutinee_checked]
  end.
  rw scrutinee_checked.
  pose proof (branch_ready fuel ltac:(lia) Γ' contexts hwΓ' params ret ps
    (List.skipn ci.(ci_npar) args0) (map_squash fst hparams) typedComparison) as readyBranches.
  cbn zeta in readyBranches.
  specialize (readyBranches valid (map_squash fst hsorted) returnsAtOld).
  specialize (readyBranches id.(ind_ctors) constructors).
  match goal with
  | |- context [recover_typed_branches _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?certificates _] =>
    destruct (readyBranches certificates)
      as [branches_result [branches_found branches_compared]]
  end.
  rw branches_found.
  destruct branches_result as [brs hbrs]. cbn in branches_compared |- *.
  assert (wfRecovered : ∥ wf_branches id brs ∥).
  { pose proof (brs0 := branches). destruct brs0 as [[oldBranches oldTyped]]. apply sq.
    unfold wf_branches in *. rw -constructors in oldBranches |- *.
    clear -oldBranches branches_compared.
    induction branches_compared as [n|n input out ins outs [same body] compared ih].
    - constructor.
    - inversion oldBranches; subst. constructor.
      + unfold wf_branch. now rw same.
      + apply ih. assumption. }
  destruct (decide_reflected (wf_branchesP id brs)) as [wfBrs|invalid];
    [|exfalso; pose proof (w := wfRecovered); destruct w as [w0]; contradiction].
  eexists. split; [reflexivity|].
  (* the recovered branch bodies are typed through squashed conversions *)
  assert (sourceBodies : ∥ Alli (fun n input =>
    declared_constructor Σ (ci.(ci_ind), n) md id input.(input_constructor) *
    (eq_context_upto_names input.(input_reference_branch).(bcontext)
      (cstr_branch_context ci.(ci_ind) md input.(input_constructor)) *
     typing Σ (Γ' ,,, (case_branch_type ci.(ci_ind) md id p input.(input_reference_branch)
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n input.(input_constructor)).1)
       input.(input_reference_branch).(bbody)
       (case_branch_type ci.(ci_ind) md id p input.(input_reference_branch)
         (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n input.(input_constructor)).2)) 0 inputs ∥).
  { apply alli_sq. eapply Alli_impl; [exact branch_complete|].
    intros n input [[ctor [branchNames branchCache]] [sorted [bound complete]]].
    pose proof (sourceExt := sq3 (fun c0 g w =>
      context_conversion_extension wfΣ c0 g w) contexts hwΓ'
      (map_squash typing_wf_local sorted)).
    pose proof (hwBody := map_squash (fun e => e.1) sourceExt).
    pose proof (bodyContexts := map_squash (fun e => e.2) sourceExt).
    destruct (complete bound ltac:(lia) _ bodyContexts hwBody) as [result [found compared]].
    exact (map_squash (fun h => (ctor, (branchCache,
      (cumul_typing wfΣ _ Conv _ _ _ h).1))) compared). }
  pose proof (g := hwΓ'). destruct g as [hwΓ'0].
  pose proof (cx := contexts). destruct cx as [contexts0].
  pose proof (pa := parametersΓ'). destruct pa as [parametersΓ'0].
  pose proof (tp := typedParams). destruct tp as [typedParams0].
  pose proof (mx := mixed). destruct mx as [mixed0].
  pose proof (rw0 := rightWalk). destruct rw0 as [rightWalk0].
  pose proof (hc0 := hcΓ'). destruct hc0 as [hcΓ'0].
  pose proof (hr := hretΓ'). destruct hr as [hretΓ'0].
  pose proof (tr := typedReturn). destruct tr as [typedReturn0].
  pose proof (ns := newScrutinee). destruct ns as [newScrutinee0].
  pose proof (ro := returnsAtOld). destruct ro as [returnsAtOld0].
  pose proof (sc := scrutinees). destruct sc as [scrutinees0].
  pose proof (sb := sourceBodies). destruct sb as [sourceBodies0].
  pose proof (hn := hwNewPredicate). destruct hn as [hwNewPredicate0].
  pose proof (hb := hbrs). destruct hb as [[adaptations conditions]].
  pose proof (sd := side). destruct sd as [side0].
  pose proof (bt := branches). destruct bt as [branches0].
  destruct (reconstructed_recovered_branch_comparisons wfΣ Γ' ci.(ci_ind) md id p p'
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') inputs 0 brs
    hwΓ'0 instance valid sameInstance parametersΓ'0 typedParams0 mixed0 sourceBodies0
    branches_compared) as [types bodies].
  pose proof (bd := bodies). destruct bd as [bodyComparisons].
  assert (newSide : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci p' ps md id
    p'.(pindices) (case_predicate_context ci.(ci_ind) md id p')).
  { destruct newShape. constructor; assumption. }
  assert (newBranches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci p' ps md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs).
  { constructor; assumption. }
  pose proof (oldSide := csc_cumul_ctx (wfΣ := wfΣ) side0 (conv_ctx_cumul_ctx contexts0) hwΓ'0).
  pose proof (oldBranches := cbt_cumul_ctx (wfΣ := wfΣ) branches0 (conv_ctx_cumul_ctx contexts0) hwΓ'0).
  apply sq.
  exact (reconstructed_case_conversion wfΣ hInj hNorm Γ' ci p p' c c' _ brs md id p.(psort) ps types
    declared hretΓ'0 oldSide oldBranches hcΓ'0 typedReturn0 newSide newBranches newScrutinee0
    sameInstance mixed0 returnsAtOld0 scrutinees0 bodyComparisons).
Qed.
End UniformCaseRecovery.

(** Cases, projections and global heads may occur recursively in binders, casts,
    application spines, predicates, scrutinees and branch bodies. Recursive
    definitions are outside this fragment. *)
Fixpoint case_fragment (raw : Ast.term) : bool :=
  match raw with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _ => true
  | Ast.tCast t _ A => case_fragment t && case_fragment A
  | Ast.tProd _ A B | Ast.tLambda _ A B => case_fragment A && case_fragment B
  | Ast.tLetIn _ value A body => case_fragment value && case_fragment A && case_fragment body
  | Ast.tApp head args => case_fragment head && List.forallb case_fragment args
  | Ast.tProj _ c => case_fragment c
  | Ast.tCase _ p c brs =>
      List.forallb case_fragment p.(Ast.pparams) && case_fragment p.(Ast.preturn) &&
      case_fragment c && List.forallb (fun br => case_fragment br.(Ast.bbody)) brs
  | _ => false
  end.

Lemma case_application_inputs rawf rawa :
  case_fragment (Ast.mkApps rawf [rawa]) = true ->
  case_fragment rawf = true /\ case_fragment rawa = true.
Proof.
  destruct rawf; cbn [Ast.mkApps case_fragment]; rw ?List.forallb_app;
    cbn; repeat rw andb_true_iff; intuition congruence.
Qed.

Section CaseFragment.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (reads : SortReaderComplete (sq wfΣ) (sq hInj) normalize head_fuel)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).
Local Abbreviation uniform_args :=
  (uniform_argument_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).

Definition case_fragment_reconstruction (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ raw t A | ej_check Γ raw t A =>
      case_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t A
  | ej_sort Γ raw t s =>
      case_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t (tSort s)
  | ej_product Γ raw t na sA sB A B =>
      case_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t (tProd na sA sB A B)
  | ej_inductive Γ raw t ind u args =>
      case_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t (tInd ind u args)
  | ej_arguments Γ raws args Δ =>
      List.forallb case_fragment raws = true -> ∥ wf_local Σ Γ ∥ -> uniform_args Γ raws args
  | ej_branches Γ ci p ps md id ptm n cds raws brs =>
      List.forallb (fun br => case_fragment br.(Ast.bbody)) raws = true ->
      ∥ wf_local Σ Γ ∥ -> ps = p.(psort) ->
      ptm = case_motive (case_predicate_context ci.(ci_ind) md id p) p ->
      Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd) n cds ->
      {inputs & (map input_constructor inputs = cds) *
        ((map input_raw_branch inputs = raws) *
         ((map input_reference_branch inputs = brs) *
          Alli (uniform_case_branch_input wfΣ hInj hNorm hComparison normalize conversion_budget
            head_fuel guards Γ ci md id p) n inputs))}
  | _ => unit
  end.

(** Mutual induction on annotation recovery supplies the uniform hypotheses
    for both the outer case step and its branch walk. *)
Theorem annotation_case_fragment_complete {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget j) :
  case_fragment_reconstruction j.
Proof.
  induction derivation; cbn [case_fragment_reconstruction case_fragment] in *;
    try exact tt; try (intros fragment hw; discriminate fragment).
  - intros fragment hw. now apply uniform_reconstruction_Rel.
  - intros fragment hw. now apply uniform_reconstruction_Sort.
  - intros fragment hw. apply andb_true_iff in fragment as [domain_fragment codomain_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (hw_body := cons_abs_sq (sq wfΣ) hw hA e).
    refine (uniform_reconstruction_Prod wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel reads guards e _ _);
      [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. apply andb_true_iff in fragment as [domain_fragment body_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (hw_body := cons_abs_sq (sq wfΣ) hw hA e).
    refine (uniform_reconstruction_Lambda wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel reads guards e
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation3 hw_body) _ _);
      [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. apply andb_true_iff in fragment as [head_fragment body_fragment].
    apply andb_true_iff in head_fragment as [value_fragment domain_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (hvalue := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation2 hw).
    pose proof (hw_body := cons_def_sq (sq wfΣ) hw hA e hvalue).
    refine (uniform_reconstruction_LetIn wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel reads guards e
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation4 hw_body) _ _ _);
      [now apply IHderivation1|now apply IHderivation2|now apply IHderivation3].
  - intros fragment hw. destruct (case_application_inputs rawf rawa fragment)
      as [head_fragment argument_fragment].
    pose proof (typed_head := map_squash (fun q => q.1.1)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation1 hw)).
    refine (uniform_reconstruction_general_App wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards hw
      (annotation_application_shape wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation1)
      (annotation_function_head wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation1 na sA sB A B typed_head hw) _ _);
      [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. apply andb_true_iff in fragment as [term_fragment type_fragment].
    refine (uniform_reconstruction_Cast wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel reads guards _ _);
      [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. now apply uniform_reconstruction_Const.
  - intros fragment hw.
    refine (uniform_reconstruction_Ind wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel reads guards d c
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation hw)
      _).
    apply IHderivation; [|exact hw]. destruct rawargs; cbn in fragment |- *; exact fragment.
  - intros fragment hw.
    refine (uniform_reconstruction_Construct wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards d c
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation hw)
      _).
    apply IHderivation; [|exact hw]. destruct rawargs; cbn in fragment |- *; exact fragment.
  - intros fragment hw.
    pose proof (scrutineeTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (projectionType := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation3 hw).
    eapply (uniform_reconstruction_Proj wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel reads guards); try eassumption.
    now apply IHderivation1.
  - intros fragment hw.
    exact (annotation_inductive_eta_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards d c derivation1 derivation2 derivation3 hw).
  - intros fragment hw.
    exact (annotation_constructor_eta_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards d c derivation1 derivation2 derivation3 hw).
  - intros fragment hw.
    apply andb_true_iff in fragment as [predicate_scrutinee_fragment branch_fragment].
    apply andb_true_iff in predicate_scrutinee_fragment as [predicate_fragment scrutinee_fragment].
    apply andb_true_iff in predicate_fragment as [parameter_fragment return_fragment].
    pose proof (parameterTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (predicateWf := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation2 hw).
    pose proof (returnTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation3 predicateWf).
    pose proof (scrutineeTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation4 hw).
    pose proof (argumentTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation5 hw).
    pose proof (branchTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation6 hw).
    match goal with constraints : case_annotation_constraints _ _ _ _ _ _ |- _ =>
      pose proof (indices_equal := recovery_case_indices _ _ _ _ _ _ constraints);
      pose proof (sort_equal := recovery_case_sort _ _ _ _ _ _ constraints)
    end.
    subst indices ps.
    assert (constructors : Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd) 0 id.(ind_ctors)).
    { apply forall_nth_error_Alli. intros i cd lookup. split; [exact d|exact lookup]. }
    destruct (IHderivation6 branch_fragment hw eq_refl eq_refl constructors)
      as [inputs [ctor_list [raw_list [reference_list branch_complete]]]].
    rw -raw_list -reference_list.
    rw -reference_list in branchTyping.
    match goal with branchesWf : wf_branches id brs |- _ => rw -reference_list in branchesWf end.
    eapply (uniform_reconstruction_Case wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel reads guards); try eassumption.
    + (* the side conditions are recovered propositionally *)
      pose proof (pw := predicateWf). destruct pw as [predicateWf0].
      pose proof (at0 := argumentTyping). destruct at0 as [argumentTyping0].
      apply sq.
      match goal with constraints : case_annotation_constraints _ _ _ _ _ _ |- _ =>
        pose proof (shapes := constraints); destruct shapes; constructor; assumption
      end.
    + pose proof (bt := branchTyping). destruct bt as [branchTyping0].
      apply sq. constructor; assumption.
    + now apply IHderivation1.
    + now apply IHderivation3.
    + now apply IHderivation4.
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    exact (transport_reduced_type (sq wfΣ) (sq hInj)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation hw) (sq w)).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    exact (transport_reduced_type (sq wfΣ) (sq hInj)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation hw) (sq w)).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    exact (transport_reduced_type (sq wfΣ) (sq hInj)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation hw) (sq w)).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    pose proof (rec := annotation_recovery wfΣ hInj hNorm hComparison normalize
      conversion_budget derivation hw).
    destruct rec as [rec0].
    pose proof (conv := (isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      conversion_budget normalize (sq hinferred) (sq hexpected)
      (TemplateBidirectional.sort_sorting wfΣ hinferred)).1 e).
    destruct conv as [conv0]. apply sq.
    eapply type_Cumul; [exact rec0|exact hexpected|exact conv0].
  - intros supported hw. exists 0. intros fuel enough Γ' contexts. constructor.
  - intros supported hw. cbn in supported. apply andb_true_iff in supported as [head_supported tail_supported].
    destruct (IHderivation1 head_supported hw) as [head_bound head_complete].
    destruct (IHderivation2 tail_supported hw) as [tail_bound tail_complete].
    exists (Nat.max head_bound tail_bound). intros fuel enough Γ' contexts.
    constructor.
    + intro hwΓ'. destruct (head_complete fuel ltac:(lia) Γ' contexts hwΓ')
        as [result [found compared]].
      exists result. split; [exact found|].
      pose proof (cmp := compared). destruct cmp as [cmp0]. apply sq. now exists A.
    + exact (tail_complete fuel ltac:(lia) Γ' contexts).
  - intros supported hw. exact (IHderivation supported hw).
  - intros supported hw ps_equal motive_equal ctors. exists []. repeat split; constructor.
  - intros supported hw ps_equal motive_equal ctors.
    cbn in supported. apply andb_true_iff in supported as [body_supported tail_supported].
    depelim ctors.
    destruct (IHderivation4 tail_supported hw ps_equal motive_equal ctors)
      as [inputs [ctor_list [raw_list [reference_list branch_complete]]]].
    exists ({| input_constructor := cd; input_raw_branch := rb; input_reference_branch := br |} :: inputs).
    cbn. repeat split; try congruence.
    constructor; [|exact branch_complete].
    split.
    + split; [assumption|]. split; assumption.
    + pose proof (branchWf := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
      split.
      * subst ps ptm. exact (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation3 branchWf).
      * subst ptm. now apply IHderivation2.
Qed.

Theorem infer_case_fragment_complete {Γ raw t A}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw t A)) (supported : case_fragment raw = true) (hwΓ : ∥ wf_local Σ Γ ∥) :
  eventually (fun fuel =>
    {result & (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel Γ hwΓ raw = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (annotation_case_fragment_complete derivation supported hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  exact (complete fuel enough Γ (map_squash (fun h => cumul_ctx_pb_refl h) hwΓ) hwΓ).
Qed.

Theorem check_case_fragment_complete {Γ raw t A s}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_check Γ raw t A)) (supported : case_fragment raw = true)
    (hwΓ : ∥ wf_local Σ Γ ∥) (expected : ∥ typing Σ Γ A (tSort s) ∥) :
  eventually (fun fuel =>
    {result & (check_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel hwΓ raw expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (annotation_case_fragment_complete derivation supported hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough Γ (map_squash (fun h => cumul_ctx_pb_refl h) hwΓ) hwΓ)
    as [inferred [found agreement]].
  destruct (answered (check_reconstructed_term wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel reads expected inferred agreement))
    as [result [checked subjects]].
  exists result. split; [|exact subjects]. unfold check_template. now rw found.
Qed.
End CaseFragment.

