(* Distributed under the terms of the MIT license. *)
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

Section UniformBranchRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** The recursive bound is uniform over both converted ambient contexts and
    reconstructed predicates. The expected-type transport is derived from
    declaration typing and the return comparison. *)
Theorem uniform_reconstructed_branch_body {Γ ci md id p i cd br raw}
    (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort))) :
  let ptm := case_motive (case_predicate_context ci.(ci_ind) md id p) p in
  let source := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  typing Σ (Γ ,,, source.1) source.2 (tSort p.(psort)) ->
  uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
    (Γ ,,, source.1) raw br.(bbody) source.2 ->
  eventually (fun fuel => forall Γ' (contexts : conv_ctx Σ Γ' Γ) (hwΓ' : wf_local Σ Γ')
    params' ret' ps'
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params)))),
    let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
      preturn := ret'; psort := ps'; pindices := p.(pindices) |} in
    let target := case_branch_type ci.(ci_ind) md id p' br
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i cd in
    typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps') ->
    cumulSpec0 typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) ret' (tSort p.(psort)) ->
    forall hwTarget,
    {result & (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
      fuel (Γ' ,,, target.1) hwTarget raw = Some result) *
      cumulSpec0 typing Σ (Γ' ,,, target.1) Conv br.(bbody) result.π1 target.2}).
Proof.
  intros ptm source sorted [bound complete].
  exists bound. intros fuel enough Γ' contexts hwΓ' params' ret' ps' parameters p' target hret' returns hwTarget.
  destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local hret))
    as [hwPredicate predicateContexts].
  pose proof (hretΓ' := context_conversion_typing (wfΣ := wfΣ) predicateContexts hwPredicate hret).
  destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local sorted))
    as [hwSource sourceContexts].
  pose proof (sortedΓ' := context_conversion_typing (wfΣ := wfΣ) sourceContexts hwSource sorted).
  pose proof (oldConstructor := canonical_branch_constructor_from_sorted_branch wfΣ hwΓ' declared shape
    instance (cumul_ctx_inst_left parameters) cache cached hwPredicate sortedΓ').
  cbn zeta in oldConstructor. rw (case_branch_context_eq cached) in oldConstructor.
  destruct (reconstructed_branch_constructor wfΣ hwΓ' declared instance cached parameters oldConstructor)
    as [[newConstructor constructorComparison] [branchContexts heads]].
  assert (branchContexts' : conv_ctx Σ (Γ' ,,, source.1) (Γ' ,,, target.1)).
  { unfold source, target. rw !case_branch_type_fst
      (case_branch_context_eq (p := p) cached) (case_branch_context_eq (p := p') cached).
    exact branchContexts. }
  assert (targetContexts : conv_ctx Σ (Γ' ,,, target.1) (Γ ,,, source.1)).
  { eapply conv_ctx_trans; [exact hwTarget|exact hwSource| |exact sourceContexts].
    apply conv_ctx_sym; [exact hwSource|exact hwTarget|exact branchContexts']. }
  destruct (complete fuel enough (Γ' ,,, target.1) targetContexts hwTarget)
    as [result [found compared]].
  exists result. split; [exact found|].
  pose proof (types := reconstructed_branch_type_conversion wfΣ hInj hNorm hwΓ' declared shape instance
    cache cached parameters hretΓ' returns hret' sortedΓ').
  eapply cumul_Cumul; [exact compared|exact (cumul_typing wfΣ _ Conv _ _ _ types).2|exact types].
Qed.
End UniformBranchRecovery.

Section DeclarationBranchRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall (fuel : nat) Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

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
        cumulSpec0 typing Σ (Γ ,,, target.1) Conv br.(bbody) result.π1 target.2})).

(** This is the branch walk used by case recovery. Its sorting callback is
    the declaration certificate builder, and its uniform bound depends only
    on the recursive branch body bounds. *)
Theorem recover_declared_branches_eventual Γ (hwΓ : wf_local Σ Γ) ci md id p
    reference_params reference_sort ptm inputs i
    (shape : wf_predicate md id p)
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (compared : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ reference_params p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (returns : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort))) :
  let reference := {| puinst := p.(puinst); pparams := reference_params;
    pcontext := p.(pcontext); preturn := p.(preturn); psort := reference_sort; pindices := p.(pindices) |} in
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id reference) ->
  Alli (declaration_branch_input Γ ci md id p reference ptm) i inputs ->
  eventually (fun fuel => forall context_certificates,
    {result & (recover_typed_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        (infer fuel) Γ hwΓ ci md id p (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i
        (map input_constructor inputs) (map input_raw_branch inputs) context_certificates
        (declared_branch_type_checker wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
          Γ hwΓ ci.(ci_ind) md id p parameters instance returns) = Some result) *
      All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci.(ci_ind) md id p
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) i inputs result.π1}).
Proof.
  intros reference hwReference source.
  pose (sorter := declared_branch_type_checker wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    Γ hwΓ ci.(ci_ind) md id p parameters instance returns).
  assert (ready : Alli (fun n input => eventually (fun fuel =>
    certified_branch_inference_ready (Σ := Σ) (infer fuel) Γ ci md id p
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) sorter n input)) i inputs).
  { eapply Alli_impl; [exact source|]. intros n input [[declared names] [sorted [bound bodies]]].
    exists bound. intros fuel enough. split; [|exact (bodies fuel enough)].
    split; [exact names|]. intros cached hwΔ.
    unfold sorter. apply declared_branch_type_checker_complete; [exact declared|].
    intro declaration.
    eapply certify_reconstructed_case_branch_type; eassumption. }
  destruct (eventually_alli _ _ _ ready) as [bound complete].
  exists bound. intros fuel enough context_certificates.
  exact (recover_certified_branches_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (infer fuel) Γ ci md id p (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
    inputs i sorter (complete fuel enough) context_certificates hwΓ).
Qed.
End DeclarationBranchRecovery.

Section UniformDeclarationBranchRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition reconstructed_branch_body_ready Γ ci md id p i input fuel : Type :=
  forall Γ' (contexts : conv_ctx Σ Γ' Γ) (hwΓ' : wf_local Σ Γ') params' ret' ps'
    (compared : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params)))),
  let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
    preturn := ret'; psort := ps'; pindices := p.(pindices) |} in
  let target := case_branch_type ci.(ci_ind) md id p' input.(input_reference_branch)
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i input.(input_constructor) in
  typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps') ->
  cumulSpec0 typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
    Conv p.(preturn) ret' (tSort p.(psort)) ->
  forall hwTarget,
  {result & (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
    fuel (Γ' ,,, target.1) hwTarget input.(input_raw_branch).(Ast.bbody) = Some result) *
    cumulSpec0 typing Σ (Γ' ,,, target.1) Conv input.(input_reference_branch).(bbody) result.π1 target.2}.

Definition uniform_case_branch_input Γ ci md id p i input : Type :=
  let cd := input.(input_constructor) in
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let source := case_branch_type ci.(ci_ind) md id p br
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd in
  (declared_constructor Σ (ci.(ci_ind), i) md id cd *
    ((raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
      eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))) *
  (typing Σ (Γ ,,, source.1) source.2 (tSort p.(psort)) *
    uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
      (Γ ,,, source.1) raw.(Ast.bbody) br.(bbody) source.2).

(** Uniform branch induction hypotheses suffice for the concrete declaration
    callback used by [infer_case]. There is one bound for every reconstructed
    ambient context, parameter list, return term and return sort. *)
Theorem recover_uniform_declared_branches Γ (hwΓ : wf_local Σ Γ) ci md id p inputs i
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (source : Alli (uniform_case_branch_input Γ ci md id p) i inputs) :
  eventually (fun fuel => forall Γ' (contexts : conv_ctx Σ Γ' Γ) (hwΓ' : wf_local Σ Γ')
    params' ret' ps' indices'
    (parameters : ctx_inst (typing Σ) Γ' params' (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (compared : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params)))),
    let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
      preturn := ret'; psort := ps'; pindices := indices' |} in
    forall (checked_instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
      (hret' : typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps')),
    cumulSpec0 typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) ret' (tSort p.(psort)) ->
    forall cds (constructor_list : map input_constructor inputs = cds) context_certificates,
    {result & (recover_typed_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards fuel)
        Γ' hwΓ' ci md id p' (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i
        cds (map input_raw_branch inputs) context_certificates
        (declared_branch_type_checker wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
          Γ' hwΓ' ci.(ci_ind) md id p' parameters checked_instance hret') = Some result) *
      All2i (branch_reconstruction_agreement (Σ := Σ) Γ' ci.(ci_ind) md id p'
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) i inputs result.π1}).
Proof.
  assert (bodies : Alli (fun n input => eventually
    (reconstructed_branch_body_ready Γ ci md id p n input)) i inputs).
  { eapply Alli_impl; [exact source|]. intros n input [[declared [names cached]] [sorted complete]].
    exact (uniform_reconstructed_branch_body wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
      hwΓ declared shape instance cache cached hret sorted complete). }
  destruct (eventually_alli _ _ _ bodies) as [bound bodiesReady].
  exists bound. intros fuel enough Γ' contexts hwΓ' params' ret' ps' indices' parameters compared p' checked_instance hret' returns
    cds constructor_list. subst cds. intro context_certificates.
  destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local hret))
    as [hwPredicate predicateContexts].
  assert (shape' : wf_predicate md id p').
  { destruct shape as [count names]. split; [|exact names]. cbn.
    pose proof (length := All2_length (cumul_ctx_inst_All2 compared)). cbn in count. lia. }
  apply recover_certified_branches_complete.
  pose proof (combined := Alli_mix source (bodiesReady fuel enough)).
  eapply Alli_impl; [exact combined|].
  intros n input [[[declared names] [sorted recursive]] body].
  split; [|exact (body Γ' contexts hwΓ' params' ret' ps' compared hret' returns)].
  split; [exact names|]. intros cached hwTarget.
  apply declared_branch_type_checker_complete; [exact declared|]. intro declaration.
  destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local sorted))
    as [hwSource sourceContexts].
  pose proof (sortedΓ' := context_conversion_typing (wfΣ := wfΣ) sourceContexts hwSource sorted).
  eapply certify_reconstructed_case_branch_type; try eassumption.
Qed.
End UniformDeclarationBranchRecovery.

Section UniformCaseRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search :=
  (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation uniform_args :=
  (uniform_argument_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).

(** The fuel bound is uniform across convertible ambient contexts and the
    annotations produced by recursive recovery. The resulting case expression
    is compared at the source result type. *)
Theorem uniform_reconstruction_Case Γ (hwΓ : wf_local Σ Γ) ci rawp p rawc c inputs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (raw_instance : rawp.(Ast.puinst) = p.(puinst))
    (raw_names : rawp.(Ast.pcontext) = map decl_name p.(pcontext))
    (constructors : map input_constructor inputs = id.(ind_ctors))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (hc : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
      md id p.(pindices) (case_predicate_context ci.(ci_ind) md id p))
    (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) (map input_reference_branch inputs))
    (parameter_complete : uniform_args Γ rawp.(Ast.pparams) p.(pparams))
    (return_complete : uniform (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      rawp.(Ast.preturn) p.(preturn) (tSort p.(psort)))
    (scrutinee_complete : uniform Γ rawc c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (branch_complete : Alli (uniform_case_branch_input wfΣ hInj hNorm hApp normalize
      conversion_budget head_fuel guards Γ ci md id p) 0 inputs) :
  uniform Γ (Ast.tCase ci rawp rawc (map input_raw_branch inputs))
    (tCase ci p c (map input_reference_branch inputs))
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c).
Proof.
  destruct rawp as [raw_u raw_params raw_context raw_return].
  cbn in raw_instance, raw_names |- *. subst raw_u raw_context.
  pose proof side as constraints.
  destruct constraints as [npars shape instance hwPredicate cached elimination relevance fullArguments finite eta indices sort].
  destruct parameter_complete as [parameter_bound parameter_ready].
  destruct return_complete as [return_bound return_ready].
  destruct scrutinee_complete as [scrutinee_bound scrutinee_ready].
  destruct (recover_uniform_declared_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
    Γ hwΓ ci md id p inputs 0 shape instance cached hret branch_complete) as [branch_bound branch_ready].
  exists (S (Nat.max parameter_bound (Nat.max return_bound (Nat.max scrutinee_bound branch_bound)))).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  pose proof (hcΓ' := context_conversion_typing (wfΣ := wfΣ) contexts hwΓ' hc).
  destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local hret))
    as [hwPredicateΓ' predicateContexts].
  pose proof (hretΓ' := context_conversion_typing (wfΣ := wfΣ) predicateContexts hwPredicateΓ' hret).
  pose proof (parametersΓ' := ctx_inst_cumul_ctx (wfΣ := wfΣ) parameters (conv_ctx_cumul_ctx contexts) hwΓ').
  pose proof (fullArgumentsΓ' := ctx_inst_cumul_ctx (wfΣ := wfΣ) fullArguments (conv_ctx_cumul_ctx contexts) hwΓ').
  destruct (scrutinee_ready fuel ltac:(lia) Γ' contexts hwΓ') as [scrutinee [scrutinee_found scrutinees]].
  pose proof declared as lookup.
  unshelve eapply declared_inductive_to_gen in lookup; tea.
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ ci.(ci_ind) = Some (md, id)) in lookup.
  unfold inference_agreement. cbn [infer_template]. unfold infer_case.
  eapply from_some_complete; [exact lookup|]. intro lookup_certificate.
  rw scrutinee_found.
  destruct scrutinee as [c' [I [hc' readc]]]. cbn -[check_metadata_inferred] in scrutinees |- *.
  pose proof (head_agreement := reconstructed_inductive_head wfΣ hInj normalize head_fuel
    (existT _ c' (existT _ I (hc', readc))) scrutinees).
  destruct (certified_type_head wfΣ normalize head_fuel hc') as [head red] eqn:head_found.
  cbn in head_agreement. rw head_found in head_agreement. cbn in head_agreement.
  destruct head_agreement as [u [args [md0 [id0 [head_equal [declared0 [cu0 [cu0' [instances exposedArguments]]]]]]]]].
  assert (declarations : md0 = md /\ id0 = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct declarations as [-> ->].
  subst head. cbn -[Classes.eq_dec check_metadata_inferred].
  destruct (Classes.eq_dec ci.(ci_ind) ci.(ci_ind)) as [same|different]; [|contradiction].
  assert (identity : same = eq_refl) by (apply UIP_dec; exact Classes.eq_dec).
  subst same. cbn -[instance_dec walk_arguments certify_predicate_context check_metadata_inferred].
  match goal with |- context [annotated_typing_boundary ?typedHead] =>
    destruct (annotated_typing_boundary typedHead) as [headSort headTyped]
  end.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) p.(puinst)) as [valid|invalid]; [|contradiction].
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ ?tel ?hwTel _] =>
    destruct (walk_converted_arguments_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      (search fuel) parametersΓ' (parameter_ready fuel ltac:(lia) Γ' contexts)
      #|tel| ltac:(reflexivity)
      hwΓ' hwTel) as [params_result [params_found params_compared]]
  end.
  rw List.length_rev in params_found.
  rw params_found. destruct params_result as [params [typedParams readparams]]. cbn -[check_metadata_inferred] in params_compared |- *.
  assert (typedComparison : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params
    (List.rev (subst_instance p.(puinst) md.(ind_params)))).
  { eapply cumul_ctx_inst_impl; [exact params_compared|]. intros a a' A conversion.
    exact (conversion, cumul_typing wfΣ _ Conv _ _ _ conversion). }
  pose proof (restored := recover_context_cache eq_refl cached).
  rw restored.
  match goal with
  | |- context [match ?test with left _ => _ | right _ => _ end] =>
    destruct test as [names|invalid]; [|contradiction]
  end.
  destruct (context_names_dec p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    as [cache|invalid]; [|contradiction].
  assert (canonicalPredicate : wf_local Σ
    (Γ' ,,, inst_case_context p.(pparams) p.(puinst) (ind_predicate_context ci.(ci_ind) md id))).
  { eapply wf_local_alpha_app; [apply inst_case_context_alpha; exact cached|].
    pose proof hwPredicateΓ' as named. rw (case_predicate_context_eq cached) in named. exact named. }
  match goal with
  | |- context [certify_predicate_context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?hd ?hu ?pars ?cache] =>
    destruct (certify_reconstructed_predicate_context wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
      Γ' hwΓ' ci.(ci_ind) md id p.(puinst) p.(pparams) params p.(pcontext)
      hd hu pars typedComparison cache canonicalPredicate) as [hwNewPredicate predicate_found]
  end.
  rw predicate_found.
  pose (paramPredicate := {| puinst := p.(puinst); pparams := params; pcontext := p.(pcontext);
    preturn := p.(preturn); psort := p.(psort); pindices := p.(pindices) |}).
  pose proof hwPredicateΓ' as oldNamed. rw (case_predicate_context_eq cached) in oldNamed.
  assert (newNamed : wf_local Σ (Γ' ,,, inst_case_predicate_context paramPredicate)).
  { pose proof hwNewPredicate as recovered.
    change (wf_local Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id paramPredicate)) in recovered.
    now rw (case_predicate_context_eq (p := paramPredicate) cache) in recovered. }
  pose proof (namedContexts := predicate_context_conversion_from_parameters wfΣ hwΓ' declared valid cache
    typedComparison oldNamed newNamed).
  assert (parameterContexts : conv_ctx Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ' ,,, case_predicate_context ci.(ci_ind) md id paramPredicate)).
  { rw (case_predicate_context_eq cached) (case_predicate_context_eq (p := paramPredicate) cache).
    exact namedContexts. }
  pose proof (newToSource := conv_ctx_trans (wfΣ := wfΣ) hwNewPredicate hwPredicateΓ'
    (conv_ctx_sym (wfΣ := wfΣ) hwPredicateΓ' hwNewPredicate parameterContexts) predicateContexts).
  destruct (return_ready fuel ltac:(lia) _ newToSource hwNewPredicate)
    as [inferredret [return_found return_compared]].
  rw return_found.
  destruct (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel inferredret return_compared)
    as [[ret [ps [typedReturn readret]]] [return_sorted [returnsAtNew sorts]]].
  rw return_sorted. cbn -[check_metadata_inferred] in returnsAtNew, sorts |- *.
  pose (p' := {| puinst := p.(puinst); pparams := params; pcontext := p.(pcontext);
    preturn := ret; psort := ps; pindices := List.skipn ci.(ci_npar) args |}).
  assert (count : #|params| = #|p.(pparams)|) by exact (eq_sym (All2_length (cumul_ctx_inst_All2 typedComparison))).
  assert (sourceShape : case_annotation_constraints (Σ := Σ) ci p p.(psort) md id p.(pindices))
    by (constructor; assumption).
  destruct (check_case_shape_complete (reconstructed_case_constraints (ret' := ret) (indices' := List.skipn ci.(ci_npar) args) sourceShape count sorts))
    as [newShape shape_found].
  rw shape_found.
  pose proof (returnsAtOld := context_conversion_cumulSpec0 (wfΣ := wfΣ)
    parameterContexts hwPredicateΓ' returnsAtNew).
  assert (sourceCount : #|p.(pparams)| = ci.(ci_npar)).
  { destruct shape as [length _]. now rw -npars. }
  match goal with
  | |- context [check_argument_certificates _ _ _ _ _ _ _ _ _ _ ?tel ?hwTel _ ?known] =>
    pose proof (mixed := reconstructed_case_argument_walk wfΣ sourceCount fullArgumentsΓ'
      typedComparison exposedArguments known);
    pose proof (rightWalk := (cumul_ctx_inst_subslet (wfΣ := wfΣ)
      (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ' declared instance).1 mixed).1);
    destruct (check_argument_certificates_complete wfΣ hInj hNorm hApp normalize
      conversion_budget head_fuel Γ' hwΓ' tel _ rightWalk #|tel| ltac:(reflexivity)
      hwTel known) as [checkedArgs args_found]
  end.
  rw List.length_rev in args_found. rw args_found.
  assert (sameInstance : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p.(puinst))
    by (apply cmp_universe_instance_refl; intro z; reflexivity).
  assert (headComparison : cumulSpec0 typing Σ Γ' Conv
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ci.(ci_ind) p.(puinst) (params ++ List.skipn ci.(ci_npar) args))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind; tea. eapply cumul_ctx_inst_impl; [exact mixed|].
    intros a a' A [comparison typed]. exact comparison. }
  assert (newScrutinee : typing Σ Γ' c'
    (tInd ci.(ci_ind) p.(puinst) (params ++ List.skipn ci.(ci_npar) args))).
  { eapply type_Cumul; [exact (cumul_typing wfΣ _ Conv _ _ _ scrutinees).2| |exact headComparison].
    eapply type_Ind; tea. }

  match goal with
  | |- context [check_metadata_inferred _ _ _ _ _ _ _ ?expected ?inferred] =>
    destruct (check_metadata_inferred_complete wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel expected inferred newScrutinee) as [checkedc scrutinee_checked]
  end.
  rw scrutinee_checked.
  pose proof (branch_ready fuel ltac:(lia) Γ' contexts hwΓ' params ret ps (List.skipn ci.(ci_npar) args) typedParams typedComparison)
    as readyBranches.
  cbn zeta in readyBranches.
  specialize (readyBranches valid typedReturn returnsAtOld).
  specialize (readyBranches id.(ind_ctors) constructors).
  match goal with
  | |- context [recover_typed_branches _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?certificates _] =>
    destruct (readyBranches certificates)
      as [branches_result [branches_found branches_compared]]
  end.
  rw branches_found.
  destruct branches_result as [brs [readbrs typedBrs]]. cbn in branches_compared |- *.
  assert (wfRecovered : wf_branches id brs).
  { destruct branches as [oldBranches oldTyped].
    unfold wf_branches in *. rw -constructors in oldBranches |- *.
    clear -oldBranches branches_compared.
    induction branches_compared as [n|n input out ins outs [same body] compared ih].
    - constructor.
    - inversion oldBranches; subst. constructor.
      + unfold wf_branch. now rw same.
      + apply ih. assumption. }
  destruct (decide_reflected (wf_branchesP id brs)) as [wfBrs|invalid]; [|contradiction].
  assert (sourceBodies : Alli (fun n input =>
    declared_constructor Σ (ci.(ci_ind), n) md id input.(input_constructor) *
    (eq_context_upto_names input.(input_reference_branch).(bcontext)
      (cstr_branch_context ci.(ci_ind) md input.(input_constructor)) *
     typing Σ (Γ' ,,, (case_branch_type ci.(ci_ind) md id p input.(input_reference_branch)
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n input.(input_constructor)).1)
       input.(input_reference_branch).(bbody)
       (case_branch_type ci.(ci_ind) md id p input.(input_reference_branch)
         (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n input.(input_constructor)).2)) 0 inputs).
  { eapply Alli_impl; [exact branch_complete|].
    intros n input [[ctor [branchNames branchCache]] [sorted [bound complete]]].
    split; [exact ctor|]. split; [exact branchCache|].
    destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local sorted))
      as [hwBody bodyContexts].
    destruct (complete bound ltac:(lia) _ bodyContexts hwBody) as [result [found compared]].
    exact (cumul_typing wfΣ _ Conv _ _ _ compared).1. }
  destruct (reconstructed_recovered_branch_comparisons wfΣ Γ' ci.(ci_ind) md id p p'
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') inputs 0 brs
    hwΓ' instance valid sameInstance parametersΓ' typedParams mixed sourceBodies branches_compared)
    as [types bodyComparisons].
  assert (newSide : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci p' ps md id
    p'.(pindices) (case_predicate_context ci.(ci_ind) md id p')).
  { destruct newShape. constructor; assumption. }
  assert (newBranches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci p' ps md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs).
  { constructor; assumption. }
  pose proof (oldSide := csc_cumul_ctx (wfΣ := wfΣ) side (conv_ctx_cumul_ctx contexts) hwΓ').
  pose proof (oldBranches := cbt_cumul_ctx (wfΣ := wfΣ) branches (conv_ctx_cumul_ctx contexts) hwΓ').
  eexists. split; [reflexivity|].
  exact (reconstructed_case_conversion wfΣ hInj hNorm Γ' ci p p' c c' _ brs md id p.(psort) ps types
    declared hretΓ' oldSide oldBranches hcΓ' typedReturn newSide newBranches newScrutinee
    sameInstance mixed returnsAtOld scrutinees bodyComparisons).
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
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).
Local Abbreviation uniform_args :=
  (uniform_argument_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).

Definition case_fragment_reconstruction (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ raw t A | ej_check Γ raw t A =>
      case_fragment raw = true -> wf_local Σ Γ -> uniform Γ raw t A
  | ej_sort Γ raw t s =>
      case_fragment raw = true -> wf_local Σ Γ -> uniform Γ raw t (tSort s)
  | ej_product Γ raw t na sA sB A B =>
      case_fragment raw = true -> wf_local Σ Γ -> uniform Γ raw t (tProd na sA sB A B)
  | ej_inductive Γ raw t ind u args =>
      case_fragment raw = true -> wf_local Σ Γ -> uniform Γ raw t (tInd ind u args)
  | ej_arguments Γ raws args Δ =>
      List.forallb case_fragment raws = true -> wf_local Σ Γ -> uniform_args Γ raws args
  | ej_branches Γ ci p ps md id ptm n cds raws brs =>
      List.forallb (fun br => case_fragment br.(Ast.bbody)) raws = true ->
      wf_local Σ Γ -> ps = p.(psort) ->
      ptm = case_motive (case_predicate_context ci.(ci_ind) md id p) p ->
      Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd) n cds ->
      {inputs & (map input_constructor inputs = cds) *
        ((map input_raw_branch inputs = raws) *
         ((map input_reference_branch inputs = brs) *
          Alli (uniform_case_branch_input wfΣ hInj hNorm hApp normalize conversion_budget
            head_fuel guards Γ ci md id p) n inputs))}
  | _ => unit
  end.

(** Mutual induction on annotation recovery supplies the uniform hypotheses
    for both the outer case step and its branch walk. *)
Theorem annotation_case_fragment_complete {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hApp normalize conversion_budget j) :
  case_fragment_reconstruction j.
Proof.
  induction derivation; cbn [case_fragment_reconstruction case_fragment] in *;
    try exact tt; try (intros fragment hw; discriminate fragment).
  - intros fragment hw. now apply uniform_reconstruction_Rel.
  - intros fragment hw. now apply uniform_reconstruction_Sort.
  - intros fragment hw. apply andb_true_iff in fragment as [domain_fragment codomain_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation1 hw).
    pose proof (hw_body := localenv_cons_abs hw (recovered_assumption hA e)).
    eapply uniform_reconstruction_Prod; [exact e|now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. apply andb_true_iff in fragment as [domain_fragment body_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation1 hw).
    pose proof (hw_body := localenv_cons_abs hw (recovered_assumption hA e)).
    eapply uniform_reconstruction_Lambda; [exact e| |now apply IHderivation1|now apply IHderivation2].
    exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation3 hw_body).
  - intros fragment hw. apply andb_true_iff in fragment as [head_fragment body_fragment].
    apply andb_true_iff in head_fragment as [value_fragment domain_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation1 hw).
    pose proof (hvalue := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation2 hw).
    pose proof (hw_body := localenv_cons_def hw (recovered_definition hA e hvalue)).
    eapply uniform_reconstruction_LetIn;
      [exact e| |now apply IHderivation1|now apply IHderivation2|now apply IHderivation3].
    exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation4 hw_body).
  - intros fragment hw. destruct (case_application_inputs rawf rawa fragment)
      as [head_fragment argument_fragment].
    pose proof (typed_head := (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget
      derivation1 hw).1.1).
    eapply uniform_reconstruction_general_App;
      [exact hw|exact (annotation_application_shape wfΣ hInj hNorm hApp normalize conversion_budget derivation1)
      |exact (annotation_function_head wfΣ hInj hNorm hApp normalize conversion_budget derivation1
        na sA sB A B typed_head hw)
      |now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. apply andb_true_iff in fragment as [term_fragment type_fragment].
    eapply uniform_reconstruction_Cast; [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. now apply uniform_reconstruction_Const.
  - intros fragment hw. eapply uniform_reconstruction_Ind; [exact d|exact c| |].
    + exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation hw).
    + apply IHderivation; [|exact hw]. destruct rawargs; cbn in fragment |- *; exact fragment.
  - intros fragment hw. eapply uniform_reconstruction_Construct; [exact d|exact c| |].
    + exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation hw).
    + apply IHderivation; [|exact hw]. destruct rawargs; cbn in fragment |- *; exact fragment.
  - intros fragment hw.
    pose proof (scrutineeTyping := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation1 hw).
    pose proof (projectionType := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation3 hw).
    eapply uniform_reconstruction_Proj; try eassumption.
    now apply IHderivation1.
  - intros fragment hw. eapply annotation_inductive_eta_complete; eassumption.
  - intros fragment hw. eapply annotation_constructor_eta_complete; eassumption.
  - intros fragment hw.
    apply andb_true_iff in fragment as [predicate_scrutinee_fragment branch_fragment].
    apply andb_true_iff in predicate_scrutinee_fragment as [predicate_fragment scrutinee_fragment].
    apply andb_true_iff in predicate_fragment as [parameter_fragment return_fragment].
    pose proof (parameterTyping := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation1 hw).
    pose proof (predicateWf := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation2 hw).
    pose proof (returnTyping := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation3 predicateWf).
    pose proof (scrutineeTyping := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation4 hw).
    pose proof (argumentTyping := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation5 hw).
    pose proof (branchTyping := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation6 hw).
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
    eapply uniform_reconstruction_Case; try eassumption.
    + match goal with constraints : case_annotation_constraints _ _ _ _ _ _ |- _ =>
        destruct constraints; constructor; assumption
      end.
    + constructor; assumption.
    + now apply IHderivation1.
    + now apply IHderivation3.
    + now apply IHderivation4.
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    eapply (transport_reduced_type wfΣ hInj); [|exact w].
    exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation hw).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    eapply (transport_reduced_type wfΣ hInj); [|exact w].
    exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation hw).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    eapply (transport_reduced_type wfΣ hInj); [|exact w].
    exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation hw).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    eapply type_Cumul;
      [exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation hw)
      |exact hexpected|].
    exact ((isconv_term_view_iff wfΣ hInj hNorm hApp conversion_budget normalize
      hinferred hexpected).1 e).
  - intros supported hw. exists 0. intros fuel enough Γ' contexts. constructor.
  - intros supported hw. cbn in supported. apply andb_true_iff in supported as [head_supported tail_supported].
    destruct (IHderivation1 head_supported hw) as [head_bound head_complete].
    destruct (IHderivation2 tail_supported hw) as [tail_bound tail_complete].
    exists (Nat.max head_bound tail_bound). intros fuel enough Γ' contexts.
    constructor.
    + intro hwΓ'. destruct (head_complete fuel ltac:(lia) Γ' contexts hwΓ') as [result [found compared]].
      exists result. split; [exact found|now exists A].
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
    + pose proof (branchWf := annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation1 hw).
      split.
      * subst ps ptm. exact (annotation_recovery wfΣ hInj hNorm hApp normalize conversion_budget derivation3 branchWf).
      * subst ptm. now apply IHderivation2.
Qed.

Theorem infer_case_fragment_complete {Γ raw t A}
    (derivation : annotation_derivation wfΣ hInj hNorm hApp normalize conversion_budget
      (ej_infer Γ raw t A)) (supported : case_fragment raw = true) (hwΓ : wf_local Σ Γ) :
  eventually (fun fuel =>
    {result & (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        guards fuel Γ hwΓ raw = Some result) * cumulSpec0 typing Σ Γ Conv t result.π1 A}).
Proof.
  destruct (annotation_case_fragment_complete derivation supported hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  exact (complete fuel enough Γ (cumul_ctx_pb_refl hwΓ) hwΓ).
Qed.

Theorem check_case_fragment_complete {Γ raw t A s}
    (derivation : annotation_derivation wfΣ hInj hNorm hApp normalize conversion_budget
      (ej_check Γ raw t A)) (supported : case_fragment raw = true)
    (hwΓ : wf_local Σ Γ) (expected : typing Σ Γ A (tSort s)) :
  eventually (fun fuel =>
    {result & (check_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        guards fuel hwΓ raw expected = Some result) * cumulSpec0 typing Σ Γ Conv t result.π1 A}).
Proof.
  destruct (annotation_case_fragment_complete derivation supported hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough Γ (cumul_ctx_pb_refl hwΓ) hwΓ) as [inferred [found agreement]].
  destruct (check_reconstructed_term wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    expected inferred agreement) as [result [checked subjects]].
  exists result. split; [|exact subjects]. unfold check_template. now rw found.
Qed.
End CaseFragment.

