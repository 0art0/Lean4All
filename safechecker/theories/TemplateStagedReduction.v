(* Distributed under the terms of the MIT license. *)
(** Head-reduction simulation over staged declarations. A pending signature
    can be read, but completed case metadata requires evidence of elimination
    permission or an actual constructor. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICAnnotatedSpine PCUICAlphaAdmissible
  PCUICEquality PCUICCtxInst PCUICUnivSubst PCUICBranchInstantiation
  PCUICAnnotatedCumulTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionVerdicts
  TemplateConversionHeadRanks TemplateConversionTwoContexts TemplateMetadataCompleteness
  TemplateStagedEnvironment TemplateStagedConversion TemplateStagedReaders TemplateConversionEnvironmentModel.
From MetaRocq.PCUIC Require Import PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
  PCUICComputationalNormalCertification PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete TemplateSyntaxEquality
  TemplateConversionAgreements TemplateConversionOrigins PCUICCertifiedComparisonOrder
  PCUICCertifiedHeadComputation TemplateConversionSimulations.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Import TemplateConversionTranslation TemplateConversionCase TemplateConversionContexts
  TemplateConversionEnvironment TemplateConversionLocalModel TemplateConversionPartialGraph
  TemplateConversionPartialReduction TemplateConversionPartialSimulation
  TemplateConversionPartialPrefixes TemplateConversionHeadOrder.
Import TemplateConversionSingleton TemplateConversionPartialOrder TemplateConversionPartialTypes
  TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionHeadOrder
  TemplateConversionApplication TemplateConversionHeadProgress TemplateConversionTypeHeadShape
  TemplateConversionPartialEndpoint TemplateConversionHeadReduction.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Section StagedReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (universes : template_universe_comparison).
Let declarations := staged_completed_view ds.
Context `{model : template_local_model declarations universes}.

Lemma staged_declared_eliminable_inductive ind md id
    (declared : declared_inductive Σ ind md id) (eliminable : id.(ind_kelim) <> None) :
  exists rmd rid,
    (trans_minductive_body ind.(inductive_mind) md = Some rmd /\
     trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
       (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) /\
    template_inductive declarations ind = Some (rmd, rid).
Proof.
  pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) declared).
  destruct (staged_eliminable_translation _ _ _ _ _ translated (proj1 source) (proj2 source) eliminable)
    as [rmd [rid [block [body lookup]]]].
  exists rmd, rid. split; [exact (conj block body)|].
  unfold declarations. now rw staged_completed_view_inductive.
Qed.

Lemma staged_declared_constructor_inductive ind k md id cd
    (declared : declared_constructor Σ (ind, k) md id cd) :
  exists rmd rid,
    (trans_minductive_body ind.(inductive_mind) md = Some rmd /\
     trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
       (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) /\
    template_inductive declarations ind = Some (rmd, rid).
Proof.
  pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
  destruct (staged_constructor_translation _ _ _ _ _ _ _ translated (proj1 source) (proj2 source) (proj2 declared))
    as [rmd [block constructor]].
  cbn [fst snd] in constructor. unfold staged_constructor in constructor.
  destruct (staged_completed_inductive ds ind) as [[rm ri]|] eqn:lookup; [|discriminate].
  destruct (staged_completed_inductive_lookup _ _ _ _ _ translated lookup)
    as [md' [id' [global [position [block' body]]]]].
  change (lookup_global Σ.1.(PCUICEnvironment.declarations) ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some id) in source.
  rw (proj1 source) in global. injection global as <-.
  rw (proj2 source) in position. injection position as <-.
  exists rm, ri. split; [exact (conj block' body)|].
  unfold declarations. now rw staged_completed_view_inductive.
Qed.

(** The source interface exposes only capabilities justified by source
    evidence. A missing completed lookup is never an eta record. *)
Definition staged_environment_view : template_environment_view Σ declarations.
Proof.
  constructor.
  - intros. eapply staged_declared_constant; eassumption.
  - exact staged_declared_eliminable_inductive.
  - exact staged_declared_constructor_inductive.
  - intros ind md id declared nonrecord.
    unfold declarations. rw staged_completed_view_inductive.
    destruct (staged_completed_inductive ds ind) as [[rmd rid]|] eqn:lookup; [|reflexivity].
    destruct (staged_completed_inductive_lookup _ _ _ _ _ translated lookup)
      as [md' [id' [global [position [block one]]]]].
    pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) declared).
    change (lookup_global Σ.1.(PCUICEnvironment.declarations) ind.(inductive_mind) = Some (InductiveDecl md) /\
      nth_error md.(ind_bodies) ind.(inductive_ind) = Some id) in source.
    rw (proj1 source) in global. injection global as <-.
    rw (proj2 source) in position. injection position as <-.
    rw (TemplateConversionRecordTelescope.template_translated_eta_record _ _ _ _ _ _ one).
    exact nonrecord.
Qed.

Definition staged_source_reader :
    template_split_source_reader Σ declarations universes (staged_split_backend ds universes).
Proof.
  constructor. intros Γ ind inst md id declared.
  exact (staged_split_value_graph ds universes _ _
    (staged_split_inductive_reader Σ wfΣ ds translated universes Γ ind inst md id declared)).
Qed.

Lemma staged_typed_case_eliminable Γ ci p c brs T md id
    (typed : typing Σ Γ (tCase ci p c brs) T)
    (declared : declared_inductive Σ ci.(ci_ind) md id) : id.(ind_kelim) <> None.
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [actual [returned [scrutinee [side branches]]]]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (wfΣ := wfΣ) actual)) as [-> ->].
  destruct side. intro absent. rw absent in allowed_elim. discriminate allowed_elim.
Qed.

Lemma staged_case_congruence Γ ci p c c' brs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (eliminable : id.(ind_kelim) <> None) (relevant : id.(ind_relevance) = Relevant)
    (prefix : template_generic_prefix declarations universes (trans_local Γ) (trans c) (trans c')) :
  template_generic_prefix declarations universes (trans_local Γ)
    (trans (tCase ci p c brs)) (trans (tCase ci p c' brs)).
Proof.
  destruct (staged_declared_eliminable_inductive _ _ _ declared eliminable)
    as [rawmd [rawid [[block raw] lookup]]].
  apply template_generic_prefix_relevant_case with (md := rawmd) (id := rawid).
  - exact lookup.
  - rw (template_translated_relevance _ _ _ _ _ _ raw). exact relevant.
  - exact prefix.
Qed.

Lemma staged_typed_case_congruence Γ ci p c c' brs md id T
    (typed : typing Σ Γ (tCase ci p c brs) T)
    (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
    (prefix : template_generic_prefix declarations universes (trans_local Γ) (trans c) (trans c')) :
  template_generic_prefix declarations universes (trans_local Γ)
    (trans (tCase ci p c brs)) (trans (tCase ci p c' brs)).
Proof.
  apply (staged_case_congruence Γ ci p c c' brs md id declared).
  - exact (staged_typed_case_eliminable Γ ci p c brs T md id typed declared).
  - exact relevant.
  - exact prefix.
Qed.

Theorem staged_contraction_prefix Γ t u (step : template_head_contraction Σ Γ t u) :
  template_generic_prefix declarations universes (trans_local Γ) (trans t) (trans u).
Proof.
  destruct step.
  - apply template_partial_simulate_rel. rw e. cbn. now rw e0.
  - intros result execution. rw trans_subst_instance in execution.
    eapply template_generic_whnf_constant with (cb := trans_constant_body cb).
    + exact (staged_declared_constant wfΣ ds translated _ _ d).
    + unfold trans_constant_body. cbn. rw e. reflexivity.
    + exact execution.
  - apply template_partial_simulate_zeta.
  - exact (template_partial_simulate_beta declarations universes Γ
      na sa sb A B na' sa' sb' A' B' body a []).
  - eapply template_partial_simulate_cofix_projection. exact e.
  - apply template_partial_simulate_projection. exact e.
Qed.

Theorem staged_contractions_prefix Γ t u (trace : template_head_contractions Σ Γ t u) :
  template_generic_prefix declarations universes (trans_local Γ) (trans t) (trans u).
Proof.
  induction trace.
  - apply template_generic_prefix_refl.
  - eapply template_generic_prefix_trans; [apply staged_contraction_prefix; exact t0|exact IHtrace].
Qed.

Lemma staged_iota Γ ci p c brs md id cd br k inst args result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (instances : universes.(template_instance_compare) inst p.(puinst) = Some true)
 (exposed : template_local_call (request_whnf (trans_local Γ) (trans c))
   (Some (trans (tConstruct ci.(ci_ind) k inst args))))
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs))) result.
Proof.
 destruct (staged_declared_constructor_inductive _ _ _ _ _ (conj declared constructor)) as [rawmd [rawid [[block raw] lookup]]].
 apply template_generic_whnf_case.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw lookup (template_translated_relevance _ _ _ _ _ _ raw) relevant.
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
 cbn [template_erased_predicate]. rw ReflectEq.eqb_refl.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw instances nth_error_map branch /=.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) nth_error_map constructor /=.
 rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape) -map_skipn.
 destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
 rw computed /= reduct. apply template_generic_head. exact reduced.
Qed.

Theorem staged_typed_iota
 {Γ ci p brs md id br k inst args T} result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T)
 (instances : universes.(template_instance_compare) inst p.(puinst) = Some true)
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ)
   (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs))) result.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof actual as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 destruct (inversion_tConstruct_decl scrutinee) as [md0 [id0 [cd [constructor consistent0]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof (proj1 constructor) as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 pose proof (parameters := template_case_parameters wfΣ declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
 { destruct side. assumption. }
 destruct branches as [size branches].
 pose proof (shape := (All2i_nth_error branches (proj2 constructor) branch).1).
 eapply staged_iota; [exact declared|exact relevant|exact (proj2 constructor)|exact branch|
   exact shape|exact consistent|exact parameters|exact arity|exact instances| |exact reduced].
 apply template_partial_simulate_constructor.
Qed.
Theorem staged_singleton_simulation Γ ci p c brs T
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) guard result
 (compared : template_local_call (request_compare (trans_local (D.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (D.ic_left d)) (trans (D.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (D.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl) && guard) eqn:answer.
 - apply Bool.andb_true_iff in answer as [fields accepted].
   subst guard.
   destruct (eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))) eqn:same.
   + change (eqb (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = true) in same.
     apply ReflectEq.eqb_eq in same. rw -same. exact (continued eq_refl).
   +
     apply template_generic_whnf_case.
     destruct (staged_declared_eliminable_inductive _ _ _ d.(D.ic_declared)
       (staged_typed_case_eliminable Γ ci p c brs T _ _ typed d.(D.ic_declared)))
       as [rawmd [rawid [[block metadata] lookup]]].
     pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
     unfold TemplatePartial.p_case_step.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
       (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
       d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
     cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw (template_singleton_motive_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
     rw (template_singleton_branch_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     eapply template_generic_bind.
     * apply template_generic_compare.
       rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
       exact compared.
     * rw template_constructor_proof_fields fields. cbn.
       unfold TemplatePartial.p_singleton_finish.
       cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
       destruct (template_singleton_reduct_trans d) as [values [computed reduct]].
       rw trans_local_length in computed.
       rw trans_local_length computed reduct.
       change (eqb_template_term (trans (D.ic_reduct d))
         (Ast.tCase ci (template_erased_predicate p) (trans c)
           (map template_erased_branch brs)) = false) in same.
       rw raw_branches in same.
       rw same. apply template_generic_head. exact (continued eq_refl).
 - apply template_generic_whnf_case.
   destruct (staged_declared_eliminable_inductive _ _ _ d.(D.ic_declared)
       (staged_typed_case_eliminable Γ ci p c brs T _ _ typed d.(D.ic_declared)))
     as [rawmd [rawid [[block metadata] lookup]]].
   pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
     (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
     d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
   cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw (template_singleton_motive_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
   rw (template_singleton_branch_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   eapply template_generic_bind.
   + apply template_generic_compare.
     rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
     exact compared.
   + rw template_constructor_proof_fields answer.
     pose proof (shape := f_equal trans
       (f_equal (fun branches => tCase ci p c branches) d.(D.ic_one_branch))).
     rw shape. template_local_constructor.
Qed.

Corollary staged_certified_singleton Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) guard result
 (compared : template_local_call (request_compare (trans_local (C.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (C.ic_left d)) (trans (C.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(C.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (C.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(C.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 exact (staged_singleton_simulation Γ ci p c brs _
   (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing)
   guard result compared continued).
Qed.
Section Ranked.
Context (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Let local_type_agreement (p : template_type_origin (Σ := Σ)) : Prop :=
 template_local_call (template_partial_type_request p)
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison p))).

Theorem staged_ranked_singleton_step Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true)
 nparams (params : C.deep_args Σ Γ (p.(pparams) ++ p.(pindices))
   (List.rev (ind_telescope d.(C.ic_mdecl) d.(C.ic_idecl) p.(puinst))) nparams)
 w (rest : C.whred Σ Γ (C.ic_reduct d) w)
 (stop : C.whnf Σ Γ w) :
 let parent := task_head Γ (tCase ci p c brs)
   {| head_task_end := w; head_task_red := C.dn_red_step Σ Γ _ _ w
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr nparams left right equal params) rest;
      head_task_stop := stop |} in
 (forall child, template_partial_obligation_lt
    (partial_comparison (simulation_types child)) (partial_evaluation parent) ->
    local_type_agreement child) ->
 (forall Δ t (query : template_head_task (Σ := Σ) Δ t),
    template_partial_obligation_lt (partial_evaluation (task_head Δ t query))
      (partial_evaluation parent) ->
    forall A, typing Σ Δ t A -> template_local_call (request_whnf (trans_local Δ) (trans t))
      (Some (trans query.(head_task_end)))) ->
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs))) (Some (trans w)).
Proof.
 cbn zeta. intros earlier_comparisons earlier_heads.
 pose proof (compared := earlier_comparisons _
   (template_partial_step_guard_lower wfΣ Γ ci p c brs d nl nr left right equal nparams params w rest stop)).
 unfold local_type_agreement in compared.
 rw (template_partial_guard_answer wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _ _ left right)
   (normal_case_guard_comparison _ _ _ _ equal) in compared.
 replace (Some (trans w)) with
   (if constructor_fields_are_proofs d.(C.ic_cdecl) && true then Some (trans w)
    else Some (trans (tCase ci p c brs)))
   by (rw (normal_case_guard_fields _ _ _ _ equal); reflexivity).
 apply (staged_certified_singleton Γ ci p c brs d true (trans w) compared).
 intro accepted.
 pose (query := ({| head_task_end := w; head_task_red := rest; head_task_stop := stop |}
   : template_head_task (Σ := Σ) Γ (C.ic_reduct d))).
 eapply (earlier_heads Γ (C.ic_reduct d) query).
 - apply template_partial_evaluation_lower, template_head_reduct_smaller.
 - exact (template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison d.(C.ic_case_typing)
     (C.dn_iota_irrel Σ Γ ci p c brs d nl nr nparams left right equal params)).
Qed.

Theorem staged_ranked_singleton_stop Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
 nparams (params : C.deep_args Σ Γ (p.(pparams) ++ p.(pindices))
   (List.rev (ind_telescope d.(C.ic_mdecl) d.(C.ic_idecl) p.(puinst))) nparams)
 (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs)) :
 let parent := task_head Γ (tCase ci p c brs)
   {| head_task_end := tCase ci p c brs; head_task_red := red;
      head_task_stop := C.dn_whnf_ne Σ Γ _
        (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr nparams left right different params) |} in
 (forall child, template_partial_obligation_lt
    (partial_comparison (simulation_types child)) (partial_evaluation parent) ->
    local_type_agreement child) ->
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (Some (trans (tCase ci p c brs))).
Proof.
 cbn zeta. intro earlier.
 pose proof (compared := earlier _
   (template_partial_stuck_guard_lower wfΣ Γ ci p c brs d nl nr left right different nparams params red)).
 unfold local_type_agreement in compared.
 rw (template_partial_guard_answer wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _ _ left right) in compared.
 pose proof (run := staged_certified_singleton Γ ci p c brs d
   (normal_form_eqb Σ nl nr) (trans (tCase ci p c brs)) compared
   ltac:(intro accepted; change (normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) in accepted;
     rw different in accepted; discriminate)).
 now destruct (constructor_fields_are_proofs d.(C.ic_cdecl) && normal_form_eqb Σ nl nr) in run.
Qed.
End Ranked.
End StagedReduction.

Section StagedEndpoints.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds).
Let declarations := staged_completed_view ds.
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Context `{model : template_local_model declarations universes}.

Lemma staged_quot_complete : template_quot_complete declarations universes.
Proof.
  intros kn cb found quot. unfold declarations in found. rw staged_completed_view_lookup in found.
  destruct (staged_completed_lookup_translation _ _ _ _ translated found) as [d [look erased]].
  destruct d as [d|m]; cbn [trans_global_decl] in erased; [|destruct (trans_minductive_body kn m); discriminate].
  injection erased as <-.
  unfold template_quot_registered.
  change (template_quot_names universes) with (pcuic_quot_names_of Σ.1.(PCUICEnvironment.declarations)).
  apply (pcuic_quot_registered_of_lookup _ _ _ look).
  cbn [trans_constant_body Ast.Env.cst_quot] in quot. exact quot.
Qed.

Theorem staged_certified_neutral_endpoint j (cert : C.certified_derivation Σ j) :
 template_partial_neutral_endpoint_statement j cert.
Proof.
 induction cert; cbn [template_partial_neutral_endpoint_statement] in *; try exact I.
 - intros ready T typed hr. clear ready. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   apply template_generic_whnf_assumption with (d := trans_decl decl).
   + unfold trans_local. now rw nth_error_map selected.
   + change (option_map trans decl.(decl_body) = None). now rw empty.
 - intros ready T typed hr.
   exact (template_partial_endpoint_constant wfΣ staged_quot_complete Γ c u decl (staged_declared_constant wfΣ ds translated c decl d) d e).
 - intros ready T typed hr.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   destruct (IHcert child_ready _ (annotated_app_head typed)
     (PCUICErasureNormalDeterminism.app_function_relevant wfΣ hNorm hInj typed hr)) as [bare spine].
   change (template_partial_neutral_endpoint Γ (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_partial_neutral_endpoint. rw trans_mkApps. cbn [map aa_arg]. split.
   + apply (spine e [trans a]). intro completes.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_nil _ (template_spine_completes_app na sA sB A B f a [] plain completes)) end.
   + intros nonfix args incomplete. rw AstUtils.mkApps_app. apply (spine e (trans a :: args)).
     intro completes. apply incomplete.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_app na sA sB A B f a args plain completes) end.
 - intros ready U typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready T t (template_case_scrutinee_relevant wfΣ hInj hNorm d e typed t))).
   destruct (staged_declared_eliminable_inductive wfΣ ds translated _ _ _ d
     (staged_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed d))
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_case_stuck; [exact lookup| |exact bare|exact parts|].
   + rw (template_translated_relevance _ _ _ _ _ _ raw). exact e.
   + destruct h; try contradiction; exact I.
 - intros ready T typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   pose proof (compared := ready _ _ _ _ _ _ cert1 cert2
     ltac:(change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2 + csize cert3)); lia)).
   pose proof (run := staged_certified_singleton wfΣ ds translated universes Γ ci p c brs d _
     (trans (tCase ci p c brs)) compared
     ltac:(intro accepted; unfold normal_case_guard in e; congruence)).
   unfold normal_case_guard in e. now rw e in run.
 - intros ready T typed hr. subst brs. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (staged_declared_eliminable_inductive wfΣ ds translated _ _ _ d
     (staged_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed d))
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ raw) e.
   assert (empty : rawid.(Ast.Env.ind_ctors) = []).
   { rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) e0. reflexivity. }
   rw empty. template_local_constructor.
 - intros ready T typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (annotated_projection_inversion typed)
     as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready _ scrutinee
     (PCUICErasureNormalDeterminism.projection_record_relevant wfΣ hNorm hInj typed hr))).
   eapply template_generic_whnf_projection; [exact bare|].
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_projection_stuck; [exact parts|].
   destruct h; try contradiction; exact I.
 - intros ready T typed hr.
   change (template_partial_neutral_endpoint Γ (mkApps (tFix mfix idx) [])).
   apply template_partial_endpoint_fix. apply template_generic_whnf_leaf. exact I.
 - intros ready T typed hr. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   apply template_generic_application_fix_short with (rarg := narg) (value := trans fn).
   + rw trans_unfold_fix e. reflexivity.
   + rw -map_map nth_error_map e0. reflexivity.
 - intros ready T typed hr.
   change (template_partial_endpoint_guards (S (csize cert))) in ready.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj hNorm typed e selected argument sorted).
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   apply template_partial_endpoint_fix. rw trans_mkApps. apply template_partial_fix_spine_stop.
   assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans annot.(aa_arg))).
   { now rw nth_error_map selected. }
   destruct (relevance_of_sort annot.(aa_sdom)) eqn:sort_rel.
   + pose proof (bare := proj1 (IHcert child_ready _ argument (template_sorted_relevant sorted sort_rel))).
     pose proof (shape := template_certified_neutral_type_head _ _ cert).
     unfold template_supported_type_head in shape.
     destruct (AstUtils.decompose_app (trans annot.(aa_arg))) as [h fields] eqn:parts.
     rw parts in shape. cbn [fst] in shape.
     assert (blocked : template_local_exec
       (TemplatePartial.p_application_step declarations universes (trans_local Γ)
         (Ast.tFix (map template_erased_definition mfix) idx)
         (map (fun a => trans a.(aa_arg)) args))
       (Some (Ast.mkApps (Ast.tFix (map template_erased_definition mfix) idx)
         (firstn narg (map (fun a => trans a.(aa_arg)) args) ++ trans annot.(aa_arg) ::
           skipn (S narg) (map (fun a => trans a.(aa_arg)) args))))).
     { eapply template_generic_application_fix_stuck.
       - rw trans_unfold_fix e. reflexivity.
       - exact raw_selected.
       - exact relevance.
       - exact bare.
       - exact parts.
       - destruct h; try contradiction; exact I. }
     rw -(template_spine_selected_split _ _ _ raw_selected) in blocked. exact blocked.
   + eapply template_generic_application_fix_irrelevant; [|exact raw_selected|exact relevance].
     rw trans_unfold_fix e. reflexivity.
 - intros ready T typed hr. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   eapply template_generic_application_fix_irrelevant.
   + rw trans_unfold_fix e. reflexivity.
   + now rw nth_error_map e0.
   + exact (template_typed_fix_relevance wfΣ hInj hNorm typed e e0 t i).
 (** The eliminators stuck on their matched node are bodyless constant spines,
     which the Template weak head step leaves untouched. *)
 - intros ready T typed hr. quot_stuck_endpoint (template_partial_endpoint_quot_stuck wfΣ hInj hNorm staged_quot_complete (staged_constants_translated wfΣ ds translated)) typed cert IHcert ready wfΣ hNorm hInj.
 - intros ready T typed hr. quot_irrelevant_endpoint (template_partial_endpoint_quot_irrelevant wfΣ hInj hNorm staged_quot_complete (staged_constants_translated wfΣ ds translated)) typed.
 - intros ready T typed hr. exfalso.
   refine (PCUICErasureNormalDeterminism.quot_ind_relevant_absurd wfΣ hNorm hInj _ _ typed hr); eassumption.
 - intros ready T typed hr. quot_irrelevant_endpoint (template_partial_endpoint_quot_irrelevant wfΣ hInj hNorm staged_quot_complete (staged_constants_translated wfΣ ds translated)) typed.
Qed.

Theorem staged_certified_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (ready : template_partial_endpoint_guards (S (csize normal))) T
 (typed : typing Σ Γ t T) (relevant : is_relevant typing Σ Γ T) :
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)).
Proof.
 depelim normal.
 all: try solve [apply template_generic_whnf_leaf; exact I].
 all: try solve [match goal with |- context [trans (tPrim ?q)] => destruct q as [? []] end; apply template_generic_whnf_leaf; exact I].
 - assert (child_ready : template_partial_endpoint_guards (csize normal)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize normal <= S (S (csize normal))). lia. }
   exact (proj1 (staged_certified_neutral_endpoint _ normal child_ready T typed relevant)).
 - apply template_generic_whnf_atomic_spine. exact I.
 - apply template_generic_whnf_atomic_spine. exact I.
 - rw trans_mkApps. apply template_generic_whnf_atomic_spine. exact I.
 (** A lift translates to its code, which is typed at a sort and so relevant. *)
 - change (trans (tUp s s' A)) with (trans A).
   assert (child_ready : template_partial_endpoint_guards (csize normal)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize normal <= S (S (csize normal))). lia. }
   pose proof (code := PCUICErasureNormalDeterminism.up_code_typing typed).
   exact (proj1 (staged_certified_neutral_endpoint _ normal child_ready _ code
     (PCUICErasureNormalDeterminism.sort_relevant wfΣ code))).
 - change (trans (tUp s s' (tInd i u args))) with (trans (tInd i u args)).
   cbn [trans]. rw ?trans_mkApps. apply template_generic_whnf_atomic_spine. exact I.
Qed.

Corollary staged_contracted_endpoint Γ t u
 (trace : template_head_contractions Σ Γ t u) (normal : C.whnf Σ Γ u)
 (ready : template_partial_endpoint_guards (S (csize normal))) T
 (typed : typing Σ Γ u T) (relevant : is_relevant typing Σ Γ T) :
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans u)).
Proof.
 apply (staged_contractions_prefix wfΣ ds translated universes Γ t u trace).
 exact (staged_certified_whnf_endpoint Γ u normal ready T typed relevant).
Qed.
End StagedEndpoints.
