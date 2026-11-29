(* Distributed under the terms of the MIT license. *)
(** Typed source steps for the opaque evaluator's case dispatch. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionExecution TemplateConversionDeltaFreeSoundness
 TemplateConversionPartialProofs TemplateConversionAgreements TemplateConversionEnvironmentModel.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICGlobalEnv PCUICCases PCUICCtxInst PCUICUnivSubst PCUICEquality
 PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICBranchInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
 PCUICComputationalNormalSound PCUICComputationalNormalCertification
 PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.Utils Require Import utils PartialFixpoint.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
From Partial Require Import Util Partial PFix.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
Import ListNotations.
Import TemplateConversionFoundations.TemplateConversionEnvironment
 TemplateConversionFoundations.TemplateConversionTranslation
 TemplateConversionFoundations.TemplateConversionCase
 TemplateConversionSimulations.TemplateConversionSpine
 TemplateConversionAgreements.TemplateConversionSingleton.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module TemplateDeltaFreeCaseSource.
Module D := PCUICDeepNormal.
Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma case_constructor_branch {Γ ci p k inst args brs A md id br}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (branch : nth_error brs k = Some br) :
 ∑ cd, nth_error id.(ind_ctors) k = Some cd ×
 eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ×
 #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
  as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof actual as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 destruct (inversion_tConstruct_decl scrutinee) as [md0 [id0 [cd [constructor consistent]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof (proj1 constructor) as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 destruct branches as [size branches].
 pose proof ((All2i_nth_error branches (proj2 constructor) branch).1) as shape.
 exists cd. split; [exact (proj2 constructor)|]. split; [exact shape|].
 pose proof (ComputationalSoundness.constructor_telescope_typing wfΣ constructor scrutinee) as walk.
 pose proof (ctx_inst_length walk) as count.
 rw context_assumptions_rev /cstr_telescope context_assumptions_app
   !context_assumptions_subst_instance in count.
 pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)) as npars.
 pose proof (eq_context_upto_names_context_assumptions _ _ shape) as fields.
 rw cstr_branch_context_assumptions in fields.
 assert (parameters : md.(ind_npars) = ci.(ci_npar)) by (destruct side; assumption).
 lia.
Qed.

Lemma singleton_data {Γ ci p c brs A md id cd br}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (irrelevant : id.(ind_relevance) = Irrelevant)
 (elimination : id.(ind_kelim) = Some IntoAny)
 (constructors : id.(ind_ctors) = [cd]) (branches : brs = [br]) :
 D.irrelevant_case_data Σ Γ ci p c brs.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
  as [ps [md0 [id0 [actual [returned [scrutinee [side branchTyping]]]]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof actual as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 assert (sort : p.(psort) = ps) by (destruct side; assumption).
 subst ps.
 refine {| D.ic_mdecl := md; D.ic_idecl := id; D.ic_cdecl := cd;
   D.ic_branch := br; D.ic_declared := declared; D.ic_relevance := irrelevant;
   D.ic_one_constructor := constructors; D.ic_one_branch := branches |}.
 - intro s. rw elimination. reflexivity.
 - constructor; destruct side; assumption.
 - destruct branchTyping as [count branchTyping].
   assert (ctor : nth_error id.(ind_ctors) 0 = Some cd) by (rw constructors; reflexivity).
   assert (selected : nth_error brs 0 = Some br) by (rw branches; reflexivity).
   exact (All2i_nth_error branchTyping ctor selected).1.
Defined.

Lemma result_singleton {Γ ci p c brs A}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (data : D.irrelevant_case_data Σ Γ ci p c brs)
 (fields : constructor_fields_are_proofs data.(D.ic_cdecl) = true)
 (guard : Σ ⨾ D.ic_context data ⊢ D.ic_left data ≡ D.ic_right data :
    tSort p.(psort)) :
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some (trans (D.ic_reduct data))).
Proof.
 pose proof (ComputationalSoundness.irrelevant_iota_step_comparison_sound
   wfΣ data fields guard typed) as converted.
 apply sq. exists (D.ic_reduct data). split; [reflexivity|].
 split; [exact (snd (conv_typing wfΣ _ _ _ _ converted))|exact converted].
Qed.

Lemma iota_raw_substitution {Γ ci p k inst args brs A md id cd br rawmd fields values}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
 template_fields_context ci.(ci_ind) p.(puinst) rawmd rawcd (map trans p.(pparams))
   (map decl_name br.(bcontext)) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) (map trans args)) = Some values ->
 Ast.subst0 values (trans br.(bbody)) = trans (iota_red ci.(ci_npar) p args br).
Proof.
 intros rawcd computed_fields computed_values.
 destruct (case_constructor_branch typed declared branch) as [cd0 [selected [shape arity]]].
 assert (same : cd0 = cd) by congruence. subst cd0.
 destruct (ComputationalSoundness.annotated_case_parts typed)
  as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof actual as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 pose proof (template_case_parameters wfΣ declared side) as parameters.
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
 { destruct side. assumption. }
 rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape)
   in computed_fields.
 injection computed_fields as <-. rw -map_skipn in computed_values.
 destruct (template_iota_substitution ci.(ci_npar) p br args arity)
   as [source_values [computed reduct]].
 rw computed in computed_values. injection computed_values as <-. exact reduct.
Qed.

Context (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Lemma result_iota {Γ ci p k inst args brs A md id br}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (instances : (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true) :
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A
  (Some (trans (iota_red ci.(ci_npar) p args br))).
Proof.
 destruct (case_constructor_branch typed declared branch) as [cd [selected [shape arity]]].
 rw template_universes_instance_eqb in instances. injection instances as instances.
 pose proof (ComputationalSoundness.iota_step_comparison_injective wfΣ hNorm hInj
   declared relevant branch arity typed) as converted.
 apply sq. exists (iota_red ci.(ci_npar) p args br).
 split; [reflexivity|]. split; [exact (snd (conv_typing wfΣ _ _ _ _ converted))|exact converted].
Qed.
(** The lemmas suffixed [_generic] are stated for any call invariant [P] whose weak
    head answers preserve the source ([head_call]).  The unsuffixed lemmas are
    their instances at the invariant of the opaque evaluator
    ([TemplateDeltaFreeSource.call_invariant]); the oracle evaluator uses the
    generic statements at its own invariant. *)
Section Calls.
Context {declarations : Ast.Env.global_declarations}
 (P : forall q, template_response q -> Prop)
 (head_call : forall Γ source A answer,
   Σ ⨾ Γ ⊢ source : A -> is_relevant typing Σ Γ A -> answer <> None ->
   TemplateDeltaFreeSource.under P (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
   TemplateDeltaFreeSource.result (Σ:=Σ) Γ source A answer).

Lemma under_iota_reduct_generic {Γ ci p k inst args brs A md id br raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (instances : (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true) :
 TemplateDeltaFreeSource.under P
  (TemplatePartial.call_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
   (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
Proof.
 intro execution.
 destruct (case_constructor_branch typed declared branch) as [cd [selected [shape arity]]].
 rw template_universes_instance_eqb in instances. injection instances as instances.
 pose proof (ComputationalSoundness.iota_step_comparison_injective wfΣ hNorm hInj
   declared relevant branch arity typed) as converted.
 eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact converted|].
 apply head_call.
 - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
 - exact relevant_result.
 - discriminate.
 - exact execution.
Qed.

Lemma under_iota_values_generic {Γ ci p k inst args brs A md id cd br rawmd fields values raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (instances : (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
 template_fields_context ci.(ci_ind) p.(puinst) rawmd rawcd (map trans p.(pparams))
   (map decl_name br.(bcontext)) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) (map trans args)) = Some values ->
 TemplateDeltaFreeSource.under P
  (TemplatePartial.call_whnf (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
  (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
Proof.
 intros rawcd computed_fields computed_values execution.
 pose proof (iota_raw_substitution typed declared constructor branch block
    computed_fields computed_values) as erased.
 rw erased in execution.
 exact (under_iota_reduct_generic typed relevant_result declared relevant branch instances execution).
Qed.

(** Typing already supplies the agreement needed by the iota conversion.
    This form also covers the runtime's masked instance guard. *)
Lemma under_iota_values_typed_generic {Γ ci p k inst args brs A md id cd br rawmd fields values raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
 template_fields_context ci.(ci_ind) p.(puinst) rawmd rawcd (map trans p.(pparams))
   (map decl_name br.(bcontext)) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) (map trans args)) = Some values ->
 TemplateDeltaFreeSource.under P
  (TemplatePartial.call_whnf (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
  (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
Proof.
 intros rawcd computed_fields computed_values execution.
 pose proof (iota_raw_substitution typed declared constructor branch block
   computed_fields computed_values) as erased.
 rw erased in execution.
 destruct (case_constructor_branch typed declared branch) as [cd' [selected [shape arity]]].
 pose proof (ComputationalSoundness.iota_step_comparison_injective wfΣ hNorm hInj
   declared relevant branch arity typed) as converted.
 eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact converted|].
 apply head_call.
 - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
 - exact relevant_result.
 - discriminate.
 - exact execution.
Qed.

Lemma under_singleton_finish_generic {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (data : D.irrelevant_case_data Σ Γ ci p c brs)
 (proofs : constructor_fields_are_proofs data.(D.ic_cdecl) = true)
 (guard : Σ ⨾ D.ic_context data ⊢ D.ic_left data ≡ D.ic_right data :
    tSort p.(psort)) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind)
   #|data.(D.ic_mdecl).(ind_bodies)| #|data.(D.ic_mdecl).(ind_params)|
   (Instance.of_level_instance (abstract_instance data.(D.ic_mdecl).(ind_universes))) data.(D.ic_cdecl) in
 let fields := trans_local (inst_case_branch_context p data.(D.ic_branch)) in
 TemplateDeltaFreeSource.under P
  (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf (trans_local Γ)
   ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)
   rawcd (template_erased_branch data.(D.ic_branch)) fields) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
Proof.
 intros rawcd fields execution.
 destruct (template_singleton_reduct_trans data) as [values [computed reduct]].
 rw template_singleton_branch_context in computed.
 unfold TemplatePartial.p_singleton_finish in execution.
 change (template_context_values fields
   (List.rev (template_make_projections ci (template_erased_predicate p) (trans c)
    (map TemplateBasicAst.decl_name rawcd.(Ast.Env.cstr_args)) #|fields| fields)) =
   Some (map trans values)) in computed.
 rw computed in execution. cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch] in execution.
 unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal in execution.
 rw reduct in execution.
 destruct (eqb_template_term (trans (D.ic_reduct data))
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))).
 - depelim execution. apply TemplateDeltaFreeSource.result_refl. exact typed.
 - pose proof (ComputationalSoundness.irrelevant_iota_step_comparison_sound
    wfΣ data proofs guard typed) as converted.
   eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact converted|].
   apply head_call.
   + exact (snd (conv_typing wfΣ _ _ _ _ converted)).
   + exact relevant_result.
   + discriminate.
   + exact execution.
Qed.

Context (translated : template_environment_view Σ declarations).
Context (compare_call : forall Δ X Y s,
 typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
 TemplateDeltaFreeSource.under P (TemplatePartial.compare (trans_local Δ) (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) (trans X) (trans Y)) (Some true) ->
 ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥).

Lemma under_singleton_case_generic {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (data : D.irrelevant_case_data Σ Γ ci p c brs) :
 TemplateDeltaFreeSource.under P
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
Proof.
 intro execution.
 destruct (template_view_eliminable _ _ translated ci.(ci_ind) _ _ data.(D.ic_declared)
   (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed data.(D.ic_declared)))
  as [rawmd [rawid [[block metadata] lookup]]].
 pose proof (f_equal (map template_erased_branch) data.(D.ic_one_branch)) as raw_branches. cbn in raw_branches.
 unfold TemplatePartial.p_case_step in execution.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
 rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) data.(D.ic_relevance)
  (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
  data.(D.ic_one_constructor) raw_branches (template_singleton_permission data rawid metadata) in execution.
 cbn [map Ast.pinvert template_erased_predicate TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
 rw (template_singleton_motive_application wfΣ data typed block metadata) in execution.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch] in execution.
 rw (template_singleton_branch_application wfΣ data typed block metadata) in execution.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
 destruct (TemplateDeltaFreeSource.under_bind_inv _ _ _ _ execution)
  as [guard [compared continued]].
 destruct guard as [accepted|]; [|depelim continued].
 rw template_constructor_proof_fields in continued.
 destruct (constructor_fields_are_proofs data.(D.ic_cdecl)) eqn:fields;
 destruct accepted; cbn in continued.
 - assert (called : TemplateDeltaFreeSource.under P (TemplatePartial.compare
     (trans_local (D.ic_context data)) (Ast.tSort Sort.type0)
     (Sort.super Sort.type0) (trans (D.ic_left data)) (trans (D.ic_right data))) (Some true)).
   { unfold TemplatePartial.p_compare_types in compared.
     unfold TemplateSyntaxSharing.shared_lift, TemplateSyntaxSharing.syntax_equal in compared.
     rw -(template_singleton_context_trans data) trans_local_length -trans_lift in compared.
     exact compared. }
   destruct (ComputationalCertification.certification_case_data_typing_from_source wfΣ data typed)
     as [scrutinee [irrelevant [checked [local [left right]]]]].
   destruct (compare_call _ _ _ _ left right called) as [converted].
   eapply (under_singleton_finish_generic typed relevant_result data fields converted).
   cbn zeta. rw -template_singleton_branch_context.
   rw raw_branches. exact continued.
 - depelim continued. rw -raw_branches. apply TemplateDeltaFreeSource.result_refl.
   change (typing Σ Γ (tCase ci p c brs) A). exact typed.
 - depelim continued. rw -raw_branches. apply TemplateDeltaFreeSource.result_refl.
   change (typing Σ Γ (tCase ci p c brs) A). exact typed.
 - depelim continued. rw -raw_branches. apply TemplateDeltaFreeSource.result_refl.
   change (typing Σ Γ (tCase ci p c brs) A). exact typed.
Qed.

Lemma under_relevant_case_generic {Γ ci p c brs A md id raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant) :
 TemplateDeltaFreeSource.under P
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
Proof.
 intro execution.
 destruct (template_view_eliminable _ _ translated ci.(ci_ind) md id declared
   (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
  as [rawmd [rawid [[block metadata] lookup]]].
 unfold TemplatePartial.p_case_step in execution.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
 rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) relevant in execution.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
 destruct (TemplateDeltaFreeSource.under_bind_inv _ _ _ _ execution)
  as [head [reduced continued]].
 destruct head as [head|]; [|depelim continued].
 destruct (ComputationalSoundness.annotated_case_parts typed)
  as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
 destruct (head_call Γ c _ (Some head) scrutinee
  (template_case_scrutinee_relevant wfΣ hInj hNorm declared relevant typed scrutinee)
  ltac:(discriminate) reduced) as [[target [erased [checked converted]]]].
 injection erased as ->.
 assert (outer : convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p target brs) A).
 { eapply (ComputationalSoundness.case_scrutinee_comparison_sound wfΣ typed).
   intros T checked_c. exact (PCUICNormalSound.conversion_retype wfΣ converted checked_c). }
 eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact outer|].
 pose proof (snd (conv_typing wfΣ _ _ _ _ outer)) as typed_target.
 destruct (AstUtils.decompose_app (trans target)) as [head args] eqn:decomposed.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind option_map] in continued. destruct head; cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind option_map] in continued;
  try solve [depelim continued; apply TemplateDeltaFreeSource.result_refl; exact typed_target].
 destruct (eqb_spec ind ci.(ci_ind)) as [same|different];
  [subst ind|cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind option_map] in continued; depelim continued].
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind option_map] in continued.
 lazymatch type of continued with
 | context[template_masked_compare ?univ ?ind ?left ?right] =>
   destruct (template_masked_compare univ ind left right) as [[|]|] eqn:instances
 end;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind option_map] in continued;
 try solve [depelim continued].
 destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_constructor_inv
  wfΣ hInj hNorm checked decomposed) as [source_args [shape source_arguments]].
 subst target. rw -source_arguments in continued.
 rw nth_error_map in continued.
 destruct (nth_error brs idx) as [br|] eqn:branch; cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind option_map] in continued;
  [|depelim continued].
 rw (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
  nth_error_map in continued.
 destruct (nth_error id.(ind_ctors) idx) as [cd|] eqn:constructor;
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind option_map] in continued; [|depelim continued].
 lazymatch type of continued with
 | context[template_fields_context ?i ?instance ?m ?constructor ?params ?names] =>
   destruct (template_fields_context i instance m constructor params names)
     as [fields|] eqn:computed_fields
 end;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind option_map] in continued;
 [|depelim continued].
 lazymatch type of continued with
 | context[template_context_values ?fields ?args] =>
   destruct (template_context_values fields args) as [values|] eqn:computed_values
 end;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind option_map] in continued;
 [|depelim continued].
 exact (under_iota_values_typed_generic typed_target relevant_result declared relevant constructor branch block
   computed_fields computed_values continued).
Qed.

Lemma under_case_generic {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A) :
 TemplateDeltaFreeSource.under P
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
Proof.
 intro execution.
 destruct (ComputationalSoundness.annotated_case_parts typed)
  as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
 destruct id.(ind_relevance) eqn:relevance;
  try solve [exact (under_relevant_case_generic typed relevant_result declared relevance execution)].
 destruct (template_view_eliminable _ _ translated ci.(ci_ind) md id declared
   (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
  as [rawmd [rawid [[block metadata] lookup]]].
 destruct id.(ind_ctors) as [|cd [|cd2 ctors]] eqn:constructors;
 destruct brs as [|br [|br2 brs]];
 try solve [
  unfold TemplatePartial.p_case_step in execution;
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;
  rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) relevance
   (template_translated_inductive_constructors _ _ _ _ _ _ metadata) constructors in execution;
  cbn [map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;
  depelim execution; apply TemplateDeltaFreeSource.result_refl; exact typed].
 destruct rawid.(Ast.Env.ind_kelim) eqn:elimination;
 try solve [
  unfold TemplatePartial.p_case_step in execution;
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;
  rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) relevance
   (template_translated_inductive_constructors _ _ _ _ _ _ metadata) constructors in execution;
  cbn [map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;
  rw elimination in execution;
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;
  depelim execution; apply TemplateDeltaFreeSource.result_refl; exact typed].
 assert (allowed : id.(ind_kelim) = Some IntoAny).
 { pose proof (template_translated_elimination _ _ _ _ _ _ metadata) as allowed.
   now rw elimination in allowed. }
 pose (data := singleton_data typed declared relevance allowed constructors eq_refl).
 exact (under_singleton_case_generic typed relevant_result data execution).
Qed.

End Calls.

Section Reference.
Context {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}.

Lemma under_iota_reduct {Γ ci p k inst args brs A md id br raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (instances : (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true) :
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.call_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
   (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
Proof. intros; eapply under_iota_reduct_generic with (P := TemplateDeltaFreeSource.call_invariant declarations); first [exact (TemplateDeltaFreeSource.under_head_call declarations)|exact under_compare_call|eassumption]. Qed.

Lemma under_iota_values {Γ ci p k inst args brs A md id cd br rawmd fields values raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (instances : (template_universes Σ).(template_instance_compare) inst p.(puinst) = Some true) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
 template_fields_context ci.(ci_ind) p.(puinst) rawmd rawcd (map trans p.(pparams))
   (map decl_name br.(bcontext)) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) (map trans args)) = Some values ->
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.call_whnf (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
  (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
Proof. intros; eapply under_iota_values_generic with (P := TemplateDeltaFreeSource.call_invariant declarations); first [exact (TemplateDeltaFreeSource.under_head_call declarations)|exact under_compare_call|eassumption]. Qed.

Lemma under_iota_values_typed {Γ ci p k inst args brs A md id cd br rawmd fields values raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k inst args) brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
   #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd in
 template_fields_context ci.(ci_ind) p.(puinst) rawmd rawcd (map trans p.(pparams))
   (map decl_name br.(bcontext)) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) (map trans args)) = Some values ->
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.call_whnf (trans_local Γ) (Ast.subst0 values (trans br.(bbody)))) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ
  (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) A (Some raw).
Proof. intros; eapply under_iota_values_typed_generic with (P := TemplateDeltaFreeSource.call_invariant declarations); first [exact (TemplateDeltaFreeSource.under_head_call declarations)|exact under_compare_call|eassumption]. Qed.

Lemma under_singleton_finish {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (data : D.irrelevant_case_data Σ Γ ci p c brs)
 (proofs : constructor_fields_are_proofs data.(D.ic_cdecl) = true)
 (guard : Σ ⨾ D.ic_context data ⊢ D.ic_left data ≡ D.ic_right data :
    tSort p.(psort)) :
 let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind)
   #|data.(D.ic_mdecl).(ind_bodies)| #|data.(D.ic_mdecl).(ind_params)|
   (Instance.of_level_instance (abstract_instance data.(D.ic_mdecl).(ind_universes))) data.(D.ic_cdecl) in
 let fields := trans_local (inst_case_branch_context p data.(D.ic_branch)) in
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf (trans_local Γ)
   ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)
   rawcd (template_erased_branch data.(D.ic_branch)) fields) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
Proof. intros; eapply under_singleton_finish_generic with (P := TemplateDeltaFreeSource.call_invariant declarations); first [exact (TemplateDeltaFreeSource.under_head_call declarations)|exact under_compare_call|eassumption]. Qed.

Context (translated : template_environment_view Σ declarations).
Context (guard_sound : forall Δ X Y s,
 typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
 template_execution_call (@template_split_body declarations (template_universes Σ) backend)
  (request_compare (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans X) (trans Y)) (Some true) ->
 ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥).

Lemma under_compare_call Δ X Y s :
 typing Σ Δ X (tSort s) -> typing Σ Δ Y (tSort s) ->
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.compare (trans_local Δ) (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) (trans X) (trans Y)) (Some true) ->
 ∥ convSpec0 typing Σ Δ X Y (tSort s) ∥.
Proof.
 intros left right compared. apply (guard_sound _ _ _ _ left right).
 unfold TemplatePartial.compare in compared.
 exact (TemplateDeltaFreeSource.under_reference_call declarations
   (request_compare (trans_local Δ) (Ast.tSort Sort.type0)
    (Sort.super Sort.type0) (trans X) (trans Y)) (Some true) compared).
Qed.

Lemma under_singleton_case {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (data : D.irrelevant_case_data Σ Γ ci p c brs) :
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
Proof. intros; eapply under_singleton_case_generic with (P := TemplateDeltaFreeSource.call_invariant declarations); first [exact (TemplateDeltaFreeSource.under_head_call declarations)|exact under_compare_call|eassumption]. Qed.

Lemma under_relevant_case {Γ ci p c brs A md id raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant) :
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
Proof. intros; eapply under_relevant_case_generic with (P := TemplateDeltaFreeSource.call_invariant declarations); first [exact (TemplateDeltaFreeSource.under_head_call declarations)|exact under_compare_call|eassumption]. Qed.

Lemma under_case {Γ ci p c brs A raw}
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : A)
 (relevant_result : is_relevant typing Σ Γ A) :
 TemplateDeltaFreeSource.under (TemplateDeltaFreeSource.call_invariant declarations)
  (TemplatePartial.p_case_step declarations (template_universes Σ)
   TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
   (trans_local Γ) ci (template_erased_predicate p) (trans c)
   (map template_erased_branch brs)) (Some raw) ->
 TemplateDeltaFreeSource.result (Σ := Σ) Γ (tCase ci p c brs) A (Some raw).
Proof. intros; eapply under_case_generic with (P := TemplateDeltaFreeSource.call_invariant declarations); first [exact (TemplateDeltaFreeSource.under_head_call declarations)|exact under_compare_call|eassumption]. Qed.

End Reference.
End Source.
End TemplateDeltaFreeCaseSource.
