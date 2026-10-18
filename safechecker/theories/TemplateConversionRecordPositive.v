(* Distributed under the terms of the MIT license. *)
(** Acceptance soundness for dependent record observations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICConstructorObserver PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionBinders
 TemplateConversionReadiness TemplateConversionPositive TemplateConversionRecord.

From MetaRocq.PCUIC Require Import PCUICProjectionConversion PCUICSubslet.

Lemma template_finite_prefix_sq {X} (R : nat -> X -> Type) xs k
 (prefix : forall j x, j < k -> nth_error xs j = Some x -> ∥ R j x ∥) :
 ∥ forall j x, j < k -> nth_error xs j = Some x -> R j x ∥.
Proof.
 induction k as [|k ih].
 - sq. intros j x bounded selected. lia.
 - destruct (ih ltac:(intros j x bounded selected; exact (prefix j x ltac:(lia) selected))) as [previous].
   destruct (nth_error xs k) as [x|] eqn:selected.
   + destruct (prefix k x ltac:(lia) selected) as [current]. sq.
     intros j y bounded lookup. destruct (lt_dec j k) as [before|last].
     * exact (previous j y before lookup).
     * assert (same : j = k) by lia. subst j. rw selected in lookup. injection lookup as <-. exact current.
   + sq. intros j y bounded lookup. destruct (lt_dec j k) as [before|last].
     * exact (previous j y before lookup).
     * assert (same : j = k) by lia. subst j. rw selected in lookup. discriminate.
Qed.

Lemma template_compare_fields_positive_trace {X} (check : nat -> option bool) k (fields : list X)
 (computed : template_compare_fields check k fields = Some true) :
 forall j x, nth_error fields j = Some x -> check (k + j)%nat = Some true.
Proof.
 induction fields as [|x fields ih] in k, computed |- *; intros j y selected.
 - destruct j; discriminate.
 - cbn [template_compare_fields] in computed.
   destruct (check k) as [accepted|] eqn:checked; [|discriminate].
   destruct accepted; [|discriminate].
   destruct j as [|j].
   + cbn in selected. injection selected as <-. now rw Nat.add_0_r.
   + change (nth_error fields j = Some y) in selected.
     rw Nat.add_succ_r. exact (ih (S k) computed j y selected).
Qed.

Section RecordFieldAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {Γ ind md id cd inst params t u}
 (declared : declared_constructor Σ (ind, 0) md id cd)
 (projections : on_projections md ind.(inductive_mind) ind.(inductive_ind) id id.(ind_indices) cd)
 (instance : consistent_instance_ext Σ md.(ind_universes) inst)
 (left : typing Σ Γ t (tInd ind inst params))
 (right : typing Σ Γ u (tInd ind inst params))
 (count : #|params| = md.(ind_npars))
 (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance inst md.(ind_params)))).
Variable infer : Ast.Env.context -> Ast.term -> option Ast.term.
Variable sort_of : Ast.Env.context -> Ast.term -> option sort.
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Hypothesis readers : forall Δ a A raw, typing Σ Δ a A ->
 infer (trans_local Δ) (trans a) = Some raw -> ∥ template_reader_origin Σ Δ a raw ∥.
Hypothesis sorts : forall Δ a A s, typing Σ Δ a A ->
 sort_of (trans_local Δ) (trans a) = Some s -> ∥ typing Σ Δ a (tSort s) ∥.
Hypothesis terms : forall Δ A s a b,
 typing Σ Δ A (tSort s) -> typing Σ Δ a A -> typing Σ Δ b A ->
 compare (trans_local Δ) (trans A) s (trans a) (trans b) = Some true ->
 ∥ cumulSpec0 typing Σ Δ Conv a b A ∥.

Theorem template_record_field_accepts {k pd}
 (selected : nth_error id.(ind_projs) k = Some pd)
 (prefix : forall j previous, j < k -> nth_error id.(ind_projs) j = Some previous ->
   ∥ ∑ A, cumulSpec0 typing Σ Γ Conv
     (template_record_projection ind md inst params t j previous)
     (template_record_projection ind md inst params u j previous) A ∥)
 (computed : template_record_field_operation infer sort_of compare (trans_local Γ)
   ind md.(ind_npars) (trans t) (trans u) k = Some true) :
 ∥ ∑ A, cumulSpec0 typing Σ Γ Conv
   (template_record_projection ind md inst params t k pd)
   (template_record_projection ind md inst params u k pd) A ∥.
Proof.
 assert (observations : ∥ forall j previous, j < k -> nth_error id.(ind_projs) j = Some previous ->
   cumulSpec0 typing Σ Γ Conv
     (template_record_projection ind md inst params t j previous)
     (template_record_projection ind md inst params u j previous)
     (subst0 (t :: List.rev params) previous.(proj_type)@[inst]) ∥).
 { apply template_finite_prefix_sq. intros j previous before found.
   destruct (prefix j previous before found) as [[A compared]]. sq.
   eapply conv_retarget; [exact compared|].
   assert (projection : declared_projection Σ (mkProjection ind md.(ind_npars) j) md id cd previous)
     by exact (conj declared (conj found eq_refl)).
   exact (declared_projection_typing (wfΣ := wfΣ) projection left count parameters). }
 destruct observations as [observations].
 assert (projection : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd)
   by exact (conj declared (conj selected eq_refl)).
 pose proof (left_canonical := declared_projection_typing (wfΣ := wfΣ) projection left count parameters).
 unfold template_record_field_operation in computed.
 change (infer (trans_local Γ) (Ast.tProj (mkProjection ind md.(ind_npars) k) (trans t))) with
   (infer (trans_local Γ) (trans (template_record_projection ind md inst params t k pd))) in computed.
 destruct (infer (trans_local Γ) (trans (template_record_projection ind md inst params t k pd)))
   as [rawF|] eqn:read; [|discriminate].
 destruct (readers _ _ _ _ left_canonical read) as [[F [erasedF typedF]]].
 pose proof (right_at_F := template_record_field_retyping (wfΣ := wfΣ) declared projections instance left right count parameters
   selected observations typedF).
 rw -erasedF in computed.
 destruct (sort_of (trans_local Γ) (trans F)) as [s|] eqn:read_sort; [|discriminate].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedF) as [sf sortedF].
 destruct (sorts _ _ _ _ sortedF read_sort) as [readF].
 change (compare (trans_local Γ) (trans F) s
   (trans (template_record_projection ind md inst params t k pd))
   (trans (template_record_projection ind md inst params u k pd)) = Some true) in computed.
 destruct (terms _ _ _ _ _ readF typedF right_at_F computed) as [converted].
 sq. now exists F.
Qed.


Theorem template_record_loop_accepts (record : eta_record id = true)
 (computed : template_compare_fields
   (template_record_field_operation infer sort_of compare (trans_local Γ)
     ind md.(ind_npars) (trans t) (trans u)) 0 id.(ind_projs) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst params) ∥.
Proof.
 pose proof (trace := template_compare_fields_positive_trace _ _ _ computed).
 refine ((proj1 (template_record_fields_correct wfΣ declared record left right _ _ _ computed)) eq_refl).
 intros k pd selected prefix b checked.
 pose proof (accepted := trace k pd selected). cbn in accepted.
 rw accepted in checked. injection checked as <-.
 split; [intro trivial|reflexivity].
 exact (template_record_field_accepts selected prefix accepted).
Qed.
End RecordFieldAcceptance.

Lemma template_assumptions_map_terms (f : nat -> Ast.term -> Ast.term) ctx start :
 template_assumptions (mapi_rec (fun k d => TemplateBasicAst.map_decl (f k) d) ctx start) =
 template_assumptions ctx.
Proof.
 induction ctx as [|[na [b|] A] ctx ih] in start |- *;
   cbn [mapi_rec TemplateBasicAst.map_decl template_assumptions]; now rw ?ih.
Qed.

Lemma template_translated_eta_record kn ninds npars inst id rawid
 (translated : trans_one_ind_body kn ninds npars inst id = Some rawid) :
 template_eta_record rawid = eta_record id.
Proof.
 unfold trans_one_ind_body in translated.
 destruct id.(ind_kelim); [|discriminate]. injection translated as <-.
 unfold template_eta_record, eta_record.
 cbn. destruct id.(ind_ctors) as [|cd [|cd' ctors]]; try reflexivity.
 destruct id.(ind_indices) as [|d indices]; [|reflexivity].
 change (Nat.eqb #|map trans_projection_body id.(ind_projs)|
   (template_assumptions (abstract_block_context kn ninds npars inst (trans_local cd.(cstr_args)))) =
   Nat.eqb #|id.(ind_projs)| (context_assumptions cd.(cstr_args))).
 rw length_map.
 unfold abstract_block_context, mapi.
 rw template_assumptions_map_terms trans_context_assumptions. reflexivity.
Qed.

Section TypedRecordLoop.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {Γ ind md id cd inst params t u}
 (declared : declared_constructor Σ (ind, 0) md id cd)
 (record : eta_record id = true)
 (left : typing Σ Γ t (tInd ind inst params))
 (right : typing Σ Γ u (tInd ind inst params)).
Variable infer : Ast.Env.context -> Ast.term -> option Ast.term.
Variable sort_of : Ast.Env.context -> Ast.term -> option sort.
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Hypothesis readers : forall Δ a A raw, typing Σ Δ a A ->
 infer (trans_local Δ) (trans a) = Some raw -> ∥ template_reader_origin Σ Δ a raw ∥.
Hypothesis sorts : forall Δ a A s, typing Σ Δ a A ->
 sort_of (trans_local Δ) (trans a) = Some s -> ∥ typing Σ Δ a (tSort s) ∥.
Hypothesis terms : forall Δ A s a b,
 typing Σ Δ A (tSort s) -> typing Σ Δ a A -> typing Σ Δ b A ->
 compare (trans_local Δ) (trans A) s (trans a) (trans b) = Some true ->
 ∥ cumulSpec0 typing Σ Δ Conv a b A ∥.

Theorem template_record_loop_typed_accepts
 (computed : template_compare_fields
   (template_record_field_operation infer sort_of compare (trans_local Γ)
     ind md.(ind_npars) (trans t) (trans u)) 0 id.(ind_projs) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst params) ∥.
Proof.
 destruct id.(ind_projs) as [|pd fields] eqn:projection_fields.
 - apply (proj2 (template_record_conversion_fields_iff wfΣ declared record left right)).
   intros k pd selected. rw projection_fields in selected. destruct k; discriminate.
 - assert (projection : declared_projection Σ (mkProjection ind md.(ind_npars) 0) md id cd pd)
     by (split; [exact declared|split; [now rw projection_fields|reflexivity]]).
   destruct (on_declared_projection (wfΣ := wfΣ) projection) as [[_ _] [[[_ projections] _] _]].
   pose proof (instance := annotated_scrutinee_instance (wfΣ := wfΣ) (proj1 declared) left).
   destruct (eta_record_inv record) as [ctor [constructors [no_indices rest]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [s sorted].
   pose proof (count := record_params_length wfΣ (proj1 declared) no_indices sorted).
   rw (onNpars (on_declared_inductive (wfΣ := wfΣ) (proj1 declared)).1) in count.
   pose proof (parameters := declared_observer_inductive_walk (wfΣ := wfΣ) (proj1 declared) left).
   rw /ind_telescope no_indices /app_context /= in parameters.
   rw -projection_fields in computed.
   exact (template_record_loop_accepts wfΣ declared projections instance left right count parameters
     infer sort_of compare readers sorts terms record computed).
Qed.
End TypedRecordLoop.
