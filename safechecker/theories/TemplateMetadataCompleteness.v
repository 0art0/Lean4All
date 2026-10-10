(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Fuel bounds for checking annotated metadata *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst
  PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICAnnotatedProjection PCUICWfUniverses PCUICEquality PCUICCases PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalForms.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch
  TemplateAnnotationCompleteness.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** A bound applies to every larger fuel value and every certificate for the
    input context. Recursive calls can therefore share one fuel budget. *)
Definition eventually (P : nat -> Type) : Type :=
  {bound : nat & forall fuel, bound <= fuel -> P fuel}.

Lemma eventually_pair P Q : eventually P -> eventually Q ->
    eventually (fun fuel => P fuel * Q fuel).
Proof.
  intros [n hp] [m hq]. exists (Nat.max n m). intros fuel enough.
  split; [apply hp|apply hq]; lia.
Qed.

Lemma eventually_all {X} (P : X -> nat -> Type) xs :
    All (fun x => eventually (P x)) xs -> eventually (fun fuel => All (fun x => P x fuel) xs).
Proof.
  induction 1 as [|x xs hx tail ih].
  - exists 0. intros. constructor.
  - destruct (eventually_pair (P x) (fun fuel => All (fun x => P x fuel) xs) hx ih)
      as [bound success].
    exists bound. intros fuel enough. destruct (success fuel enough) as [head rest].
    now constructor.
Qed.

Lemma from_some_success {X Y : Type} reading next (value : X)
    (found : reading = Some value)
    (complete : forall proof, {result : Y & next value proof = Some result}) :
    {result : Y & from_some reading next = Some result}.
Proof.
  destruct reading as [present|]; [|discriminate found].
  injection found as equal. subst present. exact (complete eq_refl).
Qed.

Record validation_settings {cf : checker_flags} (Σ : global_env_ext) := {
  validation_environment : wf Σ;
  validation_injectivity : Property1 Σ;
  validation_normalization : TypingCertificates.DeepNormalizationIn Σ;
  validation_comparison_injectivity : DeclarativeComparisonInjectivity Σ;
  validation_normalizer : normalization_function (Σ := Σ);
  validation_conversion_budget : nat;
  validation_head_fuel : nat;
  (** the sort reader answers at the configured fuel: the one assumption the
      completeness theory makes about the reader, see [SortReaderComplete] *)
  validation_reading : SortReaderComplete (sq validation_environment)
    (sq validation_injectivity) validation_normalizer validation_head_fuel;
  validation_guard : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}
}.

Arguments validation_environment {cf Σ} _.
Arguments validation_injectivity {cf Σ} _.
Arguments validation_normalization {cf Σ} _.
Arguments validation_comparison_injectivity {cf Σ} _.
Arguments validation_normalizer {cf Σ} _.
Arguments validation_conversion_budget {cf Σ} _.
Arguments validation_head_fuel {cf Σ} _.
Arguments validation_reading {cf Σ} _ _ _ _.
Arguments validation_guard {cf Σ} _ _ _ _.

Definition configured_validation {cf : checker_flags} {Σ} (settings : validation_settings Σ) :=
  validate_annotations (sq settings.(validation_environment))
    (sq settings.(validation_injectivity))
    (sq settings.(validation_normalization)) (sq settings.(validation_comparison_injectivity))
    settings.(validation_normalizer) settings.(validation_conversion_budget)
    settings.(validation_head_fuel) settings.(validation_guard).

Definition eventually_validated {cf : checker_flags} Σ Γ t : Type :=
  forall settings : validation_settings Σ,
    eventually (fun fuel => validation_available (configured_validation settings fuel) Γ t).

Definition eventually_validated_judgment {cf : checker_flags} Σ Γ (j : judgment) : Type :=
  eventually_validated Σ Γ j.(j_typ) *
    option_default (eventually_validated Σ Γ) j.(j_term) unit.

Lemma judgment_eventual {cf : checker_flags} {Σ Γ j} :
    lift_typing_conj (typing Σ) (fun Γ t A => eventually_validated Σ Γ t) Γ j ->
    eventually_validated_judgment Σ Γ j.
Proof.
  destruct j as [[t|] A s rel]; intros [term_info [u [type_info conditions]]];
    split; cbn in *; try exact type_info.2; [exact term_info.2|exact tt].
Qed.

Lemma context_eventual {cf : checker_flags} {Σ Γ Δ}
    (ready : All_local_rel (eventually_validated_judgment Σ) Γ Δ)
    (settings : validation_settings Σ) :
    eventually (fun fuel => All_local_rel
      (judgment_validation_ready (configured_validation settings fuel)) Γ Δ).
Proof.
  induction ready as [|Δ na sd A tail ih available|Δ na sd b A tail ih available].
  - exists 0. intros. constructor.
  - destruct available as [type_ready unused].
    destruct (eventually_pair _ _ ih (type_ready settings)) as [bound success].
    exists bound. intros fuel enough. destruct (success fuel enough) as [rest head].
    constructor; [exact rest|exact (head, tt)].
  - destruct available as [type_ready body_ready].
    destruct (eventually_pair _ _ ih
      (eventually_pair _ _ (type_ready settings) (body_ready settings))) as [bound success].
    exists bound. intros fuel enough. destruct (success fuel enough) as [rest [ht hb]].
    constructor; [exact rest|exact (ht, hb)].
Qed.

Lemma arguments_eventual {cf : checker_flags} {Σ Γ args Δ}
    (typed : ctx_inst (fun Γ t A => typing Σ Γ t A * eventually_validated Σ Γ t) Γ args Δ)
    (settings : validation_settings Σ) :
    eventually (fun fuel => All (validation_available (configured_validation settings fuel) Γ) args).
Proof.
  induction typed as [|na sd A a args Δ [ha available] tail ih|na sd b A args Δ tail ih].
  - exists 0. intros. constructor.
  - destruct (eventually_pair _ _ (available settings) ih) as [bound success].
    exists bound. intros fuel enough. destruct (success fuel enough) as [head rest].
    now constructor.
  - exact ih.
Qed.

Lemma sorted_metadata_ready {cf : checker_flags} {Σ Γ t s}
    (settings : validation_settings Σ) fuel (hw : ∥ wf_local Σ Γ ∥)
    (assigned : typing Σ Γ t (tSort s))
    (available : validation_available (configured_validation settings fuel) Γ t) :
    exists result, sort_metadata_at (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) settings.(validation_normalizer)
      settings.(validation_head_fuel) (configured_validation settings fuel)
      Γ hw t s = Some result.
Proof.
  exact (sort_metadata_at_complete settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_normalizer) settings.(validation_head_fuel)
    settings.(validation_reading) (configured_validation settings fuel)
    hw (sq assigned) (available hw)).
Qed.

Lemma sorted_metadata_any_ready {cf : checker_flags} {Σ Γ t s}
    (settings : validation_settings Σ) fuel (hw : ∥ wf_local Σ Γ ∥)
    (assigned : typing Σ Γ t (tSort s))
    (available : validation_available (configured_validation settings fuel) Γ t) :
    exists result, sort_metadata (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) settings.(validation_normalizer)
      settings.(validation_head_fuel) (configured_validation settings fuel)
      Γ hw t = Some result.
Proof.
  destruct (sort_metadata_complete settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_normalizer) settings.(validation_head_fuel)
    settings.(validation_reading) (configured_validation settings fuel)
    hw (sq assigned) (available hw)) as [result [success equal]].
  now exists result.
Qed.

Lemma checked_metadata_ready {cf : checker_flags} {Σ Γ t A s}
    (settings : validation_settings Σ) (hA : ∥ typing Σ Γ A (tSort s) ∥)
    I (hI : ∥ typing Σ Γ t I ∥) (assigned : typing Σ Γ t A) :
    exists result, check_metadata_inferred (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      hA (existT _ I hI) = Some result.
Proof.
  exact (check_metadata_inferred_complete settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)
    settings.(validation_conversion_budget) settings.(validation_head_fuel)
    settings.(validation_reading) hA I hI (sq assigned)).
Qed.

Lemma check_case_shape_complete {cf : checker_flags} {Σ ci p md id}
    (constraints : case_annotation_constraints (Σ := Σ) ci p p.(psort) md id p.(pindices)) :
    {result & check_case_shape (Σ := Σ) ci p md id = Some result}.
Proof.
  destruct constraints as [npars pred instance names elimination relevance finite eta indices sorts].
  unfold check_case_shape.
  destruct (Nat.eq_dec (ind_npars md) (ci_npar ci)) as [same|different]; [|contradiction].
  apply when_verified_success.
  - exact (ReflectEq.introP (PCUICCases.wf_predicateP md id p) pred).
  - intro predicate_test.
    destruct (instance_dec (Σ := Σ) (ind_universes md) (puinst p)) as [valid|invalid]; [|contradiction].
    destruct (context_names_dec (pcontext p) (ind_predicate_context (ci_ind ci) md id))
      as [equal|different]; [|contradiction].
    apply when_verified_success; [exact elimination|]. intro elimination_test.
    destruct (Classes.eq_dec (relevance_of_sort (psort p)) (ci_relevance ci))
      as [rel|different]; [|contradiction].
    apply when_verified_success; [now apply negb_true_iff|]. intro finite_test.
    apply when_verified_success; [now apply negb_true_iff|]. intro eta_test.
    eexists. reflexivity.
Qed.

Definition branch_induction_hypothesis {cf : checker_flags} Σ Γ ci p ps md id ptm i cd br : Type :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (All_local_env (eventually_validated_judgment Σ) (Γ ,,, cbty.1) *
    ((typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 * eventually_validated Σ (Γ ,,, cbty.1) br.(bbody)) *
     (typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps) * eventually_validated Σ (Γ ,,, cbty.1) cbty.2))).

Lemma branches_eventual {cf : checker_flags} {Σ Γ ci p ps md id ptm i cds brs}
    (typed : All2i (branch_induction_hypothesis Σ Γ ci p ps md id ptm) i cds brs)
    (settings : validation_settings Σ) :
    eventually (fun fuel => All2i (branch_validation_ready (configured_validation settings fuel)
      Γ ci p md id ptm) i cds brs).
Proof.
  induction typed as [i|i cd br cds brs [names [context_ready [[hb body_ready] [hT type_ready]]]] typed ih].
  - exists 0. intros. constructor.
  - destruct (eventually_pair _ _
      (context_eventual (All_local_env_app_inv context_ready).2 settings)
      (eventually_pair _ _ (type_ready settings) (body_ready settings))) as [head_bound head].
    destruct (eventually_pair _ _ (existT _ head_bound head) ih) as [bound success].
    exists bound. intros fuel enough. destruct (success fuel enough) as [available tail].
    constructor; [exact available|exact tail].
Qed.

Lemma branch_induction_typings {cf : checker_flags} {Σ Γ ci p ps md id ptm i cds brs} :
    All2i (branch_induction_hypothesis Σ Γ ci p ps md id ptm) i cds brs ->
    All2i (metadata_branch_condition (Σ := Σ) Γ ci p ps md id ptm) i cds brs.
Proof.
  induction 1 as [i|i cd br cds brs [names [context_ready [[hb body_ready] [hT type_ready]]]] typed ih].
  - constructor.
  - constructor; [exact (names, (typing_wf_local hb, (hb, hT)))|exact ih].
Qed.

Lemma definitions_eventual {cf : checker_flags} {Σ Γ Ξ ds}
    (types : All (on_def_type (eventually_validated_judgment Σ) Γ) ds)
    (bodies : All (on_def_body (eventually_validated_judgment Σ) Ξ Γ) ds)
    (settings : validation_settings Σ) :
    eventually (fun fuel => All (definition_validation_ready (configured_validation settings fuel) Γ Ξ) ds).
Proof.
  induction types as [|d ds [type_ready unused] types ih] in bodies |- *.
  - exists 0. intros. constructor.
  - depelim bodies.
    match goal with h : on_def_body _ _ _ d |- _ => destruct h as [lift_ready body_ready] end.
    destruct (eventually_pair _ _ (type_ready settings)
      (eventually_pair _ _ (lift_ready settings) (body_ready settings))) as [head_bound head].
    destruct (eventually_pair _ _ (existT _ head_bound head) (ih bodies)) as [bound success].
    exists bound. intros fuel enough. destruct (success fuel enough) as [available tail].
    constructor; [exact available|exact tail].
Qed.

Lemma typed_inductive_arguments {cf : checker_flags} {Σ : global_env_ext} {Γ ind u args A md id}
    (wfΣ : wf Σ) (declared : declared_inductive Σ ind md id)
    (typed : typing Σ Γ (tInd ind u args) A) :
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)).
Proof.
  depind typed.
  - assert (same : mdecl = md /\ idecl = id).
    { exact (declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)). }
    destruct same as [-> ->]. assumption.
  - apply IHtyped1; assumption.
Qed.

Lemma metadata_validation_complete_env {cf : checker_flags} :
    env_prop (fun Σ Γ t A => eventually_validated Σ Γ t)
      (eventually_validated_judgment)
      (fun Σ Γ => All_local_env (eventually_validated_judgment Σ) Γ).
Proof.
  apply typing_ind_env.
  - intros Σ wfΣ Γ j hj. exact (judgment_eventual hj).
  - intros Σ wfΣ Γ hw over ready. exact ready.
  - intros Σ wfΣ Γ hw n decl lookup ready settings.
    exists 1. intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    cbn [configured_validation validate_annotations].
    apply (from_some_prop _ _ decl lookup). intros found. eexists. reflexivity.
  - intros Σ wfΣ Γ hw s ready hs settings.
    exists 1. intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    cbn [configured_validation validate_annotations].
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid].
    + eexists. reflexivity.
    + exfalso. exact (invalid hs).
  - intros Σ wfΣ Γ hw na A B sA sB ready hdecl [domain unused] hB codomain settings.
    destruct hdecl as [unused_decl [sd [hA [equal rel]]]]. cbn in equal, rel. subst sd.
    destruct (eventually_pair _ _ (domain settings) (codomain settings)) as [bound success].
    exists (S bound). intros fuel enough checked_context.
    destruct fuel as [|fuel]; [lia|].
    destruct (success fuel ltac:(lia)) as [availableA availableB].
    destruct (sorted_metadata_ready settings fuel checked_context hA availableA) as [sortedA sortingA].
    cbn [configured_validation validate_annotations]. rw sortingA.
    destruct (Classes.eq_dec (relevance_of_sort sA) (binder_relevance na)) as [same|different]; [|contradiction].
    destruct (sorted_metadata_ready settings fuel
      (cons_abs_sq (sq settings.(validation_environment)) checked_context sortedA same) hB availableB)
      as [sortedB sortingB]. rw sortingB.
    eexists. reflexivity.
  - intros Σ wfΣ Γ hw na A b B sA sB ready hdecl [domain unused] hB codomain hb body settings.
    destruct hdecl as [unused_decl [sd [hA [equal rel]]]]. cbn in equal, rel. subst sd.
    destruct (eventually_pair _ _ (domain settings)
      (eventually_pair _ _ (codomain settings) (body settings))) as [bound success].
    exists (S bound). intros fuel enough checked_context.
    destruct fuel as [|fuel]; [lia|].
    destruct (success fuel ltac:(lia)) as [availableA [availableB availableb]].
    destruct (sorted_metadata_ready settings fuel checked_context hA availableA) as [sortedA sortingA].
    cbn [configured_validation validate_annotations]. rw sortingA.
    destruct (Classes.eq_dec (relevance_of_sort sA) (binder_relevance na)) as [same|different]; [|contradiction].
    pose (hw' := cons_abs_sq (sq settings.(validation_environment)) checked_context sortedA same).
    destruct (sorted_metadata_ready settings fuel hw' hB availableB) as [sortedB sortingB]. rw sortingB.
    destruct (availableb hw') as [[Ib hIb] accepted]. rw accepted.
    destruct (checked_metadata_ready settings sortedB Ib hIb hb) as [checked success_b]. rw success_b.
    eexists. reflexivity.
  - intros Σ wfΣ Γ hw na b A body B sd sB ready hdecl [domain value]
      hB codomain hbody body_ready settings.
    destruct hdecl as [hb [sx [hA [equal rel]]]]. cbn in equal, rel. subst sx.
    destruct (eventually_pair _ _ (domain settings)
      (eventually_pair _ _ (value settings)
        (eventually_pair _ _ (codomain settings) (body_ready settings)))) as [bound success].
    exists (S bound). intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    destruct (success fuel ltac:(lia)) as [availableA [availableb [availableB availablebody]]].
    destruct (sorted_metadata_ready settings fuel checked_context hA availableA) as [sortedA sortingA].
    cbn [configured_validation validate_annotations]. rw sortingA.
    destruct (Classes.eq_dec (relevance_of_sort sd) (binder_relevance na)) as [same|different]; [|contradiction].
    destruct (availableb checked_context) as [[Ib hIb] accepted]. rw accepted.
    destruct (checked_metadata_ready settings sortedA Ib hIb hb) as [checked success_b]. rw success_b.
    pose (hw' := cons_def_sq (sq settings.(validation_environment)) checked_context sortedA same checked).
    destruct (sorted_metadata_any_ready settings fuel hw' hB availableB)
      as [[sB' sortedB] sortingB]. rw sortingB.
    destruct (availablebody hw') as [[Ibody hIbody] accepted_body]. rw accepted_body.
    destruct (checked_metadata_ready settings sortedB Ibody hIbody hbody) as [checked_body success_body].
    rw success_body. eexists. reflexivity.
  - intros Σ wfΣ Γ hw f na A B sA sB a ready hdecl [domain unused]
      hB codomain hf function ha argument settings.
    destruct hdecl as [unused_decl [sd [hA [equal rel]]]]. cbn in equal, rel. subst sd.
    destruct (eventually_pair _ _ (domain settings)
      (eventually_pair _ _ (codomain settings)
        (eventually_pair _ _ (function settings) (argument settings)))) as [bound success].
    exists (S bound). intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    destruct (success fuel ltac:(lia)) as [availableA [availableB [availablef availablea]]].
    destruct (sorted_metadata_ready settings fuel checked_context hA availableA) as [sortedA sortingA].
    cbn [configured_validation validate_annotations]. rw sortingA.
    destruct (Classes.eq_dec (relevance_of_sort sA) (binder_relevance na)) as [same|different]; [|contradiction].
    pose (hw' := cons_abs_sq (sq settings.(validation_environment)) checked_context sortedA same).
    destruct (sorted_metadata_ready settings fuel hw' hB availableB) as [sortedB sortingB]. rw sortingB.
    destruct (availablef checked_context) as [[If hIf] accepted_f]. rw accepted_f.
    match goal with |- context [check_metadata_inferred _ _ _ _ _ _ _ ?expected _] =>
      destruct (checked_metadata_ready settings expected If hIf hf) as [checked_f success_f]
    end.
    rw success_f.
    destruct (availablea checked_context) as [[Ia hIa] accepted_a]. rw accepted_a.
    destruct (checked_metadata_ready settings sortedA Ia hIa ha) as [checked_a success_a]. rw success_a.
    eexists. reflexivity.
  - intros Σ wfΣ Γ hw c u decl global ready hd hu settings.
    exists 1. intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    pose proof (found := declared_constant_to_gen (P := lift_typing typing)
      (wfΣ := settings.(validation_environment)) hd).
    apply declared_constant_lookup_gen in found.
    cbn [configured_validation validate_annotations].
    apply (from_some_prop _ _ decl found). intros lookup.
    destruct (instance_dec (Σ := Σ) (cst_universes decl) u) as [valid|invalid];
      [|exfalso; exact (invalid hu)].
    eexists. reflexivity.
  - intros Σ wfΣ Γ hw ind u args md id hd global ready hu typed settings.
    destruct (arguments_eventual typed settings) as [bound success].
    exists (S bound). intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    pose proof (found := declared_inductive_to_gen (P := lift_typing typing)
      (wfΣ := settings.(validation_environment)) hd).
    apply declared_inductive_lookup_gen in found.
    cbn [configured_validation validate_annotations].
    apply (from_some_prop _ _ (md, id) found). intros lookup.
    destruct (instance_dec (Σ := Σ) (ind_universes md) u) as [valid|invalid];
      [|exfalso; exact (invalid hu)].
    assert (typed_args : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u))).
    { eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1. }
    match goal with |- context [validate_arguments _ _ _ _ _ _ _ _ ?budget _ _ ?tel ?hwΔ args] =>
      destruct (validate_arguments_complete settings.(validation_environment)
        settings.(validation_injectivity) settings.(validation_normalization)
        settings.(validation_comparison_injectivity) settings.(validation_normalizer)
        settings.(validation_conversion_budget) settings.(validation_head_fuel)
        settings.(validation_reading) (configured_validation settings fuel) Γ checked_context tel args typed_args budget
        ltac:(len; lia) hwΔ (success fuel ltac:(lia))) as [result accepted]
    end.
    rw accepted. eexists. reflexivity.
  - intros Σ wfΣ Γ hw ind k u args md id cd hd global ready hu typed settings.
    destruct (arguments_eventual typed settings) as [bound success].
    exists (S bound). intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    pose proof (found := declared_constructor_to_gen (P := lift_typing typing)
      (wfΣ := settings.(validation_environment)) hd).
    apply declared_constructor_lookup_gen in found.
    cbn [configured_validation validate_annotations].
    apply (from_some_prop _ _ (md, id, cd) found). intros lookup.
    destruct (instance_dec (Σ := Σ) (ind_universes md) u) as [valid|invalid];
      [|exfalso; exact (invalid hu)].
    assert (typed_args : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u))).
    { eapply ctx_inst_impl; [exact typed|]. intros t A pair. exact pair.1. }
    match goal with |- context [validate_arguments _ _ _ _ _ _ _ _ ?budget _ _ ?tel ?hwΔ args] =>
      destruct (validate_arguments_complete settings.(validation_environment)
        settings.(validation_injectivity) settings.(validation_normalization)
        settings.(validation_comparison_injectivity) settings.(validation_normalizer)
        settings.(validation_conversion_budget) settings.(validation_head_fuel)
        settings.(validation_reading) (configured_validation settings fuel) Γ checked_context tel args typed_args budget
        ltac:(len; lia) hwΔ (success fuel ltac:(lia))) as [result accepted]
    end.
    rw accepted. eexists. reflexivity.
  - intros Σ wfΣ Γ hw ci p c brs indices ps md id hd global ready npars names predctx
      predicate hu hwPred hret ret_ready pred_ready elimination relevance typed_args hc scrut_ready
      finite ptm wfBrs typed_brs eta index_equal sort_equal hresult result_ready settings.
    subst indices. subst ps.
    destruct (eventually_pair _ _
      (context_eventual (All_local_env_app_inv pred_ready).2 settings)
      (eventually_pair _ _ (ret_ready settings)
        (eventually_pair _ _ (arguments_eventual typed_args settings)
          (eventually_pair _ _ (scrut_ready settings) (branches_eventual typed_brs settings)))))
      as [bound success].
    exists (S bound). intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    destruct (success fuel ltac:(lia)) as [availableCtx [availableRet [availableArgs [availableScrut availableBrs]]]].
    pose proof (found := declared_inductive_to_gen (P := lift_typing typing)
      (wfΣ := settings.(validation_environment)) hd).
    apply declared_inductive_lookup_gen in found.
    cbn [configured_validation validate_annotations].
    apply (from_some_prop _ _ (md, id) found). intros lookup.
    assert (shape : case_annotation_constraints (Σ := Σ) ci p (psort p) md id (pindices p)).
    { constructor; assumption || reflexivity. }
    destruct (check_case_shape_complete shape) as [constraints shape_success]. rw shape_success.
    destruct (validate_context_complete settings.(validation_environment) settings.(validation_injectivity)
      settings.(validation_normalization) settings.(validation_comparison_injectivity) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_reading) (configured_validation settings fuel) Γ checked_context predctx hwPred availableCtx)
      as [checked_pred context_success]. rw context_success.
    destruct (sorted_metadata_ready settings fuel checked_pred hret availableRet)
      as [sortedRet sortingRet]. rw sortingRet.
    assert (typedArgs : ctx_inst (typing Σ) Γ (pparams p ++ pindices p)
      (List.rev (ind_telescope md id (puinst p)))).
    { eapply ctx_inst_impl; [exact typed_args|]. intros t A pair. exact pair.1. }
    match goal with |- context [validate_arguments _ _ _ _ _ _ _ _ ?budget _ _ ?tel ?hwΔ (pparams p ++ pindices p)] =>
      destruct (validate_arguments_complete settings.(validation_environment)
        settings.(validation_injectivity) settings.(validation_normalization)
        settings.(validation_comparison_injectivity) settings.(validation_normalizer)
        settings.(validation_conversion_budget) settings.(validation_head_fuel)
        settings.(validation_reading) (configured_validation settings fuel) Γ checked_context tel _ typedArgs budget
        ltac:(len; lia) hwΔ availableArgs) as [arguments acceptedArgs]
    end.
    rw acceptedArgs.
    destruct (availableScrut checked_context) as [[Iscrut hIscrut] acceptedScrut]. rw acceptedScrut.
    match goal with |- context [check_metadata_inferred _ _ _ _ _ _ _ ?expected _] =>
      destruct (checked_metadata_ready settings expected Iscrut hIscrut hc) as [checkedScrut successScrut]
    end.
    rw successScrut.
    destruct (decide_reflected (PCUICCases.wf_branchesP id brs)) as [validBrs|invalidBrs]; [|contradiction].
    destruct (validate_branches_complete settings.(validation_environment) settings.(validation_injectivity)
      settings.(validation_normalization) settings.(validation_comparison_injectivity) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_reading) (configured_validation settings fuel) Γ checked_context ci p (psort p) md id ptm 0 _ _
      (branch_induction_typings typed_brs) availableBrs) as [branches acceptedBrs].
    rw acceptedBrs. eexists. reflexivity.
  - intros Σ wfΣ Γ hw p c u md id cd pd hd args s global ready hu hc scrut_ready
      length typed_args hT type_ready equal settings.
    destruct (eventually_pair _ _ (scrut_ready settings) (arguments_eventual typed_args settings))
      as [bound success].
    exists (S bound). intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    destruct (success fuel ltac:(lia)) as [availableScrut availableArgs].
    pose proof (found := declared_projection_to_gen (P := lift_typing typing)
      (wfΣ := settings.(validation_environment)) hd).
    apply declared_projection_lookup_gen in found.
    pose proof (npars := proj2 (proj2 hd)).
    cbn [configured_validation validate_annotations].
    apply (from_some_prop _ _ (md, id, cd, pd) found). intros lookup.
    destruct (Nat.eq_dec (ind_npars md) (proj_npars p)) as [same|different]; [|contradiction].
    destruct (instance_dec (Σ := Σ) (ind_universes md) u) as [valid|invalid]; [|contradiction].
    destruct (Nat.eq_dec #|args| (ind_npars md)) as [same_length|different]; [|contradiction].
    destruct (annotated_typing_boundary (wfΣ := settings.(validation_environment)) hc) as [r hInd].
    pose proof (typedArgs := typed_inductive_arguments settings.(validation_environment) (proj1 (proj1 hd)) hInd).
    match goal with |- context [validate_arguments _ _ _ _ _ _ _ _ ?budget _ _ ?tel ?hwΔ args] =>
      destruct (validate_arguments_complete settings.(validation_environment)
        settings.(validation_injectivity) settings.(validation_normalization)
        settings.(validation_comparison_injectivity) settings.(validation_normalizer)
        settings.(validation_conversion_budget) settings.(validation_head_fuel)
        settings.(validation_reading) (configured_validation settings fuel) Γ checked_context tel args typedArgs budget
        ltac:(len; lia) hwΔ availableArgs) as [arguments acceptedArgs]
    end.
    rw acceptedArgs.
    destruct (availableScrut checked_context) as [[Iscrut hIscrut] acceptedScrut]. rw acceptedScrut.
    match goal with |- context [check_metadata_inferred _ _ _ _ _ _ _ ?expected _] =>
      destruct (checked_metadata_ready settings expected Iscrut hIscrut hc) as [checkedScrut successScrut]
    end.
    rw successScrut.
    assert (typedPars : ctx_inst (typing Σ) Γ args (List.rev (subst_instance u (ind_params md : context)))).
    { eapply ctx_inst_impl; [exact typed_args|]. intros t A pair. exact pair.1. }
    match goal with |- context [validate_arguments _ _ _ _ _ _ _ _ ?budget _ _ ?tel ?hwΔ args] =>
      destruct (validate_arguments_complete settings.(validation_environment)
        settings.(validation_injectivity) settings.(validation_normalization)
        settings.(validation_comparison_injectivity) settings.(validation_normalizer)
        settings.(validation_conversion_budget) settings.(validation_head_fuel)
        settings.(validation_reading) (configured_validation settings fuel) Γ checked_context tel args typedPars budget
        ltac:(len; lia) hwΔ availableArgs) as [parameters acceptedPars]
    end.
    rw acceptedPars.
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [validSort|invalidSort].
    + apply when_verified_prop_success; [now apply normal_sort_eqb_spec|].
      intro verified. eexists. reflexivity.
    + exfalso. exact (invalidSort (typing_wf_sort settings.(validation_environment) hT)).
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready wfFix settings.
    destruct (eventually_pair _ _
      (context_eventual (All_local_env_app_inv ready).2 settings)
      (definitions_eventual type_ready body_ready settings)) as [bound success].
    exists (S bound). intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    destruct (success fuel ltac:(lia)) as [availableCtx availableDefs].
    pose proof (selected_body := All_nth_error _ _ ds n decl bodies lookup).
    pose proof (hwΞ := typing_wf_local (unlift_TermTyp selected_body)).
    destruct (validate_context_complete settings.(validation_environment) settings.(validation_injectivity)
      settings.(validation_normalization) settings.(validation_comparison_injectivity) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_reading) (configured_validation settings fuel) Γ checked_context Ξ hwΞ availableCtx)
      as [checkedΞ acceptedCtx].
    cbn [configured_validation validate_annotations]. rw acceptedCtx.
    destruct (validate_definitions_complete settings.(validation_environment) settings.(validation_injectivity)
      settings.(validation_normalization) settings.(validation_comparison_injectivity) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_reading) (configured_validation settings fuel) Γ checked_context Ξ checkedΞ ds types bodies availableDefs)
      as [checkedDefs acceptedDefs].
    rw acceptedDefs.
    destruct (validation_guard settings Fix Γ ds) as [validGuard|invalidGuard]; [|contradiction].
    apply (from_some_prop _ _ decl lookup). intros found.
    apply when_verified_prop_success; [exact wfFix|]. intro verified.
    eexists. reflexivity.
  - intros Σ wfΣ Γ hw ds n decl Ξ guarded lookup ready types type_ready bodies body_ready wfFix settings.
    destruct (eventually_pair _ _
      (context_eventual (All_local_env_app_inv ready).2 settings)
      (definitions_eventual type_ready body_ready settings)) as [bound success].
    exists (S bound). intros fuel enough checked_context. destruct fuel as [|fuel]; [lia|].
    destruct (success fuel ltac:(lia)) as [availableCtx availableDefs].
    pose proof (selected_body := All_nth_error _ _ ds n decl bodies lookup).
    pose proof (hwΞ := typing_wf_local (unlift_TermTyp selected_body)).
    destruct (validate_context_complete settings.(validation_environment) settings.(validation_injectivity)
      settings.(validation_normalization) settings.(validation_comparison_injectivity) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_reading) (configured_validation settings fuel) Γ checked_context Ξ hwΞ availableCtx)
      as [checkedΞ acceptedCtx].
    cbn [configured_validation validate_annotations]. rw acceptedCtx.
    destruct (validate_definitions_complete settings.(validation_environment) settings.(validation_injectivity)
      settings.(validation_normalization) settings.(validation_comparison_injectivity) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_reading) (configured_validation settings fuel) Γ checked_context Ξ checkedΞ ds types bodies availableDefs)
      as [checkedDefs acceptedDefs].
    rw acceptedDefs.
    destruct (validation_guard settings CoFix Γ ds) as [validGuard|invalidGuard]; [|contradiction].
    apply (from_some_prop _ _ decl lookup). intros found.
    apply when_verified_prop_success; [exact wfFix|]. intro verified.
    eexists. reflexivity.
  - intros Σ wfΣ Γ hw t A B s ready ht complete hB completeB conv. exact complete.
Qed.

(** Every well-typed annotated term passes metadata validation at every
    sufficiently large fuel value, independently of the context certificate. *)
Theorem validate_annotations_complete {cf : checker_flags} {Σ Γ t A}
    (settings : validation_settings Σ) (typed : typing Σ Γ t A) :
    eventually (fun fuel => validation_available (configured_validation settings fuel) Γ t).
Proof.
  exact (env_prop_typing metadata_validation_complete_env Σ settings.(validation_environment)
    Γ t A typed settings).
Qed.

Theorem validate_annotated_context_complete {cf : checker_flags} {Σ Γ Δ}
    (settings : validation_settings Σ) (hw : wf_local Σ (Γ ,,, Δ)) :
    eventually (fun fuel => forall checked_context : ∥ wf_local Σ Γ ∥,
      exists result, validate_context (sq settings.(validation_environment))
        (sq settings.(validation_injectivity))
        (sq settings.(validation_normalization)) (sq settings.(validation_comparison_injectivity))
        settings.(validation_normalizer) settings.(validation_conversion_budget)
        settings.(validation_head_fuel) (configured_validation settings fuel)
        Γ checked_context Δ = Some result).
Proof.
  pose proof (ready := env_prop_wf_local metadata_validation_complete_env
    Σ settings.(validation_environment) (Γ ,,, Δ) hw).
  destruct (context_eventual (All_local_env_app_inv ready).2 settings) as [bound success].
  exists bound. intros fuel enough checked_context.
  exact (validate_context_complete settings.(validation_environment)
    settings.(validation_injectivity)
    settings.(validation_normalization) settings.(validation_comparison_injectivity)
    settings.(validation_normalizer) settings.(validation_conversion_budget)
    settings.(validation_head_fuel) settings.(validation_reading)
    (configured_validation settings fuel)
    Γ checked_context Δ hw (success fuel enough)).
Qed.
