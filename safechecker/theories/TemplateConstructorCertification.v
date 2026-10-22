(* Distributed under the terms of the MIT license. *)
(** Certify a rebuilt type without requiring its annotations to agree with
    those chosen by an independent inference of the input. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICEqualityDec TemplateSyntaxEquality
  TemplateBidirectional TemplateAnnotationSearch TemplateAnnotationCompleteness
  TemplateMetadataCompleteness TemplateElaborationCompleteness PCUICConstructorType
  TemplateConstructorReadback TemplateEnvWalk.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICUnivSubst PCUICCtxInst.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition rebuilt_type_result {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ raw candidate : Type :=
  {s : sort & ∥ typing Σ Γ candidate (tSort s) *
    template_adaptation raw (trans candidate) ∥}.

(** Check the declared arity while retaining readback assembled from the
    recovered fields. No independent inference of the complete type is used. *)
Definition certify_constructor_readback {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) kn i u params args indices values s
    (hargs : ∥ wf_local Σ (params ,,, args) ∥)
    (hvalues : ∥ ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    raw (read : ∥ template_adaptation raw
      (trans (cstr_canonical u kn i params args values s)) ∥) :
    option (rebuilt_type_result (Σ := Σ) [] raw
      (cstr_canonical u kn i params args values s)).
Proof.
  refine (from_some (lookup_inductive Σ (mkInd kn i)) _).
  intros [md body] lookup.
  assert (declared : declared_inductive Σ (mkInd kn i) md body).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [consistent|invalid];
    [|exact None].
  destruct (computable_eq_dec md.(ind_params)@[u] params) as [parameters|different_params];
    [|exact None].
  destruct (computable_eq_dec body.(ind_indices)@[u] indices) as [arity_indices|different_indices];
    [|exact None].
  destruct (computable_eq_dec (body.(ind_sort)@[u]) s) as [same_sort|different_sort];
    [|exact None].
  refine (Some (existT _ (it_sort_of_prod params (it_sort_of_prod args s)) _)).
  destruct wfΣ as [w]. destruct hargs as [arguments]. destruct hvalues as [values_typed].
  destruct read as [read0]. apply sq. split; [|exact read0].
  apply (cstr_canonical_typing w arguments). rw -same_sort.
  exact (constructor_conclusion_from_indices w declared consistent parameters
    arity_indices arguments values_typed).
Defined.

Theorem certify_constructor_readback_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) (environment : ∥ wf Σ ∥) {kn i u md body params args indices values s raw}
    (declared : declared_inductive Σ (mkInd kn i) md body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : body.(ind_indices)@[u] = indices)
    (same_sort : body.(ind_sort)@[u] = s)
    (hargs : ∥ wf_local Σ (params ,,, args) ∥)
    (hvalues : ∥ ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    (read : ∥ template_adaptation raw
      (trans (cstr_canonical u kn i params args values s)) ∥) :
  {result & certify_constructor_readback environment kn i u params args indices values s
    hargs hvalues raw read = Some result}.
Proof.
  pose proof (lookup := declared_inductive_to_gen (P := lift_typing typing)
    (wfΣ := w) declared).
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ (mkInd kn i) = Some (md, body)) in lookup.
  unfold certify_constructor_readback.
  eapply from_some_success; [exact lookup|]. intro certificate.
  cbn [fst snd].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [valid|invalid];
    [|contradiction].
  destruct (computable_eq_dec md.(ind_params)@[u] params) as [yes_params|no_params];
    [|contradiction].
  destruct (computable_eq_dec body.(ind_indices)@[u] indices) as [yes_indices|no_indices];
    [|contradiction].
  destruct (computable_eq_dec (body.(ind_sort)@[u]) s) as [yes_sort|no_sort];
    [|contradiction].
  eexists. reflexivity.
Qed.

Definition certify_constructor_shape {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) kn i u params args indices values s
    (hargs : ∥ wf_local Σ (params ,,, args) ∥)
    (hvalues : ∥ ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    rawparams rawargs rawvalues
    (readparams : ∥ context_adaptation template_adaptation rawparams (trans_local params) ∥)
    (readargs : ∥ context_adaptation template_adaptation rawargs (trans_local args) ∥)
    (readvalues : ∥ All2 (fun raw t => template_adaptation raw (trans t)) rawvalues values ∥)
    raw : option (rebuilt_type_result (Σ := Σ) [] raw
      (cstr_canonical u kn i params args values s)).
Proof.
  destruct (computable_eq_dec raw
    (template_constructor_type kn i u rawparams rawargs rawvalues)) as [shape|different];
    [|exact None].
  refine (certify_constructor_readback wfΣ kn i u params args indices values s
    hargs hvalues raw _).
  destruct readparams as [parameters]. destruct readargs as [arguments].
  destruct readvalues as [values_read]. apply sq. rw shape.
  exact (template_constructor_type_readback kn i u _ _ _ _ _ _ s parameters arguments values_read).
Defined.

Theorem certify_constructor_shape_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) (environment : ∥ wf Σ ∥)
    {kn i u md body params args indices values s rawparams rawargs rawvalues raw}
    (declared : declared_inductive Σ (mkInd kn i) md body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : body.(ind_indices)@[u] = indices)
    (same_sort : body.(ind_sort)@[u] = s)
    (hargs : ∥ wf_local Σ (params ,,, args) ∥)
    (hvalues : ∥ ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    (readparams : ∥ context_adaptation template_adaptation rawparams (trans_local params) ∥)
    (readargs : ∥ context_adaptation template_adaptation rawargs (trans_local args) ∥)
    (readvalues : ∥ All2 (fun raw t => template_adaptation raw (trans t)) rawvalues values ∥)
    (shape : raw = template_constructor_type kn i u rawparams rawargs rawvalues) :
  {result & certify_constructor_shape environment kn i u params args indices values s
    hargs hvalues rawparams rawargs rawvalues readparams readargs readvalues raw = Some result}.
Proof.
  unfold certify_constructor_shape.
  destruct (computable_eq_dec raw (template_constructor_type kn i u rawparams rawargs rawvalues))
    as [yes|no]; [|contradiction].
  apply (certify_constructor_readback_complete w environment declared consistent parameters
    arity_indices same_sort hargs hvalues).
Qed.

(** Recovered fields already certify the constructor type when they belong
    to the declared arity. This check has no inference or validation fuel. *)
Definition certify_constructor_from_fields {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) kn i u params args indices values s
    (hargs : ∥ wf_local Σ (params ,,, args) ∥)
    (hvalues : ∥ ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    raw (original : sorted_term (Σ := Σ) [] raw) :
    option (rebuilt_type_result (Σ := Σ) [] raw
      (cstr_canonical u kn i params args values s)).
Proof.
  refine (from_some (lookup_inductive Σ (mkInd kn i)) _).
  intros [md body] lookup.
  assert (declared : declared_inductive Σ (mkInd kn i) md body).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [consistent|invalid];
    [|exact None].
  destruct (computable_eq_dec md.(ind_params)@[u] params) as [parameters|different_params];
    [|exact None].
  destruct (computable_eq_dec body.(ind_indices)@[u] indices) as [arity_indices|different_indices];
    [|exact None].
  destruct (computable_eq_dec (body.(ind_sort)@[u]) s) as [same_sort|different_sort];
    [|exact None].
  destruct (computable_eq_dec (trans original.π1)
    (trans (cstr_canonical u kn i params args values s))) as [erased|different_erasure];
    [|exact None].
  refine (Some (existT _ (it_sort_of_prod params (it_sort_of_prod args s)) _)).
  destruct wfΣ as [w]. destruct hargs as [arguments]. destruct hvalues as [values_typed].
  destruct original as [T [sT original_typed]]. cbn in erased.
  destruct original_typed as [[typed read]]. apply sq. split.
  - apply (cstr_canonical_typing w arguments). rw -same_sort.
    exact (constructor_conclusion_from_indices w declared consistent parameters
      arity_indices arguments values_typed).
  - now rw -erased.
Defined.

Theorem certify_constructor_from_fields_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) (environment : ∥ wf Σ ∥) {kn i u md body params args indices values s raw}
    (declared : declared_inductive Σ (mkInd kn i) md body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : body.(ind_indices)@[u] = indices)
    (same_sort : body.(ind_sort)@[u] = s)
    (hargs : ∥ wf_local Σ (params ,,, args) ∥)
    (hvalues : ∥ ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    (original : sorted_term (Σ := Σ) [] raw)
    (erased : trans original.π1 = trans (cstr_canonical u kn i params args values s)) :
  {result & certify_constructor_from_fields environment kn i u params args indices values s
    hargs hvalues raw original = Some result}.
Proof.
  pose proof (lookup := declared_inductive_to_gen (P := lift_typing typing)
    (wfΣ := w) declared).
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ (mkInd kn i) = Some (md, body)) in lookup.
  unfold certify_constructor_from_fields.
  eapply from_some_success; [exact lookup|]. intro certificate.
  cbn [fst snd].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [valid|invalid];
    [|contradiction].
  destruct (computable_eq_dec md.(ind_params)@[u] params) as [yes_params|no_params];
    [|contradiction].
  destruct (computable_eq_dec body.(ind_indices)@[u] indices) as [yes_indices|no_indices];
    [|contradiction].
  destruct (computable_eq_dec (body.(ind_sort)@[u]) s) as [yes_sort|no_sort];
    [|contradiction].
  destruct (computable_eq_dec (trans original.π1)
    (trans (cstr_canonical u kn i params args values s))) as [yes_erasure|no_erasure];
    [|contradiction].
  eexists. reflexivity.
Qed.

Section Certification.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (inj : ∥ Property1 Σ ∥)
  (norm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (comparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure (Σ))
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition certify_rebuilt_type (fuel : nat) Γ (hwΓ : ∥ wf_local Σ Γ ∥) raw candidate
    (original : sorted_term (Σ := Σ) Γ raw) :
  option (rebuilt_type_result (Σ := Σ) Γ raw candidate).
Proof.
  destruct original as [T [sT hT]].
  destruct (computable_eq_dec T candidate) as [same|different].
  - refine (Some (existT _ sT _)).
    destruct hT as [[typed read]]. apply sq. split; now rw -same.
  - destruct (computable_eq_dec (trans T) (trans candidate)) as [erased|different_erasure];
      [|exact None].
    destruct (sort_metadata wfΣ normalize
      (validate_annotations wfΣ inj norm comparison normalize guards fuel)
      Γ hwΓ candidate) as [[s sorted]|]; [|exact None].
    refine (Some (existT _ s _)).
    destruct hT as [[typed read]]. destruct sorted as [sorted0]. apply sq.
    split; [exact sorted0|now rw -erased].
Defined.

(** Prefer the typing certificate of the recovered fields. The general
    annotation validator also handles candidates outside a declared arity. *)
Definition certify_constructor_type fuel kn i u params args indices values s
    (hargs : ∥ wf_local Σ (params ,,, args) ∥)
    (hvalues : ∥ ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    raw (original : sorted_term (Σ := Σ) [] raw) :
    option (rebuilt_type_result (Σ := Σ) [] raw
      (cstr_canonical u kn i params args values s)) :=
  match certify_constructor_from_fields wfΣ kn i u params args indices values s
    hargs hvalues raw original with
  | Some certificate => Some certificate
  | None => certify_rebuilt_type fuel [] (sq localenv_nil) raw
      (cstr_canonical u kn i params args values s) original
  end.

Lemma certify_constructor_type_complete (w : wf Σ)
    {kn i u md body params args indices values s raw}
    (declared : declared_inductive Σ (mkInd kn i) md body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : body.(ind_indices)@[u] = indices)
    (same_sort : body.(ind_sort)@[u] = s)
    (hargs : ∥ wf_local Σ (params ,,, args) ∥)
    (hvalues : ∥ ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    (original : sorted_term (Σ := Σ) [] raw)
    (erased : trans original.π1 = trans (cstr_canonical u kn i params args values s)) fuel :
  {result & certify_constructor_type fuel kn i u params args indices values s
    hargs hvalues raw original = Some result}.
Proof.
  destruct (certify_constructor_from_fields_complete w wfΣ declared consistent parameters
    arity_indices same_sort hargs hvalues original erased) as [result accepted].
  unfold certify_constructor_type. rw accepted. exists result. reflexivity.
Qed.
End Certification.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ).

(** Certifying the rebuilt annotations cannot change the declaration's
    relevance, even when the certification infers a different sort. *)
Lemma rebuilt_type_relevance {Γ raw candidate s}
    (typed : typing Σ Γ candidate (tSort s))
    (result : rebuilt_type_result (Σ := Σ) Γ raw candidate) :
  relevance_of_sort result.π1 = relevance_of_sort s.
Proof.
  destruct result as [s' certificate]. cbn.
  destruct certificate as [[sorted read]].
  pose proof (sorts := sort_of_type_unique settings.(validation_environment)
    settings.(validation_normalization) settings.(validation_injectivity) typed sorted).
  symmetry. exact (PCUICConversionBoundary.compare_sort_relevance sorts).
Qed.

(** The bound depends on the rebuilt candidate, not on the annotations of
    the independently inferred input or its context certificate. *)
Theorem certify_rebuilt_type_complete {Γ candidate s}
    (typed : typing Σ Γ candidate (tSort s)) :
  eventually (fun fuel => forall raw (original : sorted_term (Σ := Σ) Γ raw) hwΓ,
    trans original.π1 = trans candidate ->
    {result & certify_rebuilt_type (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)

      settings.(validation_guard) fuel Γ hwΓ raw candidate original = Some result}).
Proof.
  destruct (validate_annotations_complete settings typed) as [bound complete].
  exists bound. intros fuel enough raw [T [sT hT]] hwΓ erased.
  unfold certify_rebuilt_type.
  destruct (computable_eq_dec T candidate) as [same|different].
  - eexists. reflexivity.
  - destruct (computable_eq_dec (trans T) (trans candidate)) as [yes_erased|no_erased];
      [|contradiction].
    destruct (answered (sort_metadata_complete settings.(validation_environment)
      settings.(validation_injectivity) settings.(validation_normalization)
      settings.(validation_normalizer)
      (configured_validation settings fuel) hwΓ (sq typed) (complete fuel enough hwΓ)))
      as [[s' sorted] [found sorts]].
    rw found. eexists. reflexivity.
Qed.

Corollary certify_rebuilt_type_relevant_complete {Γ candidate s r}
    (typed : typing Σ Γ candidate (tSort s)) (relevant : isSortRel s r) :
  eventually (fun fuel => forall raw (original : sorted_term (Σ := Σ) Γ raw) hwΓ,
    trans original.π1 = trans candidate ->
    {result & (certify_rebuilt_type (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)

      settings.(validation_guard) fuel Γ hwΓ raw candidate original = Some result) *
      (relevance_of_sort result.π1 = r)}).
Proof.
  destruct (certify_rebuilt_type_complete typed) as [bound complete].
  exists bound. intros fuel enough raw original hwΓ erased.
  destruct (complete fuel enough raw original hwΓ erased) as [result found].
  exists result. split; [exact found|].
  rw (rebuilt_type_relevance typed result). exact relevant.
Qed.
End Completeness.
