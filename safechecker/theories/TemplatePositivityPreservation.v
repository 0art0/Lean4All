(* Distributed under the terms of the MIT license. *)
(** Positivity metadata for reconstructed inductive blocks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICAnnotatedTypingBoundary PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateContextCompleteness TemplateMetadataCompleteness TemplateFixpointCompleteness TemplateEnvWalk
  PCUICPositivityPreservation PCUICPositivityAnnotations PCUICCacheArguments PCUICCacheAbsence PCUICFreshAbsence PCUICPositivitySubstitution PCUICPositivityPrefix
  TemplateRecoveryOccurrence TemplateRecoveryVariables TemplateRecoverySubstitution
  TemplateRecoveryPositivity TemplateRecoveryBinders TemplateRecursiveAliasPositivity TemplateRecoveryInstantiation
  PCUICSafeConversion TemplateAnnotationSearch PCUICPositivityCheck PCUICPositivityCompleteness PCUICConstructorType PCUICTelescopeType TemplateBidirectional.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Derive Signature for positive_cstr_arg.

(** Reconstructed annotations need no occurrence constraints: absence is
    determined by erasure, and the recovered typing certificate supplies closure. *)
Theorem typed_erasure_preserves_block_absence {cf : checker_flags} {Σ : global_env_ext}
    kn Γ Γ' t t' T (w : wf Σ)
    (same : trans t = trans t') (typed : typing Σ Γ' t' T)
    (absent : no_block_occ kn Γ t) : no_block_occ kn Γ' t'.
Proof.
  unfold no_block_occ in *. move/andP: absent=> [_ occurrence].
  apply/andP. split; [exact (subject_closed (wfΣ := w) typed)|].
  now rw -(no_ind_occ_erasure kn t t' same).
Qed.

(** Application caches can be chosen independently of positivity once the
    reconstructed application is well typed. *)
Theorem application_cache_positivity {cf : checker_flags} {Σ : global_env_ext}
    kn source target Γ na sA sB A B na' sA' sB' A' B' f a T
    (w : wf Σ) (typed : typing Σ Γ (tApp na' sA' sB' A' B' f a) T)
    (positive : positive_cstr_arg kn source Γ (tApp na sA sB A B f a)) :
  positive_cstr_arg kn target Γ (tApp na' sA' sB' A' B' f a).
Proof.
  depelim positive. apply pos_arg_closed.
  exact (typed_erasure_preserves_block_absence kn Γ Γ
    (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f a) T w eq_refl typed i).
Qed.

Lemma erasure_preserves_index_absence kn Γ Γ' indices indices'
    (same : All2 (fun t t' => trans t = trans t') indices indices')
    (closed : All (closedn #|Γ'|) indices')
    (absent : All (no_block_occ kn Γ) indices) :
  All (no_block_occ kn Γ') indices'.
Proof.
  induction same in closed, absent |- *; depelim closed; depelim absent;
    constructor; [|now apply IHsame].
  unfold no_block_occ in *. move/andP: i0=> [_ occurrence].
  apply/andP. split; [assumption|].
  now rw -(no_ind_occ_erasure kn _ _ r).
Qed.

Lemma canonical_inductive_argument_count body params indices s
    (shape : body.(ind_type) = ind_arity params indices s) :
  ind_realargs body = (context_assumptions indices + context_assumptions params)%nat.
Proof.
  unfold ind_realargs. rw shape.
  unfold ind_arity. rw !destArity_it_mkProd_or_LetIn.
  cbn [destArity]. rw smash_context_length. cbn.
  rw app_context_nil_l context_assumptions_app. reflexivity.
Qed.

Lemma recovered_inductive_argument_count body body' params indices params' indices' s s'
    (shape : body.(ind_type) = ind_arity params indices s)
    (shape' : body'.(ind_type) = ind_arity params' indices' s')
    (parameters : context_adaptation template_adaptation
      (trans_local params) (trans_local params'))
    (arguments : context_adaptation template_adaptation
      (trans_local indices) (trans_local indices')) :
  ind_realargs body = ind_realargs body'.
Proof.
  rw (canonical_inductive_argument_count _ _ _ _ shape)
    (canonical_inductive_argument_count _ _ _ _ shape').
  now rw (context_readback_assumptions _ _ parameters)
    (context_readback_assumptions _ _ arguments).
Qed.

Lemma context_readback_definition_shape Δ Δ'
    (read : context_adaptation template_adaptation (trans_local Δ) (trans_local Δ')) :
  same_context_definition_shape Δ Δ'.
Proof.
  unfold context_adaptation, trans_local in read.
  induction Δ as [|x Δ ih] in Δ', read |- *.
  - destruct Δ'; depelim read. constructor.
  - destruct Δ' as [|y Δ']; depelim read.
    match goal with h : decl_adaptation template_adaptation _ _ |- _ =>
      destruct h as [names [bodies types]] end.
    destruct x as [na [b|] A sd], y as [na' [b'|] A' sd'];
      cbn in bodies; try contradiction.
    all: constructor.
    all: try reflexivity.
    all: now apply ih.
Qed.

Lemma squashed_context_readback_definition_shape Δ Δ'
    (read : ∥ context_adaptation template_adaptation (trans_local Δ) (trans_local Δ') ∥) :
  same_context_definition_shape Δ Δ'.
Proof.
  apply same_context_definition_shape_from_map.
  destruct read as [read].
  exact (same_context_definition_shape_map _ _
    (context_readback_definition_shape _ _ read)).
Qed.

(** Certificates returned by recovery suffice for absence in a fresh prefix;
    no readback equality of hidden annotations is needed. *)
Theorem inferred_prefix_absent {cf : checker_flags} {Σ : global_env_ext}
    kn Γ raw (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (inferred : inferred_term (Σ := Σ) Γ raw) :
  no_ind_occ kn inferred.π1 /\ no_ind_occ kn inferred.π2.π1.
Proof.
  destruct inferred as [t [A certificate]]. destruct certificate as [[typed read]]. cbn.
  split; [exact (typing_subject_fresh_absent kn Γ t A w fresh typed)|].
  destruct (annotated_typing_boundary (wfΣ := w) typed) as [s sorted].
  exact (typing_subject_fresh_absent kn Γ A (tSort s) w fresh sorted).
Qed.

Theorem inferred_prefix_no_block_occ {cf : checker_flags} {Σ : global_env_ext}
    kn Γ raw (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (inferred : inferred_term (Σ := Σ) Γ raw) :
  no_block_occ kn Γ inferred.π1 /\ no_block_occ kn Γ inferred.π2.π1.
Proof.
  pose proof (inferred_prefix_absent kn Γ raw w fresh inferred) as [term_absent type_absent].
  destruct inferred as [t [A certificate]]. destruct certificate as [[typed read]]. cbn in *.
  unfold no_block_occ. split; apply/andP; split; try assumption.
  - exact (subject_closed (wfΣ := w) typed).
  - exact (type_closed (wfΣ := w) typed).
Qed.

Lemma typed_prefix_values_no_block_occ {cf : checker_flags} {Σ : global_env_ext}
    kn Γ values (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (typed : All (fun v => {A : term & typing Σ Γ v A}) values) :
  forallb (no_block_occ kn Γ) values.
Proof.
  apply All_forallb. eapply All_impl; [exact typed|].
  intros v [A hv]. unfold no_block_occ. apply/andP; split.
  - exact (subject_closed (wfΣ := w) hv).
  - exact (typing_subject_fresh_absent kn Γ v A w fresh hv).
Qed.

Theorem recovered_arity_fields_absent {cf : checker_flags} {Σ : global_env_ext}
    {kn raw} (ar : checked_arities (Σ := Σ) kn raw)
    (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations)) :
  test_context (no_ind_occ kn) ar.(ar_params) /\
  test_context (no_ind_occ kn) ar.(ar_shape).(cb_indices).
Proof.
  destruct ar.(ar_params_wf) as [parameters].
  destruct ar.(ar_shape).(cb_indices_wf) as [indices]. split.
  - exact (typing_context_fresh_absent kn ar.(ar_params) w fresh parameters).
  - pose proof (typing_context_fresh_absent kn _ w fresh indices) as absent.
    rw test_context_app in absent. now move/andP: absent=> [_ fields].
Qed.

Section Recovery.
Context {cf : checker_flags} {Σ : global_env_ext} {kn raw}
  (ar : checked_arities (Σ := Σ) kn raw)
  (source : mutual_inductive_body) (body : one_inductive_body)
  (one_body : source.(ind_bodies) = [body])
  (universes : source.(ind_universes) = raw.(Ast.Env.ind_universes))
  (shape : body.(ind_type) = ind_arity source.(ind_params) body.(ind_indices) body.(ind_sort))
  (parameters : ∥ context_adaptation template_adaptation
    (trans_local source.(ind_params)) (trans_local ar.(ar_params)) ∥)
  (indices : ∥ context_adaptation template_adaptation
    (trans_local body.(ind_indices)) (trans_local ar.(ar_shape).(cb_indices)) ∥).

(** The list of recovered constructors and projections does not affect the
    recursive-head test. Its arity count comes from the recovery readbacks. *)
Lemma rebuilt_block_positivity_arities ctors projs :
  All2 (fun b b' => ind_realargs b = ind_realargs b') source.(ind_bodies)
    (arities_block raw ar.(ar_params)
      [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]).(ind_bodies).
Proof.
  rw one_body. constructor; [|constructor].
  destruct parameters as [parameters_read]. destruct indices as [indices_read].
  eapply recovered_inductive_argument_count;
    [exact shape|reflexivity|exact parameters_read|exact indices_read].
Qed.

Theorem rebuilt_block_preserves_source_positivity i Γ t ctors projs
    (positive : positive_cstr kn source i Γ t) :
  positive_cstr kn (arities_block raw ar.(ar_params)
    [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]) i Γ t.
Proof.
  eapply positive_constructor_block_transport; [exact universes| |exact positive|reflexivity].
  exact (rebuilt_block_positivity_arities ctors projs).
Qed.

(** Actual annotation recovery preserves positivity before the completed
    block's arity metadata is installed. No field-skeleton agreement is needed. *)
Theorem rebuilt_constructor_recovery_uniform_positive
    i Γ t T ctors projs
    (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (settings : validation_settings (arities_env Σ kn source))
    (recursive_compatibility : annotation_recursive_compatibility (Σ := arities_env Σ kn source))
    (typed : typing (arities_env Σ kn source) Γ t T)
    (positive : positive_cstr kn source i Γ t) :
  let search := infer_template (sq settings.(validation_environment))
    (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
    (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
 settings.(validation_guard) in
  eventually (fun fuel => forall Γ', ∥ conv_ctx (arities_env Σ kn source) Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := arities_env Σ kn source) Γ' (trans t) &
      (search fuel Γ' hw (trans t) = Some result) *
      (∥ cumulSpec0 typing (arities_env Σ kn source) Γ' Conv t result.π1 T ∥ *
       positive_cstr kn (arities_block raw ar.(ar_params)
         [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs])
         i Γ' result.π1)}).
Proof.
  intro search.
  destruct (constructor_recovery_uniform_positive settings kn source i
    (arities_recovery_telescopes_absent Σ kn source w fresh) recursive_compatibility
    Γ t T typed positive) as [bound complete].
  exists bound. intros fuel enough Γ' contexts hw.
  destruct (complete fuel enough Γ' contexts hw) as [result [found [compared recovered_positive]]].
  exists result. split; [exact found|]. split; [exact compared|].
  exact (rebuilt_block_preserves_source_positivity i Γ' result.π1 ctors projs recovered_positive).
Qed.

(** The reduction pass can run in the completed source environment, with any
    head reducer that computes what [reduce_head] computes at some fuel; the
    checker's [principal_cache_head] is one. The target block uses the arity
    counts certified by recovery. *)
Theorem rebuilt_block_preserves_reduced_constructor {Σn : global_env_ext}
    (w : wf Σn) (inj : Property1 Σn)
    (constants : forall c d b, declared_constant Σn c d ->
      d.(cst_body) = Some b -> no_ind_occ kn b)
    (reduce : forall Γ t, typed_term (Σ := Σn) Γ t -> {u : term & PCUICDeepNormal.whred Σn Γ t u})
    (fuelled : forall Γ t typed,
      {k : nat & (reduce Γ t typed).π1 = (reduce_head (Σ := Σn) k Γ t).π1})
    depth i t T ctors projs
    (typed : typing Σn [] t T) (positive : positive_cstr kn source i [] t) :
  positive_cstr kn (arities_block raw ar.(ar_params)
    [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]) i []
    (reduce_cache_argument (sq w) (sq inj) reduce depth [] t (sq (existT _ T typed))).
Proof.
  apply rebuilt_block_preserves_source_positivity.
  exact (reduce_cache_argument_positive_constructor kn constants w inj (sq w) (sq inj)
    reduce fuelled depth source i [] t _ T typed
    (context_bodies_absent_assumptions kn [] assumption_context_nil) positive).
Qed.

Corollary rebuilt_reduced_constructor_positivity_complete {Σn : global_env_ext}
    (w : wf Σn) (inj : Property1 Σn)
    (constants : forall c d b, declared_constant Σn c d ->
      d.(cst_body) = Some b -> no_ind_occ kn b)
    (reduce : forall Γ t, typed_term (Σ := Σn) Γ t -> {u : term & PCUICDeepNormal.whred Σn Γ t u})
    (fuelled : forall Γ t typed,
      {k : nat & (reduce Γ t typed).π1 = (reduce_head (Σ := Σn) k Γ t).π1})
    depth i t T ctors projs
    (typed : typing Σn [] t T) (positive : positive_cstr kn source i [] t) :
  TemplateMetadataCompleteness.eventually (fun fuel => {result & check_positive_cstr kn
    (arities_block raw ar.(ar_params)
      [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs])
    fuel i [] (reduce_cache_argument (sq w) (sq inj) reduce depth [] t
      (sq (existT _ T typed))) = Some result}).
Proof.
  apply positive_constructor_complete.
  exact (rebuilt_block_preserves_reduced_constructor w inj constants reduce fuelled depth
    i t T ctors projs typed positive).
Qed.

(** Prefix validity and freshness discharge the constant-body invariant,
    also when reduction runs with the source block's arities declared. *)
Theorem rebuilt_block_preserves_reduced_constructor_from_prefix
    (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (source_wf : wf (arities_env Σ kn source))
    (inj : Property1 (arities_env Σ kn source))
    (reduce : forall Γ t, typed_term (Σ := arities_env Σ kn source) Γ t ->
      {u : term & PCUICDeepNormal.whred (arities_env Σ kn source) Γ t u})
    (fuelled : forall Γ t typed,
      {k : nat & (reduce Γ t typed).π1 = (reduce_head (Σ := arities_env Σ kn source) k Γ t).π1})
    depth i t T ctors projs
    (typed : typing (arities_env Σ kn source) [] t T)
    (positive : positive_cstr kn source i [] t) :
  positive_cstr kn (arities_block raw ar.(ar_params)
    [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]) i []
    (reduce_cache_argument (sq source_wf) (sq inj) reduce depth [] t (sq (existT _ T typed))).
Proof.
  exact (rebuilt_block_preserves_reduced_constructor source_wf inj
    (inductive_extension_constant_bodies_absent Σ.1 kn (arities_decl source) w fresh)
    reduce fuelled depth i t T ctors projs typed positive).
Qed.

Corollary rebuilt_reduced_constructor_complete_from_prefix
    (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (source_wf : wf (arities_env Σ kn source))
    (inj : Property1 (arities_env Σ kn source))
    (reduce : forall Γ t, typed_term (Σ := arities_env Σ kn source) Γ t ->
      {u : term & PCUICDeepNormal.whred (arities_env Σ kn source) Γ t u})
    (fuelled : forall Γ t typed,
      {k : nat & (reduce Γ t typed).π1 = (reduce_head (Σ := arities_env Σ kn source) k Γ t).π1})
    depth i t T ctors projs
    (typed : typing (arities_env Σ kn source) [] t T)
    (positive : positive_cstr kn source i [] t) :
  TemplateMetadataCompleteness.eventually (fun fuel => {result & check_positive_cstr kn
    (arities_block raw ar.(ar_params)
      [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs])
    fuel i [] (reduce_cache_argument (sq source_wf) (sq inj) reduce depth [] t
      (sq (existT _ T typed))) = Some result}).
Proof.
  apply positive_constructor_complete.
  exact (rebuilt_block_preserves_reduced_constructor_from_prefix w fresh source_wf inj
    reduce fuelled depth i t T ctors projs typed positive).
Qed.

(** Freshness handles the recovered parameters. Constructor arguments and
    conclusion indices may also change their hidden annotations; only their
    computational structure must agree. Recovered typing supplies closure. *)
Theorem rebuilt_block_preserves_constructor_fields i args args' conclusion conclusion'
    s s' ctors projs
    (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (source_parameters : wf_local Σ source.(ind_params))
    (source_closed : closedn 0
      (cstr_canonical (abstract_ind_instance source) kn i source.(ind_params)
        args conclusion s))
    (argument_fields : same_annotation_fields args args')
    (index_fields : map annotation_skeleton conclusion = map annotation_skeleton conclusion')
    (target_closed : closedn 0
      (cstr_canonical (abstract_ind_instance
        (arities_block raw ar.(ar_params)
          [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]))
        kn i ar.(ar_params) args' conclusion' s'))
    (positive : positive_cstr kn source i []
      (cstr_canonical (abstract_ind_instance source) kn i source.(ind_params)
        args conclusion s)) :
  positive_cstr kn (arities_block raw ar.(ar_params)
    [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]) i []
    (cstr_canonical (abstract_ind_instance
      (arities_block raw ar.(ar_params)
        [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]))
      kn i ar.(ar_params) args' conclusion' s').
Proof.
  assert (parameters_closed : closed_ctx ar.(ar_params)).
  { destruct ar.(ar_params_wf) as [target_parameters].
    exact (closed_wf_local w target_parameters). }
  pose proof (positive_canonical_parameter_reannotation kn source i source.(ind_params)
    ar.(ar_params) args conclusion s (squashed_context_readback_definition_shape _ _ parameters)
    (typing_context_fresh_absent kn _ w fresh source_parameters)
    (proj1 (recovered_arity_fields_absent ar w fresh))
    parameters_closed source_closed positive) as rebuilt_parameters.
  eapply positive_canonical_annotation_transport;
    [exact universes|exact (rebuilt_block_positivity_arities ctors projs)|
     apply same_annotation_fields_refl|exact argument_fields|exact index_fields|
     exact target_closed|exact rebuilt_parameters].
Qed.

Corollary rebuilt_constructor_fields_positivity_complete
    i args args' conclusion conclusion' s s' ctors projs
    (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (source_parameters : wf_local Σ source.(ind_params))
    (source_closed : closedn 0
      (cstr_canonical (abstract_ind_instance source) kn i source.(ind_params)
        args conclusion s))
    (argument_fields : same_annotation_fields args args')
    (index_fields : map annotation_skeleton conclusion = map annotation_skeleton conclusion')
    (target_closed : closedn 0
      (cstr_canonical (abstract_ind_instance
        (arities_block raw ar.(ar_params)
          [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]))
        kn i ar.(ar_params) args' conclusion' s'))
    (positive : positive_cstr kn source i []
      (cstr_canonical (abstract_ind_instance source) kn i source.(ind_params)
        args conclusion s)) :
  TemplateMetadataCompleteness.eventually (fun fuel => {result & check_positive_cstr kn
    (arities_block raw ar.(ar_params)
      [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs])
    fuel i []
    (cstr_canonical (abstract_ind_instance
      (arities_block raw ar.(ar_params)
        [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]))
      kn i ar.(ar_params) args' conclusion' s') = Some result}).
Proof.
  apply positive_constructor_complete.
  exact (rebuilt_block_preserves_constructor_fields i args args' conclusion conclusion'
    s s' ctors projs w fresh source_parameters source_closed argument_fields
    index_fields target_closed positive).
Qed.

(** The source and recovered typing certificates discharge both closure
    premises. The conclusion uses the recovered indices. *)
Corollary rebuilt_checked_constructor_fields_positivity_complete
    {Σ' : global_env_ext} i constructor args' conclusion' s' ctors projs cunivs T'
    (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (source_wf : wf (arities_env Σ kn source))
    (target_wf : wf Σ')
    (source_block : on_inductive (lift_typing typing) Σ kn source)
    (typed : on_constructor (lift_typing typing) Σ kn source i body
      body.(ind_indices) constructor cunivs)
    (target_typed : typing Σ' []
      (cstr_canonical (abstract_ind_instance
        (arities_block raw ar.(ar_params)
          [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]))
        kn i ar.(ar_params) args' conclusion' s') T')
    (argument_fields : same_annotation_fields constructor.(cstr_args) args')
    (index_fields : map annotation_skeleton constructor.(cstr_indices) =
      map annotation_skeleton conclusion') :
  TemplateMetadataCompleteness.eventually (fun fuel => {result & check_positive_cstr kn
    (arities_block raw ar.(ar_params)
      [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs])
    fuel i []
    (cstr_canonical (abstract_ind_instance
      (arities_block raw ar.(ar_params)
        [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs]))
      kn i ar.(ar_params) args' conclusion' s') = Some result}).
Proof.
  assert (canonical : constructor.(cstr_type) =
    cstr_canonical (abstract_ind_instance source) kn i source.(ind_params)
      constructor.(cstr_args) constructor.(cstr_indices) body.(ind_sort)).
  { exact typed.(cstr_eq). }
  assert (source_closed : closedn 0 constructor.(cstr_type)).
  { destruct typed.(on_ctype) as [unused [s [sorted conditions]]].
    exact (subject_closed (wfΣ := source_wf) sorted). }
  pose proof (positive := typed.(on_ctype_positive)).
  rw canonical in source_closed. rw canonical in positive.
  exact (rebuilt_constructor_fields_positivity_complete i constructor.(cstr_args) args'
    constructor.(cstr_indices) conclusion' body.(ind_sort) s' ctors projs
    w fresh source_block.(onParams) source_closed argument_fields index_fields
    (subject_closed (wfΣ := target_wf) target_typed) positive).
Qed.

(** Substituted prefix values need only be well typed: freshness supplies
    occurrence absence and typing supplies closure. Exact value agreement is
    unnecessary for transporting a shared open constructor telescope. *)
Theorem rebuilt_block_preserves_constructor_value_replacement
    i (Δ Γ : context) t (σ τ : list term) ctors projs
    (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (source_closed : closedn #|Δ| t)
    (source_length : #|Δ| = (#|Γ| + #|σ|)%nat)
    (value_count : #|σ| = #|τ|)
    (source_typed : All (fun v => {A : term & typing Σ Γ v A}) σ)
    (target_typed : All (fun v => {A : term & typing Σ Γ v A}) τ)
    (positive : positive_cstr kn source i Γ (subst0 σ t)) :
  positive_cstr kn (arities_block raw ar.(ar_params)
    [full_body ar.(ar_params) ar.(ar_body) ar.(ar_shape).(cb_indices) ctors projs])
    i Γ (subst0 τ t).
Proof.
  apply rebuilt_block_preserves_source_positivity.
  eapply positive_constructor_change_substitution;
    [exact source_closed|exact source_length|exact value_count| | |exact positive].
  - pose proof (typed_prefix_values_no_block_occ kn Γ σ w fresh source_typed) as absent.
    eapply forallb_impl; [|exact absent]. intros v member. now move/andP=> [_ hv].
  - exact (typed_prefix_values_no_block_occ kn Γ τ w fresh target_typed).
Qed.

End Recovery.
