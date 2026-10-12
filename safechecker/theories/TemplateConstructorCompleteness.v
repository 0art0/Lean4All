(* Distributed under the terms of the MIT license. *)
(** Formation and certification of canonical constructor types. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICTelescopeWf
  PCUICCumulativitySpec PCUICContextSubst PCUICSubslet.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateFixpointCompleteness TemplateContextCompleteness
  TemplateTelescopeCompleteness TemplateEnvCheck PCUICTelescopeType
  TemplateConstructorCertification PCUICConstructorType TemplateIndCheck TemplateBlockReadback.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
(** The declaration's sorted type supplies the full argument context,
    including local definitions. *)
Lemma source_constructor_context {cf : checker_flags} {Σ : global_env_ext}
    {kn m i body indices constructor universes}
    (w : wf (arities_env Σ kn m))
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes) :
  wf_local (arities_env Σ kn m) (m.(ind_params) ,,, constructor.(cstr_args)).
Proof.
  destruct typed.(on_ctype) as [unused [s [sorted conditions]]].
  rw typed.(cstr_eq) in sorted.
  destruct (it_mkProd_or_LetIn_body (wfΣ := w) _ _ _ _ _ sorted) as [T inner].
  rw app_context_nil_l in inner.
  exact (it_mkProd_or_LetIn_wf_local (wfΣ := w) _ _ _ _ _ inner).
Qed.

Section TransportedFields.
Context {cf : checker_flags} {Σ : global_env_ext} {params : context}
  (w : wf Σ) (inj : Property1 Σ)
  (norm : TypingCertificates.DeepNormalizationIn Σ)
  (comparison : DeclarativeComparisonInjectivity Σ) (budget head : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (rec_compat : annotation_recursive_compatibility (Σ := Σ)).

Corollary named_constructor_arguments_typed_complete kn ninds u constructor
    (typed : wf_local Σ (params ,,, constructor.(cstr_args))) :
  let raw := trans_constructor_body kn ninds #|params| u constructor in
  eventually (fun fuel => forall params', ∥ conv_ctx Σ params' params ∥ -> forall hwparams',
    {result : checked_context_rel (Σ := Σ) params'
      (name_block_context kn ninds #|params'| u raw.(Ast.Env.cstr_args)) &
      (check_context_rel (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
        fuel params' hwparams'
        (name_block_context kn ninds #|params'| u raw.(Ast.Env.cstr_args)) = Some result) *
      ∥ conv_ctx Σ (params' ,,, result.π1) (params ,,, constructor.(cstr_args)) ∥}).
Proof.
  intro raw.
  destruct (check_context_rel_complete w inj norm comparison budget head guards rec_compat
    (All_local_env_app_inv typed).2) as [bound complete].
  exists bound. intros fuel enough params' contexts hwparams'.
  assert (lengths : #|params'| = #|params|).
  { destruct contexts as [contexts0]. exact (All2_fold_length contexts0). }
  rw lengths (proj1 (translated_constructor_naming kn ninds #|params| u constructor)).
  exact (complete fuel enough params' contexts hwparams').
Qed.

Corollary constructor_indices_typed_recovered_complete
    {indices constructor}
    (typed : ctx_inst (typing Σ) (params ,,, constructor.(cstr_args))
      constructor.(cstr_indices) (List.rev (lift_context #|constructor.(cstr_args)| 0 indices)))
    (arguments_typed : wf_local Σ (params ,,, constructor.(cstr_args)))
    (arity : wf_local Σ (params ,,, indices)) :
  eventually (fun fuel => forall Γ',
    ∥ conv_ctx Σ Γ' (params ,,, constructor.(cstr_args)) ∥ ->
    forall Ξ' hwΓ' hΞ',
    ∥ conv_ctx Σ (Γ' ,,, List.rev Ξ')
      (params ,,, constructor.(cstr_args) ,,,
        lift_context #|constructor.(cstr_args)| 0 indices) ∥ ->
    {result & (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
      fuel Γ' hwΓ' [] [] (sq (emptyslet Σ Γ')) Ξ' hΞ'
      (map trans constructor.(cstr_indices)) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
        Γ' constructor.(cstr_indices) result.π1 Ξ' ∥}).
Proof.
  assert (source : wf_local Σ
    (params ,,, constructor.(cstr_args) ,,,
      List.rev (List.rev (lift_context #|constructor.(cstr_args)| 0 indices)))).
  { rw List.rev_involutive.
    exact (weakening_wf_local (wfΣ := w) arity arguments_typed). }
  destruct (check_ctx_inst_recovered_complete w inj norm comparison budget head guards
    rec_compat typed source) as [bound complete].
  exists bound. intros fuel enough Γ' contexts Ξ' hwΓ' hΞ' telescopes.
  apply (complete fuel enough Γ' contexts Ξ' hwΓ' hΞ').
  rw List.rev_involutive. exact telescopes.
Qed.

(** Parameter, argument and arity recovery provide precisely the context
    comparisons needed here. Lifting the recovered arity indices is handled
    by [conv_ctx_insert], rather than an additional compatibility hypothesis. *)
Corollary constructor_indices_typed_fields_complete
    {indices constructor}
    (typed : ctx_inst (typing Σ) (params ,,, constructor.(cstr_args))
      constructor.(cstr_indices) (List.rev (lift_context #|constructor.(cstr_args)| 0 indices)))
    (arguments_typed : wf_local Σ (params ,,, constructor.(cstr_args)))
    (arity : wf_local Σ (params ,,, indices)) :
  eventually (fun fuel => forall params' args' indices',
    ∥ conv_ctx Σ params' params ∥ ->
    ∥ conv_ctx Σ (params' ,,, args')
      (params ,,, constructor.(cstr_args)) ∥ ->
    ∥ conv_ctx Σ (params' ,,, indices')
      (params ,,, indices) ∥ ->
    ∥ wf_local Σ (params' ,,, indices') ∥ ->
    forall hwΓ' hΞ',
    {result & (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
      fuel (params' ,,, args') hwΓ' [] [] (sq (emptyslet Σ (params' ,,, args')))
      (List.rev (lift_context #|args'| 0 indices')) hΞ'
      (map trans constructor.(cstr_indices)) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
        (params' ,,, args') constructor.(cstr_indices) result.π1
        (List.rev (lift_context #|args'| 0 indices')) ∥}).
Proof.
  destruct (constructor_indices_typed_recovered_complete typed arguments_typed arity) as [bound complete].
  exists bound. intros fuel enough params' args' indices' parameters arguments arities localindices
    hwΓ' hΞ'.
  apply (complete fuel enough (params' ,,, args') arguments
    (List.rev (lift_context #|args'| 0 indices')) hwΓ' hΞ').
  rw List.rev_involutive.
  destruct parameters as [parameters0]. destruct arguments as [arguments0].
  destruct arities as [arities0]. destruct hwΓ' as [base].
  destruct localindices as [localindices0].
  exact (sq (conv_ctx_insert w parameters0 arguments0 arities0 base localindices0)).
Qed.

(** The same index result for the named input of a translated declaration. *)
Corollary named_constructor_indices_typed_complete {kn ninds u indices constructor}
    (typed : ctx_inst (typing Σ) (params ,,, constructor.(cstr_args))
      constructor.(cstr_indices) (List.rev (lift_context #|constructor.(cstr_args)| 0 indices)))
    (arguments_typed : wf_local Σ (params ,,, constructor.(cstr_args)))
    (arity : wf_local Σ (params ,,, indices)) :
  let raw := trans_constructor_body kn ninds #|params|
    u constructor in
  eventually (fun fuel => forall params' args' indices',
    ∥ conv_ctx Σ params' params ∥ ->
    ∥ conv_ctx Σ (params' ,,, args')
      (params ,,, constructor.(cstr_args)) ∥ ->
    ∥ conv_ctx Σ (params' ,,, indices')
      (params ,,, indices) ∥ ->
    ∥ wf_local Σ (params' ,,, indices') ∥ ->
    forall hwΓ' hΞ',
    {result & (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
      fuel (params' ,,, args') hwΓ' [] [] (sq (emptyslet Σ (params' ,,, args')))
      (List.rev (lift_context #|args'| 0 indices')) hΞ'
      (map (name_inductive_block kn ninds (#|params'| + #|raw.(Ast.Env.cstr_args)|)
        u) raw.(Ast.Env.cstr_indices)) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing Σ Γ Conv a a' A)
        (params' ,,, args') constructor.(cstr_indices) result.π1
        (List.rev (lift_context #|args'| 0 indices')) ∥}).
Proof.
  intro raw.
  destruct (constructor_indices_typed_fields_complete typed arguments_typed arity) as [bound complete].
  exists bound. intros fuel enough params' args' indices' parameters arguments arities localindices
    hwΓ' hΞ'.
  assert (lengths : #|params'| = #|params|).
  { destruct parameters as [parameters0]. exact (All2_fold_length parameters0). }
  rw lengths (proj1 (proj2 (translated_constructor_naming kn ninds #|params|
    u constructor))).
  exact (complete fuel enough params' args' indices' parameters arguments arities localindices
    hwΓ' hΞ').
Qed.
End TransportedFields.

Lemma source_constructor_indices_typing {cf : checker_flags} {Σ : global_env_ext}
    {kn m i body indices constructor universes}
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes) :
  ctx_inst (typing (arities_env Σ kn m)) (m.(ind_params) ,,, constructor.(cstr_args))
    constructor.(cstr_indices) (List.rev (lift_context #|constructor.(cstr_args)| 0 indices)).
Proof.
  eapply ctx_inst_impl; [exact typed.(on_cindices)|].
  intros t A ht. exact (unlift_TermTyp ht).
Qed.

Section SourceFields.
Context {cf : checker_flags} {Σ : global_env_ext} {kn m}
  (w : wf (arities_env Σ kn m))
  (inj : Property1 (arities_env Σ kn m))
  (norm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn m))
  (comparison : DeclarativeComparisonInjectivity (arities_env Σ kn m))
  (budget head : nat)
  (guards : forall kind Γ ds, {guard kind (arities_env Σ kn m) Γ ds} +
    {~ guard kind (arities_env Σ kn m) Γ ds})
  (rec_compat : annotation_recursive_compatibility (Σ := arities_env Σ kn m)).

Corollary source_constructor_arguments_complete {i body indices constructor universes}
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes) :
  uniform_context_reconstruction w inj norm comparison budget head guards
    m.(ind_params) constructor.(cstr_args).
Proof.
  exact (check_context_rel_complete w inj norm comparison budget head guards rec_compat
    (All_local_env_app_inv (source_constructor_context w typed)).2).
Qed.

(** This is the argument-context input used by [check_constructor], with the
    recursive references of the translated declaration named first. *)
Corollary named_source_constructor_arguments_complete {ninds i body indices constructor universes}
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes) :
  let raw := trans_constructor_body kn ninds #|m.(ind_params)|
    (abstract_ind_instance m) constructor in
  eventually (fun fuel => forall params',
    ∥ conv_ctx (arities_env Σ kn m) params' m.(ind_params) ∥ -> forall hwparams',
    {result : checked_context_rel (Σ := arities_env Σ kn m) params'
      (name_block_context kn ninds #|params'| (abstract_ind_instance m) raw.(Ast.Env.cstr_args)) &
      (check_context_rel (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
        fuel params' hwparams'
        (name_block_context kn ninds #|params'| (abstract_ind_instance m) raw.(Ast.Env.cstr_args))
        = Some result) *
      ∥ conv_ctx (arities_env Σ kn m) (params' ,,, result.π1)
        (m.(ind_params) ,,, constructor.(cstr_args)) ∥}).
Proof.
  exact (named_constructor_arguments_typed_complete w inj norm comparison budget head
    guards rec_compat kn ninds (abstract_ind_instance m) constructor
    (source_constructor_context w typed)).
Qed.
(** The fixed-telescope specialization of index recovery has a single bound
    for every converted argument context. *)
Corollary source_constructor_indices_complete {i body indices constructor universes}
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes) :
  eventually (fun fuel => forall Γ',
    ∥ conv_ctx (arities_env Σ kn m) Γ' (m.(ind_params) ,,, constructor.(cstr_args)) ∥ ->
    forall hwΓ' hΞ,
    {result & (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
      fuel Γ' hwΓ' [] [] (sq (emptyslet (arities_env Σ kn m) Γ'))
      (List.rev (lift_context #|constructor.(cstr_args)| 0 indices)) hΞ
      (map trans constructor.(cstr_indices)) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing (arities_env Σ kn m) Γ Conv a a' A)
        Γ' constructor.(cstr_indices) result.π1
        (List.rev (lift_context #|constructor.(cstr_args)| 0 indices)) ∥}).
Proof.
  apply (check_ctx_inst_complete w inj norm comparison budget head guards rec_compat).
  eapply ctx_inst_impl; [exact typed.(on_cindices)|].
  intros t A ht. exact (unlift_TermTyp ht).
Qed.

(** The arity stage supplies the index context. Conversion of the full
    recovered context then suffices to check the source constructor indices
    against any recovered telescope, without assuming their typing there. *)
Corollary source_constructor_indices_recovered_complete
    {i body indices constructor universes}
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes)
    (arity : wf_local (arities_env Σ kn m) (m.(ind_params) ,,, indices)) :
  eventually (fun fuel => forall Γ',
    ∥ conv_ctx (arities_env Σ kn m) Γ' (m.(ind_params) ,,, constructor.(cstr_args)) ∥ ->
    forall Ξ' hwΓ' hΞ',
    ∥ conv_ctx (arities_env Σ kn m) (Γ' ,,, List.rev Ξ')
      (m.(ind_params) ,,, constructor.(cstr_args) ,,,
        lift_context #|constructor.(cstr_args)| 0 indices) ∥ ->
    {result & (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
      fuel Γ' hwΓ' [] [] (sq (emptyslet (arities_env Σ kn m) Γ')) Ξ' hΞ'
      (map trans constructor.(cstr_indices)) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing (arities_env Σ kn m) Γ Conv a a' A)
        Γ' constructor.(cstr_indices) result.π1 Ξ' ∥}).
Proof.
  exact (constructor_indices_typed_recovered_complete w inj norm comparison budget head
    guards rec_compat (source_constructor_indices_typing typed)
    (source_constructor_context w typed) arity).
Qed.

(** Parameter, argument and arity recovery provide precisely the context
    comparisons needed here. Lifting the recovered arity indices is handled
    by [conv_ctx_insert], rather than an additional compatibility hypothesis. *)
Corollary source_constructor_indices_fields_complete
    {i body indices constructor universes}
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes)
    (arity : wf_local (arities_env Σ kn m) (m.(ind_params) ,,, indices)) :
  eventually (fun fuel => forall params' args' indices',
    ∥ conv_ctx (arities_env Σ kn m) params' m.(ind_params) ∥ ->
    ∥ conv_ctx (arities_env Σ kn m) (params' ,,, args')
      (m.(ind_params) ,,, constructor.(cstr_args)) ∥ ->
    ∥ conv_ctx (arities_env Σ kn m) (params' ,,, indices')
      (m.(ind_params) ,,, indices) ∥ ->
    ∥ wf_local (arities_env Σ kn m) (params' ,,, indices') ∥ ->
    forall hwΓ' hΞ',
    {result & (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
      fuel (params' ,,, args') hwΓ' [] [] (sq (emptyslet (arities_env Σ kn m) (params' ,,, args')))
      (List.rev (lift_context #|args'| 0 indices')) hΞ'
      (map trans constructor.(cstr_indices)) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing (arities_env Σ kn m) Γ Conv a a' A)
        (params' ,,, args') constructor.(cstr_indices) result.π1
        (List.rev (lift_context #|args'| 0 indices')) ∥}).
Proof.
  exact (constructor_indices_typed_fields_complete w inj norm comparison budget head
    guards rec_compat (source_constructor_indices_typing typed)
    (source_constructor_context w typed) arity).
Qed.

(** The same index result for the named input of a translated declaration. *)
Corollary named_source_constructor_indices_complete {ninds i body indices constructor universes}
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes)
    (arity : wf_local (arities_env Σ kn m) (m.(ind_params) ,,, indices)) :
  let raw := trans_constructor_body kn ninds #|m.(ind_params)|
    (abstract_ind_instance m) constructor in
  eventually (fun fuel => forall params' args' indices',
    ∥ conv_ctx (arities_env Σ kn m) params' m.(ind_params) ∥ ->
    ∥ conv_ctx (arities_env Σ kn m) (params' ,,, args')
      (m.(ind_params) ,,, constructor.(cstr_args)) ∥ ->
    ∥ conv_ctx (arities_env Σ kn m) (params' ,,, indices')
      (m.(ind_params) ,,, indices) ∥ ->
    ∥ wf_local (arities_env Σ kn m) (params' ,,, indices') ∥ ->
    forall hwΓ' hΞ',
    {result & (check_ctx_inst (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
      fuel (params' ,,, args') hwΓ' [] [] (sq (emptyslet (arities_env Σ kn m) (params' ,,, args')))
      (List.rev (lift_context #|args'| 0 indices')) hΞ'
      (map (name_inductive_block kn ninds (#|params'| + #|raw.(Ast.Env.cstr_args)|)
        (abstract_ind_instance m)) raw.(Ast.Env.cstr_indices)) = Some result) *
      ∥ cumul_ctx_inst (fun Γ a a' A => cumulSpec0 typing (arities_env Σ kn m) Γ Conv a a' A)
        (params' ,,, args') constructor.(cstr_indices) result.π1
        (List.rev (lift_context #|args'| 0 indices')) ∥}).
Proof.
  exact (named_constructor_indices_typed_complete w inj norm comparison budget head
    guards rec_compat (source_constructor_indices_typing typed)
    (source_constructor_context w typed) arity).
Qed.
End SourceFields.

Section Certification.
Context {cf : checker_flags} {Σ : global_env_ext} (settings : validation_settings Σ).

(** This result applies to each reconstructed candidate, at the recovery
    fuel itself. There is no bound depending on its chosen annotations. *)
Theorem cstr_fields_certification_complete
    {kn i u md body params args indices values s r raw}
    (declared : declared_inductive Σ (mkInd kn i) md body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : body.(ind_indices)@[u] = indices)
    (same_sort : body.(ind_sort)@[u] = s)
    (arguments : ∥ wf_local Σ (params ,,, args) ∥)
    (instance : ∥ ctx_inst (typing Σ) (params ,,, args) values
      (List.rev (lift_context #|args| 0 indices)) ∥)
    (relevant : isSortRel s r)
    (original : sorted_term (Σ := Σ) [] raw)
    (erased : trans original.π1 = trans (cstr_canonical u kn i params args values s)) fuel :
  {result & (certify_constructor_type (sq settings.(validation_environment))
    (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
    (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
    settings.(validation_conversion_budget) settings.(validation_head_fuel)
    settings.(validation_guard) fuel kn i u params args indices values s
    arguments instance raw original = Some result) * (relevance_of_sort result.π1 = r)}.
Proof.
  destruct (certify_constructor_type_complete (sq settings.(validation_environment))
    (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
    (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
    settings.(validation_conversion_budget) settings.(validation_head_fuel)
    settings.(validation_guard) settings.(validation_environment) declared consistent
    parameters arity_indices same_sort arguments instance original erased fuel)
    as [result accepted].
  exists result. split; [exact accepted|].
  assert (sorted : ∥ typing Σ [] (cstr_canonical u kn i params args values s)
    (tSort (it_sort_of_prod params (it_sort_of_prod args s))) ∥).
  { destruct arguments as [arguments0]. destruct instance as [instance0]. apply sq.
    apply (cstr_canonical_typing settings.(validation_environment) arguments0).
    rw -same_sort.
    exact (constructor_conclusion_from_indices settings.(validation_environment)
      declared consistent parameters arity_indices arguments0 instance0). }
  destruct sorted as [sorted0].
  rw (rebuilt_type_relevance settings sorted0 result) !relevance_it_sort_of_prod.
  exact relevant.
Qed.

Corollary cstr_canonical_certification_complete {u kn i params args indices s r}
    (arguments : wf_local Σ (params ,,, args))
    (conclusion : typing Σ (params ,,, args)
      (tInd (mkInd kn i) u (to_extended_list_k params #|args| ++ indices)) (tSort s))
    (relevant : isSortRel s r) :
  eventually (fun fuel => forall raw (original : sorted_term (Σ := Σ) [] raw) hw,
    trans original.π1 = trans (cstr_canonical u kn i params args indices s) ->
    {result & (certify_rebuilt_type (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_guard) fuel [] hw raw
      (cstr_canonical u kn i params args indices s) original = Some result) *
      (relevance_of_sort result.π1 = r)}).
Proof.
  apply (certify_rebuilt_type_relevant_complete settings
    (cstr_canonical_typing settings.(validation_environment) arguments conclusion)).
  change (relevance_of_sort (it_sort_of_prod params (it_sort_of_prod args s)) = r).
  rw !relevance_it_sort_of_prod. exact relevant.
Qed.
End Certification.

(** A source declaration already provides a sorted canonical constructor.
    Certification is therefore complete independently of which annotations
    inference chose for the same erased type. This is a certification-stage
    result; reconstruction of the arguments and indices is separate. *)
Theorem source_constructor_certification_complete {cf : checker_flags}
    {Σ : global_env_ext} {kn m i body indices constructor universes}
    (settings : validation_settings (arities_env Σ kn m))
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes) :
  eventually (fun fuel => forall raw
    (original : sorted_term (Σ := arities_env Σ kn m) [] raw) hw,
    trans original.π1 = trans constructor.(cstr_type) ->
    {result & (certify_rebuilt_type (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_conversion_budget) settings.(validation_head_fuel)
      settings.(validation_guard) fuel [] hw raw
      (cstr_canonical (abstract_ind_instance m) kn i m.(ind_params)
        constructor.(cstr_args) constructor.(cstr_indices) body.(ind_sort)) original
      = Some result) *
      (relevance_of_sort result.π1 = body.(ind_relevance))}).
Proof.
  pose proof (sorted := typed.(on_ctype)).
  destruct sorted as [unused [s [sorted [unused' relevant]]]].
  pose proof (canonical := typed.(cstr_eq)).
  change (constructor.(cstr_type) = cstr_canonical (abstract_ind_instance m) kn i
    m.(ind_params) constructor.(cstr_args) constructor.(cstr_indices) body.(ind_sort))
    in canonical.
  rw canonical in sorted.
  destruct (certify_rebuilt_type_relevant_complete settings sorted relevant)
    as [bound complete].
  exists bound. intros fuel enough raw original hw erased.
  rw canonical in erased. exact (complete fuel enough raw original hw erased).
Qed.
