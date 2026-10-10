(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of case annotation recovery components *)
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
  TemplateGlobalHeadCompleteness TemplateGlobalApplicationCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma variable_certificates_complete {cf : checker_flags} {Σ : global_env_ext} Γ args
    (hwΓ : ∥ wf_local Σ Γ ∥)
    (variables : Forall (fun a => match a with tRel n => n < #|Γ| | _ => False end) args) :
  {certificates & variable_certificates Γ hwΓ args = Some certificates}.
Proof.
  induction args as [|arg args ih]; [eexists; reflexivity|].
  pose proof (head := Forall_inv variables).
  pose proof (tail := Forall_inv_tail variables).
  destruct arg; cbn in head; try contradiction.
  destruct (nth_error Γ n) as [decl|] eqn:lookup.
  - cbn [variable_certificates]. eapply from_some_success; [exact lookup|].
    intro certificate. destruct (ih tail) as [rest success]. rw success.
    eexists; reflexivity.
  - apply nth_error_None in lookup. lia.
Qed.

Lemma index_variable_certificates_complete {cf : checker_flags} {Σ : global_env_ext}
    Γ params u indices
    (hw : ∥ wf_local Σ (Γ ,,, inst_case_context params u indices) ∥) :
  {certificates & variable_certificates (Γ ,,, inst_case_context params u indices)
    hw (to_extended_list indices) = Some certificates}.
Proof.
  apply variable_certificates_complete.
  eapply Forall_impl; [exact (to_extended_list_lift_above indices)|].
  intros arg [n [-> bound]]. cbn.
  unfold app_context, inst_case_context. len.
Qed.

(** Names come from Template; bodies, types and sorts come from the declaration.
    A valid reference cache is recovered exactly by this operation. *)
Lemma restore_context_names (Δ : context) : map2 set_binder_name (map decl_name Δ) Δ = Δ.
Proof. induction Δ as [|[na body A s] Δ ih]; cbn; [reflexivity|now rw ih]. Qed.

Lemma recover_context_cache {Δ declaration raw_names}
    (names : raw_names = map decl_name Δ) (cache : eq_context_upto_names Δ declaration) :
  map2 set_binder_name raw_names declaration = Δ.
Proof.
  rw names -(eq_context_upto_names_map2_set_binder_name_eq (map decl_name Δ) Δ declaration cache).
  apply restore_context_names.
Qed.

Section Parameters.
Context {cf : checker_flags} {Σ : global_env_ext}
  (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).

(** Parameter inference retains subjects and readback. The comparison may be
    non-reflexive, for example after cast removal or eta expansion. *)
Lemma recover_terms_complete {Γ raws args} (hwΓ : ∥ wf_local Σ Γ ∥)
    (ready : All2 (argument_inference_agreement infer Γ) raws args) :
  {result & (recover_terms infer Γ hwΓ raws = Some result) *
    All2 (fun a a' => ∥ {A & cumulSpec0 typing Σ Γ Conv a a' A} ∥) args result.π1}.
Proof.
  induction ready as [|raw arg raws args head tail ih].
  - eexists. split; [reflexivity|constructor].
  - destruct (head hwΓ) as [[a [A hpf]] [found compared]].
    destruct ih as [[out readout] [success comparisons]].
    cbn [recover_terms]. rw found success.
    eexists. split; [reflexivity|]. constructor; [exact compared|exact comparisons].
Qed.
End Parameters.

Section KnownArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotation_normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

(** An argument's original inferred type may differ from the target domain.
    Complete conversion checking transports the retained certificate. *)
Lemma check_argument_certificates_complete Γ (hwΓ : ∥ wf_local Σ Γ ∥) Δ args
    (typed : ∥ ctx_inst (typing Σ) Γ args Δ ∥) fuel (enough : #|Δ| <= fuel)
    (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev Δ) ∥)
    (certificates : All (metadata_result (Σ := Σ) Γ) args) :
  exists result, check_argument_certificates (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    normalize conversion_budget head_fuel fuel Γ hwΓ Δ hwΔ args certificates
    = Some result.
Proof.
  destruct typed as [typed].
  induction typed as [|na sd A a args Δ ha tail ih|na sd b A args Δ tail ih]
    in fuel, enough, hwΔ, certificates |- *.
  - destruct fuel; eexists; reflexivity.
  - destruct fuel as [|fuel]; [cbn in enough; lia|]. depelim certificates.
    cbn [check_argument_certificates split_argument_certificates vass vdef].
    match goal with h : metadata_result _ _ |- _ => destruct h as [I hI] end.
    destruct (check_metadata_inferred_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel (telescope_head_univ (sq wfΣ) hwΔ) I hI
      (sq ha)) as [argument success].
    rw success. destruct (ih fuel ltac:(cbn in enough; rw subst_telescope_length; lia)
      (telescope_argument_context_sq (sq wfΣ) hwΔ argument) certificates) as [result accepted].
    rw accepted. eexists. reflexivity.
  - destruct fuel as [|fuel]; [cbn in enough; lia|]. cbn [check_argument_certificates vass vdef].
    destruct (ih fuel ltac:(cbn in enough; rw subst_telescope_length; lia)
      (telescope_definition_context_sq (sq wfΣ) hwΔ) certificates) as [result accepted].
    rw accepted. eexists. reflexivity.
Qed.
End KnownArguments.

Lemma reconstructed_case_constraints {cf : checker_flags} {Σ : global_env_ext}
    {ci md id p params' ret' ps' indices'}
    (source : case_annotation_constraints (Σ := Σ) ci p p.(psort) md id p.(pindices))
    (count : #|params'| = #|p.(pparams)|)
    (sorts : compare_sort Σ Conv p.(psort) ps') :
  case_annotation_constraints (Σ := Σ) ci
    {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
       preturn := ret'; psort := ps'; pindices := indices' |} ps' md id indices'.
Proof.
  destruct source as [npars [pars names] instance cache elimination relevance finite eta indices sort].
  constructor; cbn; try assumption; try reflexivity.
  - split; [now rw count|exact names].
  - destruct p.(psort), ps'; cbn in sorts; try contradiction;
      destruct id.(ind_kelim) as [[| |]|]; cbn in elimination |- *; exact elimination.
  - destruct p.(psort), ps'; cbn in sorts; try contradiction;
      cbn in relevance |- *; exact relevance.
Qed.

(** ** Certified argument typings

    The theory lemmas below compare canonical inductive applications, so they
    need each argument's typing as a derivation, not as the elaborator's
    squashed certificate.  Both kinds of argument the applications carry are
    typed here: the parameters, which the reference instance types, and the
    index variables, which the context does. *)
Lemma lift_typed_certificates {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ args} Δ (hwΔ : wf_local Σ (Γ ,,, Δ))
    (certificates : All (fun a => ∑ A, typing Σ Γ a A) args) :
    All (fun a => ∑ A, typing Σ (Γ ,,, Δ) a A) (map (lift0 #|Δ|) args).
Proof.
  induction certificates as [|arg args [A ht] tail ih]; cbn; [constructor|].
  constructor; [|exact ih].
  exists (lift0 #|Δ| A). exact (weakening Σ Γ Δ _ _ wfΣ hwΔ ht).
Qed.

Lemma to_extended_list_typed {cf : checker_flags} {Σ : global_env_ext} {Γ}
    (Δ Ξ : context) (size : #|Ξ| = #|Δ|) (hwΔ : wf_local Σ (Γ ,,, Δ)) :
    All (fun a => ∑ A, typing Σ (Γ ,,, Δ) a A) (to_extended_list Ξ).
Proof.
  pose proof (shapes := to_extended_list_lift_above Ξ).
  induction (to_extended_list Ξ) as [|a l ih] in shapes |- *; [constructor|].
  pose proof (head := Forall_inv shapes).
  constructor; [|exact (ih (Forall_inv_tail shapes))].
  destruct a; try (exfalso; destruct head as [m [absurd bd]]; discriminate absurd).
  assert (bound : n < #|Γ ,,, Δ|)
    by (destruct head as [m [same bd]]; injection same as <-;
        unfold app_context; len; try lia).
  apply nth_error_Some in bound.
  destruct (nth_error (Γ ,,, Δ) n) as [decl|] eqn:found; [|contradiction].
  exists (lift0 (S n) decl.(decl_type)). eapply type_Rel; [exact hwΔ|exact found].
Qed.

Section PredicateCertificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The reference predicate supplies its canonical inductive application.
    Comparing only the parameters transports that application to the new
    index context, before the scrutinee binder has been constructed. *)
Lemma reconstructed_predicate_head {Γ ind md id u params params'}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ params params'
      (List.rev (subst_instance u md.(ind_params))))
    (reference : wf_local Σ
      (Γ ,,, inst_case_context params u (ind_predicate_context ind md id))) :
    typing Σ
      (Γ ,,, inst_case_context params' u (expand_lets_ctx md.(ind_params) id.(ind_indices)))
      (tInd ind u (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) params' ++
        to_extended_list (expand_lets_ctx md.(ind_params) id.(ind_indices))))
      (tSort id.(ind_sort)@[u]).
Proof.
  pose proof (hwPars := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ declared instance).1).
  unfold ind_telescope in hwPars.
  change (wf_local Σ (Γ ,,, map (subst_instance u) (md.(ind_params) ,,, id.(ind_indices)))) in hwPars.
  rw /app_context map_app -app_assoc in hwPars.
  pose proof (parameter_context := (All_local_env_app_inv hwPars).1).
  pose proof (left := cumul_ctx_inst_left parameters).
  destruct (cumul_ctx_inst_subslet (wfΣ := wfΣ) parameter_context parameters)
    as [right [sp [sp' [sub [sub' compared]]]]].
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (bound := ctx_inst_length left).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  assert (count' : context_assumptions md.(ind_params) = #|params'|).
  { pose proof (bound := ctx_inst_length right).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  pose proof (contexts := alpha_case_indices_ctx_cc (wfΣ := wfΣ) hwΓ declared instance instance
    ltac:(apply cmp_universe_instance_refl; intro z; reflexivity) count count' sub sub' compared).
  rw inst_case_ind_predicate_context in reference.
  rw (case_predicate_head_args count (subst_instance_id_mdecl Σ u md instance)) in reference.
  pose proof (oldhead := wf_local_vass_typ reference).
  pose (indices := expand_lets_ctx md.(ind_params) id.(ind_indices)).
  pose (Δ := inst_case_context params' u indices).
  pose (hwΔ := recovered_index_context_wf wfΣ hwΓ declared instance right).
  assert (size : #|Δ| = #|indices|) by (unfold Δ, inst_case_context; now len).
  assert (source : typing Σ (Γ ,,, Δ)
    (tInd ind u (map (lift0 #|indices|) params ++ to_extended_list indices))
    (tSort id.(ind_sort)@[u])).
  { eapply context_cumulativity_typing; [|exact hwΔ|exact oldhead].
    apply conv_ctx_cumul_ctx.
    exact (conv_ctx_sym (wfΣ := wfΣ) (typing_wf_local oldhead) hwΔ contexts). }
  pose proof (walk := typed_inductive_arguments wfΣ declared source).
  destruct (index_variable_certificates_complete Γ params' u indices (sq hwΔ))
    as [vars found].
  pose (lifted := lift_typed_certificates wfΣ Δ hwΔ (argument_certificates_typed right)).
  assert (typedargs : All (fun a => ∑ A, typing Σ (Γ ,,, Δ) a A)
    (map (lift0 #|indices|) params' ++ to_extended_list indices)).
  { rw -size.
    exact (All_app_inv _ _ _ lifted
      (to_extended_list_typed Δ indices (eq_sym size) hwΔ)). }
  assert (argcomparisons : All2 (cmp_at (Σ := Σ) (Γ ,,, Δ))
    (map (lift0 #|indices|) params ++ to_extended_list indices)
    (map (lift0 #|indices|) params' ++ to_extended_list indices)).
  { apply All2_app.
    - rw -size. apply All2_map. eapply All2_impl; [exact (cumul_ctx_inst_All2 parameters)|].
      intros a a' [A [conversion [typed typed']]].
      exact (cmp_at_lift (wfΣ := wfΣ) hwΔ typed conversion).
    - apply All2_same. intro a. exact cmp_at_refl. }
  pose proof (full := ctx_inst_cmp_at_typed (wfΣ := wfΣ) walk typedargs argcomparisons).
  pose proof (hwTel := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΔ declared instance).1).
  pose proof (arguments := (cumul_ctx_inst_subslet (wfΣ := wfΣ) hwTel full).1).
  exact (type_Ind Σ (Γ ,,, Δ) ind u _ md id hwΔ declared instance arguments).
Qed.
End PredicateCertificates.

Section PredicateCertificateChecking.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotation_normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

Lemma certify_predicate_context_complete Γ (hwΓ : ∥ wf_local Σ Γ ∥) ind md id u params cache
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ∥ ctx_inst (typing Σ) Γ params
      (List.rev (subst_instance u md.(ind_params))) ∥)
    (cached : eq_context_upto_names cache (ind_predicate_context ind md id))
    (head : ∥ typing Σ
      (Γ ,,, inst_case_context params u (expand_lets_ctx md.(ind_params) id.(ind_indices)))
      (tInd ind u (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) params ++
        to_extended_list (expand_lets_ctx md.(ind_params) id.(ind_indices))))
      (tSort id.(ind_sort)@[u]) ∥) :
    {result & certify_predicate_context (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      Γ hwΓ ind md id u params cache declared instance parameters cached = Some result}.
Proof.
  unfold certify_predicate_context.
  (* the index context's certificate is the one the function built *)
  match goal with
  | |- context [variable_certificates _ ?hw _] =>
    destruct (index_variable_certificates_complete Γ params u
      (expand_lets_ctx md.(ind_params) id.(ind_indices)) hw) as [vars found]
  end.
  rw found.
  destruct (argument_certificates_complete wfΣ parameters) as [certs reading].
  rw reading.
  assert (size : #|inst_case_context params u (expand_lets_ctx md.(ind_params) id.(ind_indices))| =
    #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) by (unfold inst_case_context; now len).
  pose proof (arguments := map_squash (fun h =>
    typed_inductive_arguments wfΣ declared h) head).
  rw -size in arguments.
  match goal with
  | |- context [check_argument_certificates _ _ _ _ _ _ _ ?fuel ?Γ' ?hw ?tel ?hwTel ?args ?certs'] =>
    destruct (answers (check_argument_certificates_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel Γ' hw tel args arguments fuel
      ltac:(now rw List.length_rev) hwTel certs')) as [checked success]
  end.
  rw success. eexists; reflexivity.
Qed.

(** The checker bound is the declared telescope length, independent of the
    sizes of the annotations reconstructed inside parameter terms. *)
Theorem certify_reconstructed_predicate_context Γ (hwΓ : ∥ wf_local Σ Γ ∥) ind md id u
    reference_params params cache
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ∥ ctx_inst (typing Σ) Γ params
      (List.rev (subst_instance u md.(ind_params))) ∥)
    (compared : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ reference_params params
      (List.rev (subst_instance u md.(ind_params))) ∥)
    (cached : eq_context_upto_names cache (ind_predicate_context ind md id))
    (reference : ∥ wf_local Σ
      (Γ ,,, inst_case_context reference_params u (ind_predicate_context ind md id)) ∥) :
    {result & certify_predicate_context (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      Γ hwΓ ind md id u params cache declared instance parameters cached = Some result}.
Proof.
  apply certify_predicate_context_complete.
  exact (sq3 (fun g c r => reconstructed_predicate_head wfΣ g declared instance c r)
    hwΓ compared reference).
Qed.
End PredicateCertificateChecking.

Lemma typed_constructor_arguments {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ind k u args T md id cd}
    (declared : declared_constructor Σ (ind, k) md id cd)
    (typed : typing Σ Γ (tConstruct ind k u args) T) :
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)).
Proof.
  depind typed.
  - assert (same : mdecl = md /\ idecl = id /\ cdecl = cd).
    { pose proof declared as left. pose proof d as right.
      unshelve eapply declared_constructor_to_gen in left; tea.
      unshelve eapply declared_constructor_to_gen in right; tea.
      destruct (declared_constructor_inj left right) as [same_md [same_id same_cd]].
      split; [exact same_md|]. split; [exact same_id|exact (eq_sym same_cd)]. }
    destruct same as [-> [-> ->]]. assumption.
  - eauto.
Qed.

Lemma constructor_typing_from_motive_application {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci p md id indices c f s T U}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (hwPredicate : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (arguments : ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
      (List.rev (ind_telescope md id p.(puinst))))
    (application : typing Σ Γ
      (mkApps f (app_spine (case_predicate_context ci.(ci_ind) md id p) s T (indices ++ [c]))) U) :
    typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)).
Proof.
  destruct (predicate_spine_subst_split (wfΣ := wfΣ) hwΓ declared shape instance
    hwPredicate cache arguments) as [na [sd [ty [Δ [sub [context [computed [walk [typed [names head]]]]]]]]]].
  assert (length : #|indices ++ [c]| = context_assumptions (case_predicate_context ci.(ci_ind) md id p)).
  { pose proof (bound := ctx_inst_length walk).
    rw context_assumptions_rev in bound. rw context. cbn. rw length_app. cbn. lia. }
  pose proof (full := ctx_inst_of_app_spine length application).
  rw context in full. cbn [List.rev app_context] in full.
  assert (count : context_assumptions (List.rev Δ) = #|indices|)
    by exact (eq_sym (ctx_inst_length walk)).
  destruct (ctx_inst_app_split count full) as [sub' [substitution last]].
  assert (same : sub' = sub).
  { apply make_context_subst_spec in substitution. rw List.rev_involutive in substitution.
    exact (context_subst_fun substitution computed). }
  rw same subst_telescope_cons /= in last.
  destruct (ctx_inst_ass last) as [arg [[equal typedArg] telescope]].
  injection equal as <-. now rw head in typedArg.
Qed.

Lemma reconstructed_predicate_spine_substitutions {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci p p' mdecl idecl c c'} :
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  wf_predicate mdecl idecl p' ->
  consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
  consistent_instance_ext Σ mdecl.(ind_universes) p'.(puinst) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p') ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  ctx_inst (typing Σ) Γ (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p'.(puinst))) ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  cumulSpec0 typing Σ Γ Conv c c'
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  ∑ sind sind',
    context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p)
      (p.(pindices) ++ [c]) (c :: sind) ×
    context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p')
      (p'.(pindices) ++ [c']) (c' :: sind') ×
    conv_subslet2 (Σ := Σ) Γ (c :: sind) (c' :: sind')
      (case_predicate_context ci.(ci_ind) mdecl idecl p)
      (case_predicate_context ci.(ci_ind) mdecl idecl p').
Proof.
  intros hwΓ hd wfpred wfpred' cu cu' wfpctx wfpctx' convpctx convpctx'
    indinst indinst' hc hc' hu hargs hcc.
  destruct (predicate_spine_subst_split (wfΣ := wfΣ) hwΓ hd wfpred cu wfpctx convpctx indinst)
    as [na [sd [ty [Δidx [sind [epred [csind [ciind [subind [halpha hty]]]]]]]]]].
  destruct (predicate_spine_subst_split (wfΣ := wfΣ) hwΓ hd wfpred' cu' wfpctx' convpctx' indinst')
    as [na' [sd' [ty' [Δidx' [sind' [epred' [csind' [ciind' [subind'
        [halpha' hty']]]]]]]]]].
  pose proof (halphaS := halpha). symmetry in halphaS.
  pose proof (halphaS' := halpha'). symmetry in halphaS'.
  assert (hnp : context_assumptions (ind_params mdecl) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred). }
  assert (hnp' : context_assumptions (ind_params mdecl) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred'). }
  (* the walk along the declared telescope, at each side's instance *)
  unfold ind_telescope in hargs.
  destruct (conv_subslet2_instances_decl (conv_boundary_ind_lookup hd) cu cu' hu hwΓ
    (conv_boundary_ind_telescope_decl hd) hargs)
    as [_ [ss [ss' [hcss [hcss' hss]]]]].
  (* split each spine at the parameters *)
  pose proof (hcsu := hcss). pose proof (hcsv := hcss').
  rw !subst_instance_app_ctx /app_context in hcsu, hcsv.
  destruct (context_subst_app hcsu) as [hidx hpar].
  destruct (context_subst_app hcsv) as [hidx' hpar'].
  assert (hcau : context_assumptions (subst_instance p.(puinst)
    (ind_params mdecl)) = #|p.(pparams)|) by (len; lia).
  assert (hcav : context_assumptions (subst_instance p'.(puinst)
    (ind_params mdecl)) = #|p'.(pparams)|) by (len; lia).
  rw hcau in hidx, hpar. rw hcav in hidx', hpar'.
  rw (firstn_app_left _ _ _ eq_refl) in hpar.
  rw (firstn_app_left _ _ _ eq_refl) in hpar'.
  rw (skipn_all_app_eq _ _ _ eq_refl) in hidx.
  rw (skipn_all_app_eq _ _ _ eq_refl) in hidx'.
  assert (hl1 : #|firstn #|subst_instance p.(puinst) (ind_indices idecl)| ss|
    = #|ind_indices idecl|) by (rw -(context_subst_length hidx); len).
  assert (hl2 : #|firstn #|subst_instance p'.(puinst) (ind_indices idecl)| ss'|
    = #|ind_indices idecl|) by (rw -(context_subst_length hidx'); len).
  (* the index halves of the two substitutions relate *)
  rw -(firstn_skipn #|subst_instance p.(puinst) (ind_indices idecl)| ss)
     -(firstn_skipn #|subst_instance p'.(puinst) (ind_indices idecl)| ss')
     in hss.
  pose proof (hind := conv_subslet2_indices (Σ := Σ) Γ mdecl idecl
    p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) _ _ _ _
    hnp hnp' hl1 hl2 hpar hpar' hss).
  (* and they are the substitutions the two splits produced *)
  rw (subst_context_params_expand_lets p.(puinst) mdecl idecl _ _ hnp hpar)
     in hidx.
  rw (subst_context_params_expand_lets p'.(puinst) mdecl idecl _ _ hnp' hpar')
     in hidx'.
  pose proof (e := context_subst_fun
    (context_subst_alpha halphaS hidx) csind).
  pose proof (e' := context_subst_fun
    (context_subst_alpha halphaS' hidx') csind').
  rw e e' in hind.
  pose proof (hia := conv_subslet2_alpha hind halphaS halphaS').
  exists sind, sind'. rw epred epred'.
  split; [exact (context_subst_ass _ _ _ _ _ _ _ csind)|].
  split; [exact (context_subst_ass _ _ _ _ _ _ _ csind')|].
  refine (conv_subslet2_ass Γ Δidx Δidx' sind sind' na na' sd sd' ty ty' c c'
    hia _ _ _).
  - rw hty. exact hc.
  - rw hty'. exact hc'.
  - rw hty. exact hcc.
Qed.


(** Comparing motive applications needs the predicate argument substitutions
    and the return comparison. It does not require typing of either case or
    of any branch body. *)
Lemma annotated_motive_spine_conversion {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ Δ Δ' args args' σ σ' t t' s s'}
    (hwΓ : wf_local Σ Γ)
    (ht : typing Σ (Γ ,,, Δ) t (tSort s))
    (ht' : typing Σ (Γ ,,, Δ') t' (tSort s'))
    (walk : ctx_inst (typing Σ) Γ args (List.rev Δ))
    (walk' : ctx_inst (typing Σ) Γ args' (List.rev Δ'))
    (sub : context_subst Δ args σ) (sub' : context_subst Δ' args' σ')
    (compared : conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ')
    (contexts : conv_ctx Σ (Γ ,,, Δ) (Γ ,,, Δ'))
    (returns : cumulSpec0 typing Σ (Γ ,,, Δ) Conv t t' (tSort s))
    (sorts : compare_sort Σ Conv s' s) :
  cumulSpec0 typing Σ Γ Conv
    (mkApps (it_mkLambda_or_LetIn Δ (tSort s) (Sort.super s) t)
      (app_spine Δ (Sort.super s) (tSort s) args))
    (mkApps (it_mkLambda_or_LetIn Δ' (tSort s') (Sort.super s') t')
      (app_spine Δ' (Sort.super s') (tSort s') args')) (tSort s).
Proof.
  pose proof (hw := typing_wf_local ht).
  pose proof (hw' := typing_wf_local ht').
  pose proof (ws := typing_wf_sort wfΣ ht).
  pose proof (ws' := typing_wf_sort wfΣ ht').
  assert (hs : typing Σ (Γ ,,, Δ) (tSort s) (tSort (Sort.super s))) by now apply type_Sort.
  assert (hs' : typing Σ (Γ ,,, Δ') (tSort s') (tSort (Sort.super s'))) by now apply type_Sort.
  destruct (annotated_beta_telescope (wfΣ := wfΣ) walk ht hs) as [τ [computed beta]].
  apply make_context_subst_spec in computed. rw List.rev_involutive in computed.
  pose proof (context_subst_fun sub computed) as <-.
  cbn in beta.
  destruct (annotated_beta_telescope (wfΣ := wfΣ) walk' ht' hs') as [τ' [computed' beta']].
  apply make_context_subst_spec in computed'. rw List.rev_involutive in computed'.
  pose proof (context_subst_fun sub' computed') as <-.
  cbn in beta'.
  assert (rightAtLeft : typing Σ (Γ ,,, Δ) t' (tSort s)).
  { eapply type_Cumul.
    - exact (context_cumulativity_typing (wfΣ := wfΣ) (conv_ctx_cumul_ctx contexts) hw ht').
    - now apply type_Sort.
    - apply cumul_Sort; assumption. }
  pose proof (returnsSub := conv_subslet_subst_conv (wfΣ := wfΣ) hwΓ hw
    (conv_subslet2_left compared) returns).
  pose proof (argumentsSub := typing_subst_congr_list2 (wfΣ := wfΣ) hwΓ hw'
    (conv_ctx_cumul_ctx (conv_ctx_sym hw hw' contexts)) compared rightAtLeft).
  cbn in returnsSub, argumentsSub.
  assert (rightBeta : cumulSpec0 typing Σ Γ Conv
    (mkApps (it_mkLambda_or_LetIn Δ' (tSort s') (Sort.super s') t')
      (app_spine Δ' (Sort.super s') (tSort s') args')) (subst0 σ' t') (tSort s)).
  { eapply cumul_Cumul; [exact beta'|apply type_Sort; assumption|].
    apply cumul_Sort; assumption. }
  eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact beta|].
  eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact returnsSub|].
  eapply cumul_Trans; [exact (wf_local_closed_context hwΓ)|exact argumentsSub|].
  now apply cumul_Sym.
Qed.

Lemma predicate_context_conversion_from_parameters {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ind md id u params params' cache}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (cached : eq_context_upto_names cache (ind_predicate_context ind md id))
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ params params'
      (List.rev (subst_instance u md.(ind_params))))
    (hw : wf_local Σ (Γ ,,, inst_case_context params u cache))
    (hw' : wf_local Σ (Γ ,,, inst_case_context params' u cache)) :
  conv_ctx Σ (Γ ,,, inst_case_context params u cache) (Γ ,,, inst_case_context params' u cache).
Proof.
  pose proof (declaration := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ declared instance).1).
  unfold ind_telescope in declaration. rw subst_instance_app_ctx app_context_assoc in declaration.
  pose proof (hwParams := (All_local_env_app_inv declaration).1).
  destruct (cumul_ctx_inst_subslet (wfΣ := wfΣ) hwParams parameters)
    as [right [s [s' [sub [sub' substitutions]]]]].
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (length := context_subst_assumptions_length sub).
    now rw context_assumptions_subst_instance in length. }
  assert (count' : context_assumptions md.(ind_params) = #|params'|).
  { pose proof (length := context_subst_assumptions_length sub').
    now rw context_assumptions_subst_instance in length. }
  assert (terms : All2 (fun a a' => ∑ A, typing Σ Γ a A * cumulSpec0 typing Σ Γ Conv a a' A)
    params params').
  { eapply All2_impl; [exact (cumul_ctx_inst_All2 parameters)|].
    intros a a' [A [converted [typed typed']]]. exists A. exact (typed, converted). }
  exact (alpha_predicate_ctx_cc_names (wfΣ := wfΣ) hwΓ declared instance instance
    ltac:(apply cmp_universe_instance_refl; intro z; reflexivity)
    count count' sub sub' substitutions terms cached cached hw hw').
Qed.

Lemma predicate_context_conversion_from_spines {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci md id p p'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (pred : wf_predicate md id p) (pred' : wf_predicate md id p')
    (cu : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cu' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (hw : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (hw' : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p'))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cache' : eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))) :
  conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p').
Proof.
  pose proof (hwΓ := (All_local_env_app_inv hw).1).
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (parts := cumul_ctx_inst_All2 arguments).
  pose proof (prefix := All2_firstn _ _ _ _ _ #|p.(pparams)| parts).
  rw (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (same_count : #|p.(pparams)| = #|p'.(pparams)|) by lia.
  rw same_count (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (parameters : All2 (fun a a' => ∑ A, typing Σ Γ a A *
      cumulSpec0 typing Σ Γ Conv a a' A) p.(pparams) p'.(pparams)).
  { eapply All2_impl; [exact prefix|]. intros a a' [A [conv [ha ha']]].
    exists A. exact (ha, conv). }
  rw (case_predicate_context_eq cache) (case_predicate_context_eq cache') in hw, hw' |- *.
  exact (alpha_predicate_ctx_cc_names (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' sub sub' compared parameters cache cache' hw hw').
Qed.

Lemma reconstructed_motive_spine_conversion {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    {Γ ci md id p p' c c'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p) (shape' : wf_predicate md id p')
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (instance' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cache' : eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (ht : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort p.(psort)))
    (ht' : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn) (tSort p'.(psort)))
    (hc : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (hc' : typing Σ Γ c' (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (subjects : cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (contexts : conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p'))
    (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort p.(psort))) :
  cumulSpec0 typing Σ Γ Conv
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)
    (case_type (case_predicate_context ci.(ci_ind) md id p') p' p'.(pindices) c') (tSort p.(psort)).
Proof.
  pose proof (hwΓ := typing_wf_local hc).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [s head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [s' head'].
  pose proof (walk := typed_inductive_arguments wfΣ declared head).
  pose proof (walk' := typed_inductive_arguments wfΣ declared head').
  pose proof (hw := typing_wf_local ht).
  pose proof (hw' := typing_wf_local ht').
  destruct (reconstructed_predicate_spine_substitutions wfΣ hwΓ declared shape shape'
    instance instance' hw hw' cache cache' walk walk' hc hc' instances arguments subjects)
    as [σ [σ' [sub [sub' substitutions]]]].
  pose proof (rightAtLeft := context_cumulativity_typing (wfΣ := wfΣ)
    (conv_ctx_cumul_ctx contexts) hw ht').
  pose proof (sorts := reconstructed_domain_sort wfΣ hInj hNorm returns rightAtLeft).
  unfold case_type, case_motive.
  exact (annotated_motive_spine_conversion wfΣ hwΓ ht ht'
    (predicate_ctx_inst (wfΣ := wfΣ) hwΓ declared shape instance hw cache walk hc)
    (predicate_ctx_inst (wfΣ := wfΣ) hwΓ declared shape' instance' hw' cache' walk' hc')
    sub sub' substitutions contexts returns ltac:(now symmetry)).
Qed.

Section BranchCertificateChecking.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotation_normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

Lemma reconstructed_branch_constructor {Γ ind k md id cd u params params' cache}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (cached : eq_context_upto_names cache (cstr_branch_context ind md cd))
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ params params'
      (List.rev (subst_instance u md.(ind_params)))) :
  let nargs := #|cd.(cstr_args)| in
  let indices := fun pars => map (subst (List.rev pars) nargs)
    (map (expand_lets_k (subst_instance u md.(ind_params)) nargs)
      (map (subst_instance u) cd.(cstr_indices))) in
  let args := fun pars => map (lift0 nargs) pars ++ to_extended_list cd.(cstr_args) in
  typing Σ (Γ ,,, inst_case_context params u cache) (tConstruct ind k u (args params))
    (tInd ind u (map (lift0 nargs) params ++ indices params)) ->
  (typing Σ (Γ ,,, inst_case_context params' u cache) (tConstruct ind k u (args params'))
    (tInd ind u (map (lift0 nargs) params' ++ indices params')) *
  cumulSpec0 typing Σ (Γ ,,, inst_case_context params' u cache) Conv
    (tConstruct ind k u (args params)) (tConstruct ind k u (args params'))
    (tInd ind u (map (lift0 nargs) params ++ indices params))) *
  (conv_ctx Σ (Γ ,,, inst_case_context params u cache) (Γ ,,, inst_case_context params' u cache) *
    cumulSpec0 typing Σ (Γ ,,, inst_case_context params' u cache) Conv
      (tInd ind u (map (lift0 nargs) params ++ indices params))
      (tInd ind u (map (lift0 nargs) params' ++ indices params')) (tSort id.(ind_sort)@[u])).
Proof.
  intros nargs indices args reference.
  pose proof (declaration := conv_boundary_cstr_conclusion (wfΣ := wfΣ) hwΓ declared instance).
  unfold cstr_telescope in declaration. rw app_context_assoc in declaration.
  pose proof (hwParams := (All_local_env_app_inv (typing_wf_local declaration)).1).
  pose proof (left := cumul_ctx_inst_left parameters).
  destruct (cumul_ctx_inst_subslet (wfΣ := wfΣ) hwParams parameters)
    as [right [s [s' [sub [sub' substitutions]]]]].
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (bound := ctx_inst_length left).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  assert (count' : context_assumptions md.(ind_params) = #|params'|).
  { pose proof (bound := ctx_inst_length right).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  pose (Δ := inst_case_context params' u cache).
  pose proof (canonical := recovered_branch_conclusion wfΣ hwΓ declared instance right).
  assert (hwΔ : wf_local Σ (Γ ,,, Δ)).
  { eapply wf_local_alpha_app; [|exact (typing_wf_local canonical)].
    apply inst_case_context_alpha. now symmetry. }
  pose proof (contexts := alpha_branch_ctx_cc_names (wfΣ := wfΣ) hwΓ declared instance instance
    ltac:(apply cmp_universe_instance_refl; intro z; reflexivity) count count'
    sub sub' substitutions cached cached (typing_wf_local reference) hwΔ).
  pose proof (reverse_contexts := conv_ctx_cumul_ctx
    (conv_ctx_sym (wfΣ := wfΣ) (typing_wf_local reference) hwΔ contexts)).
  pose proof (oldConstructor := context_cumulativity_typing (wfΣ := wfΣ) reverse_contexts hwΔ reference).
  pose proof (oldWalk := typed_constructor_arguments wfΣ declared oldConstructor).
  assert (size : #|Δ| = nargs).
  { unfold Δ, inst_case_context. len.
    pose proof (bound := All2_length cached). now rw cstr_branch_context_length in bound. }
  assert (argsize : #|cd.(cstr_args)| = #|Δ|).
  { rw size. unfold nargs. reflexivity. }
  pose (lifted := lift_typed_certificates wfΣ Δ hwΔ (argument_certificates_typed right)).
  assert (known : All (fun a => ∑ A, typing Σ (Γ ,,, Δ) a A) (args params')).
  { unfold args. rw -size.
    exact (All_app_inv _ _ _ lifted
      (to_extended_list_typed Δ cd.(cstr_args) argsize hwΔ)). }
  assert (comparisons : All2 (cmp_at (Σ := Σ) (Γ ,,, Δ)) (args params) (args params')).
  { unfold args. apply All2_app.
    - rw -size. apply All2_map. eapply All2_impl; [exact (cumul_ctx_inst_All2 parameters)|].
      intros a a' [A [conversion [typed typed']]].
      exact (cmp_at_lift (wfΣ := wfΣ) hwΔ typed conversion).
    - apply All2_same. intro a. exact cmp_at_refl. }
  pose proof (walk := ctx_inst_cmp_at_typed (wfΣ := wfΣ) oldWalk known comparisons).
  assert (subjects : cumulSpec0 typing Σ (Γ ,,, Δ) Conv
    (tConstruct ind k u (args params)) (tConstruct ind k u (args params'))
    (cstr_node_type ind md cd u (args params))).
  { eapply cumul_Construct; [exact hwΔ|exact declared|exact instance|exact instance
      |apply cmp_universe_instance_refl; intro z; reflexivity|].
    eapply cumul_ctx_inst_impl; [exact walk|]. intros a a' A comparison. exact comparison.1. }
  pose proof (typedOldHead := (cumul_typing wfΣ _ Conv _ _ _
    (reconstructed_subject_retype wfΣ subjects oldConstructor)).2).
  pose proof (headComparison := reconstructed_branch_conclusion_conversion wfΣ hwΓ declared instance parameters).
  assert (namedComparison : cumulSpec0 typing Σ (Γ ,,, inst_case_context params u cache) Conv
    (tInd ind u (map (lift0 nargs) params ++ indices params))
    (tInd ind u (map (lift0 nargs) params' ++ indices params')) (tSort id.(ind_sort)@[u])).
  { eapply context_cumulativity_cumulSpec0; [|exact (typing_wf_local reference)|exact headComparison].
    apply alpha_names_cc; [now apply inst_case_context_alpha|exact (typing_wf_local reference)]. }
  pose proof (headComparison' := context_cumulativity_cumulSpec0 (wfΣ := wfΣ)
    reverse_contexts hwΔ namedComparison).
  assert (newHead : typing Σ (Γ ,,, Δ)
    (tInd ind u (map (lift0 nargs) params' ++ indices params')) (tSort id.(ind_sort)@[u])).
  { eapply context_cumulativity_typing; [|exact hwΔ|exact canonical].
    apply alpha_names_cc; [now apply inst_case_context_alpha|exact hwΔ]. }
  split.
  - split.
    + exact (type_Cumul Σ (Γ ,,, Δ) _ _ _ _ typedOldHead newHead headComparison').
    + exact (reconstructed_subject_retype wfΣ subjects oldConstructor).
  - exact (contexts, headComparison').
Qed.

(** Once the canonical constructor has the declaration's instantiated
    conclusion, the motive argument walk is obtained from that conclusion's
    inductive argument walk. No typing of the generated branch result type
    is required. *)
Lemma reconstructed_branch_spine {Γ ci md id p Δ indices c}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (hwPredicate : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (hwΔ : wf_local Σ (Γ ,,, Δ))
    (conclusion : typing Σ (Γ ,,, Δ)
      (tInd ci.(ci_ind) p.(puinst) (map (lift0 #|Δ|) p.(pparams) ++ indices))
      (tSort id.(ind_sort)@[p.(puinst)]))
    (constructor : typing Σ (Γ ,,, Δ) c
      (tInd ci.(ci_ind) p.(puinst) (map (lift0 #|Δ|) p.(pparams) ++ indices))) :
    ctx_inst (typing Σ) (Γ ,,, Δ) (indices ++ [c])
      (List.rev (lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id p))).
Proof.
  pose (lifted := {| puinst := p.(puinst); pparams := map (lift0 #|Δ|) p.(pparams);
    pcontext := p.(pcontext); preturn := tRel 0; psort := p.(psort); pindices := indices |}).
  assert (lifted_shape : wf_predicate md id lifted).
  { destruct shape as [parameters names]. split; [now cbn; rw length_map|exact names]. }
  assert (context : case_predicate_context ci.(ci_ind) md id lifted =
    lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id p)).
  { symmetry. exact (lift_recovered_predicate_context wfΣ #|Δ| declared shape). }
  assert (hwLifted : wf_local Σ ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lifted)).
  { rw context. exact (weakening_wf_local (wfΣ := wfΣ) hwPredicate hwΔ). }
  rw -context.
  exact (predicate_ctx_inst (wfΣ := wfΣ) (p := lifted) hwΔ declared lifted_shape instance
    hwLifted cache (typed_inductive_arguments wfΣ declared conclusion) constructor).
Qed.

(** The source branch's sorted result type contains the canonical constructor
    application. Inverting its motive application recovers the constructor
    certificate without asking the checker to validate the generated type. *)
Lemma canonical_branch_constructor_from_sorted_branch {Γ ci md id p i cd br ptm U}
    (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (branch_cache : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (hwPredicate : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (sorted : typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cd).1)
      (case_branch_type ci.(ci_ind) md id p br ptm i cd).2 U) :
  let nargs := #|cd.(cstr_args)| in
  let indices := map (subst (List.rev p.(pparams)) nargs)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) nargs)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) in
  typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
    (tConstruct ci.(ci_ind) i p.(puinst)
      (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args)))
    (tInd ci.(ci_ind) p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices)).
Proof.
  intros nargs indices.
  pose (Δ := case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd).
  pose proof (hwΔ := typing_wf_local sorted).
  change (wf_local Σ (Γ ,,, Δ)) in hwΔ.
  assert (size : #|Δ| = nargs).
  { unfold Δ. rw (case_branch_context_eq branch_cache) inst_case_branch_context_length.
    pose proof (bound := All2_length branch_cache). now rw cstr_branch_context_length in bound. }
  pose (lifted := {| puinst := p.(puinst); pparams := map (lift0 nargs) p.(pparams);
    pcontext := p.(pcontext); preturn := tRel 0; psort := p.(psort); pindices := indices |}).
  assert (lifted_shape : wf_predicate md id lifted).
  { destruct shape as [pars names]. split; [now cbn; rw length_map|exact names]. }
  assert (context : case_predicate_context ci.(ci_ind) md id lifted =
    lift_context nargs 0 (case_predicate_context ci.(ci_ind) md id p)).
  { symmetry. exact (lift_recovered_predicate_context wfΣ nargs (proj1 declared) shape). }
  assert (hwLifted : wf_local Σ ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lifted)).
  { rw context -size. exact (weakening_wf_local (wfΣ := wfΣ) hwPredicate hwΔ). }
  pose proof (canonical := recovered_branch_conclusion wfΣ hwΓ declared instance parameters).
  assert (head : typing Σ (Γ ,,, Δ)
    (tInd ci.(ci_ind) p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply context_cumulativity_typing; [|exact hwΔ|exact canonical].
    apply alpha_names_cc; [|exact hwΔ].
    unfold Δ. rw (case_branch_context_eq branch_cache).
    now apply inst_case_context_alpha. }
  eapply (constructor_typing_from_motive_application wfΣ (p := lifted)
    hwΔ (proj1 declared) lifted_shape instance hwLifted cache
    (typed_inductive_arguments wfΣ (proj1 declared) head)).
  rw context. exact sorted.
Qed.

(** Certificate assembly succeeds whenever the canonical constructor and the
    motive's argument walk have their intended typings. The only bounds are
    the lengths of their declared telescopes. *)
Lemma certify_case_branch_type_complete Γ (hwΓ : ∥ wf_local Σ Γ ∥) ind md id p
    (parameters : ∥ ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (returns : ∥ typing Σ (Γ ,,, case_predicate_context ind md id p)
      p.(preturn) (tSort p.(psort)) ∥)
    i cd (declared : declared_constructor Σ (ind, i) md id cd)
    br (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd))
    (hwBranch : ∥ wf_local Σ
      (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd) ∥) :
  let Δ := case_branch_context ind md p (forget_types br.(bcontext)) cd in
  let nargs := #|cd.(cstr_args)| in
  let indices := map (subst (List.rev p.(pparams)) nargs)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) nargs)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) in
  let constructor := tConstruct ind i p.(puinst)
    (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args)) in
  ∥ typing Σ (Γ ,,, Δ) constructor
    (tInd ind p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices)) ∥ ->
  ∥ ctx_inst (typing Σ) (Γ ,,, Δ) (indices ++ [constructor])
    (List.rev (lift_context nargs 0 (case_predicate_context ind md id p))) ∥ ->
  {result & certify_case_branch_type (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    Γ hwΓ ind md id p parameters instance returns i cd declared br cached hwBranch = Some result}.
Proof.
  intros Δ nargs indices constructor typedConstructor typedSpine.
  assert (length : #|Δ| = nargs).
  { unfold Δ. rw (case_branch_context_eq cached) inst_case_branch_context_length.
    pose proof (size := All2_length cached). now rw cstr_branch_context_length in size. }
  assert (variables : Forall (fun a => match a with tRel n => n < #|Γ ,,, Δ| | _ => False end)
    (to_extended_list cd.(cstr_args))).
  { eapply Forall_impl; [exact (to_extended_list_lift_above cd.(cstr_args))|].
    intros a [n [-> bound]]. cbn. unfold app_context. rw length_app length. lia. }
  unfold certify_case_branch_type.
  (* the two readings of the arguments' types come first in the body *)
  match goal with
  | |- context [argument_certificates _ ?cert] =>
    destruct (argument_certificates_complete wfΣ cert) as [all_indices reading]
  end.
  rw reading.
  destruct (variable_certificates_complete (Γ ,,, Δ) (to_extended_list cd.(cstr_args))
    hwBranch variables) as [certificates found]. rw found.
  match goal with
  | |- context [argument_certificates _ ?cert] =>
    destruct (argument_certificates_complete wfΣ cert) as [params_cert reading']
  end.
  rw reading'.
  pose proof (ctorArguments := map_squash (fun h =>
    typed_constructor_arguments wfΣ declared h) typedConstructor).
  match goal with
  | |- context [check_argument_certificates _ _ _ _ _ _ _ ?fuel ?Γ' ?hw ?tel ?hwTel ?args ?certs] =>
    destruct (answers (check_argument_certificates_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel Γ' hw tel args ctorArguments fuel
      ltac:(now rw List.length_rev) hwTel certs)) as [checked success]
  end.
  rw success.
  match goal with
  | |- context [check_metadata_inferred _ _ _ _ _ _ _ ?expected ?inferred] =>
    destruct inferred as [I hI];
    destruct (answers (check_metadata_inferred_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel expected I hI typedConstructor))
      as [typed accepted]
  end.
  rw accepted.
  match goal with
  | |- context [check_argument_certificates _ _ _ _ _ _ _ ?fuel ?Γ' ?hw ?tel ?hwTel ?args ?certs] =>
    destruct (answers (check_argument_certificates_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel Γ' hw tel args typedSpine fuel
      ltac:(now rw List.length_rev) hwTel certs)) as [checkedSpine spineAccepted]
  end.
  rw spineAccepted. eexists; reflexivity.
Qed.
(** Reconstructing parameters preserves the canonical constructor certificate.
    Consequently the branch checker succeeds from the source branch's sorting
    derivation, even when the recovered parameter annotations have changed. *)
Theorem certify_reconstructed_case_branch_type Γ (hwΓ : ∥ wf_local Σ Γ ∥) ci md id p
    reference_params reference_sort
    (shape : wf_predicate md id p)
    (parameters : ∥ ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (compared : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ reference_params p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (returns : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)) ∥)
    i cd (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    br (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (hwBranch : ∥ wf_local Σ
      (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd) ∥) :
  let reference := {| puinst := p.(puinst); pparams := reference_params;
    pcontext := p.(pcontext); preturn := p.(preturn); psort := reference_sort; pindices := p.(pindices) |} in
  forall ptm U,
  ∥ wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id reference) ∥ ->
  ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id reference br ptm i cd).1)
    (case_branch_type ci.(ci_ind) md id reference br ptm i cd).2 U ∥ ->
  {result & certify_case_branch_type (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    Γ hwΓ ci.(ci_ind) md id p parameters instance returns i cd declared br cached hwBranch = Some result}.
Proof.
  intros reference ptm U hwReference sorted.
  assert (reference_shape : wf_predicate md id reference).
  { destruct shape as [count names]. split; [|exact names].
    cbn. pose proof (cmp := compared). destruct cmp as [compared0].
    pose proof (length := All2_length (cumul_ctx_inst_All2 compared0)).
    cbn in count. lia. }
  assert (size : #|case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd| = #|cd.(cstr_args)|).
  { rw (case_branch_context_eq cached) inst_case_branch_context_length.
    pose proof (length := All2_length cached). now rw cstr_branch_context_length in length. }
  (* the reconstruction of the branch's constructor and of its spine is read
     from the reference derivation, so both arrive as propositions *)
  assert (reconstructed : ∥ typing Σ
      (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
      (tConstruct ci.(ci_ind) i p.(puinst)
        (map (lift0 #|cd.(cstr_args)|) p.(pparams) ++ to_extended_list cd.(cstr_args)))
      (tInd ci.(ci_ind) p.(puinst)
        (map (lift0 #|cd.(cstr_args)|) p.(pparams) ++
         map (subst (List.rev p.(pparams)) #|cd.(cstr_args)|)
           (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) #|cd.(cstr_args)|)
             (map (subst_instance p.(puinst)) cd.(cstr_indices))))) ∥).
  { pose proof (ctx := hwΓ). destruct ctx as [hwΓ0].
    pose proof (cmp := compared). destruct cmp as [compared0].
    pose proof (hwr := hwReference). destruct hwr as [hwReference0].
    pose proof (srt := sorted). destruct srt as [sorted0].
    pose proof (oldParams := cumul_ctx_inst_left compared0).
    pose proof (oldConstructor := canonical_branch_constructor_from_sorted_branch
      hwΓ0 declared reference_shape instance oldParams cache cached hwReference0 sorted0).
    cbn zeta in oldConstructor.
    rw (case_branch_context_eq cached) in oldConstructor.
    destruct (reconstructed_branch_constructor hwΓ0 declared instance cached compared0
      oldConstructor)
      as [[newConstructor constructorComparison] [branchContexts generatedHeads]].
    fold (inst_case_branch_context p br) in newConstructor.
    rw -(case_branch_context_eq (p := p) cached) in newConstructor.
    exact (sq newConstructor). }
  apply certify_case_branch_type_complete; [exact reconstructed|].
  pose proof (ctx := hwΓ). destruct ctx as [hwΓ0].
  pose proof (hwb := hwBranch). destruct hwb as [hwBranch0].
  pose proof (ret := returns). destruct ret as [returns0].
  pose proof (pars := parameters). destruct pars as [parameters0].
  pose proof (rec := reconstructed). destruct rec as [newConstructor].
  assert (newHead : typing Σ
    (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
    (tInd ci.(ci_ind) p.(puinst)
      (map (lift0 #|cd.(cstr_args)|) p.(pparams) ++
       map (subst (List.rev p.(pparams)) #|cd.(cstr_args)|)
         (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) #|cd.(cstr_args)|)
           (map (subst_instance p.(puinst)) cd.(cstr_indices)))))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { pose proof (canonical := recovered_branch_conclusion wfΣ hwΓ0 declared instance
      parameters0).
    eapply context_cumulativity_typing; [|exact hwBranch0|exact canonical].
    apply alpha_names_cc; [|exact hwBranch0].
    rw (case_branch_context_eq cached). now apply inst_case_context_alpha. }
  pose proof (spine := reconstructed_branch_spine (proj1 declared) shape instance cache
    (typing_wf_local returns0) hwBranch0 ltac:(rw size; exact newHead)
    ltac:(rw size; exact newConstructor)).
  rw size in spine. exact (sq spine).
Qed.
Lemma declared_branch_type_checker_complete Γ (hwΓ : ∥ wf_local Σ Γ ∥) ind md id p
    (parameters : ∥ ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (returns : ∥ typing Σ (Γ ,,, case_predicate_context ind md id p)
      p.(preturn) (tSort p.(psort)) ∥)
    i cd (declared : declared_constructor Σ (ind, i) md id cd)
    br cached hwBranch
    (complete : forall declaration, {result &
      certify_case_branch_type (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
        Γ hwΓ ind md id p parameters instance returns i cd declaration br cached hwBranch = Some result}) :
  {result & declared_branch_type_checker (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    Γ hwΓ ind md id p parameters instance returns i cd br cached hwBranch = Some result}.
Proof.
  pose proof declared as lookup.
  unshelve eapply declared_constructor_to_gen in lookup; tea.
  apply declared_constructor_lookup_gen in lookup.
  change (lookup_constructor Σ ind i = Some ((md, id), cd)) in lookup.
  unfold declared_branch_type_checker.
  eapply from_some_success; [exact lookup|]. intro declaration.
  cbn -[Classes.eq_dec certify_case_branch_type].
  destruct (computable_eq_dec ((md, id), cd) ((md, id), cd)) as [same|different].
  - assert (identity : same = eq_refl) by (apply UIP_dec; exact Classes.eq_dec).
    subst same. cbn. exact (complete _).
  - exfalso. apply different. reflexivity.
Qed.
End BranchCertificateChecking.

Lemma context_conversion_extension {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ Γ' Ξ} (contexts : conv_ctx Σ Γ' Γ)
    (hwΓ' : wf_local Σ Γ') (hwΞ : wf_local Σ (Γ ,,, Ξ)) :
  wf_local Σ (Γ' ,,, Ξ) * conv_ctx Σ (Γ' ,,, Ξ) (Γ ,,, Ξ).
Proof.
  apply All_local_env_app_inv in hwΞ as [_ local].
  induction Ξ as [|d Ξ ih] in local |- *.
  - exact (hwΓ', contexts).
  - apply All_local_rel_tip in local as [local declaration].
    destruct (ih local) as [hw contexts'].
    assert (declaration' : lift_typing0 (typing Σ (Γ' ,,, Ξ))
      (j_decl_s d (Some d.(decl_sort)))).
    { eapply lift_typing_impl; [exact declaration|]. intros t T typed.
      exact (context_conversion_typing (wfΣ := wfΣ) contexts' hw typed). }
    split; [exact (All_local_env_snoc hw declaration')|].
    constructor; [exact contexts'|exact (cumul_pb_decls_refl declaration')].
Qed.

Section BranchResultTransport.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Branch result types compare under the reconstructed branch context. This
    transports recursive body comparisons to the expected type actually
    assembled by the checker. *)
Theorem reconstructed_branch_type_conversion {Γ ci md id p params' ret' ps' i cd br}
    (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) ret' (tSort p.(psort))) :
  let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
    preturn := ret'; psort := ps'; pindices := p.(pindices) |} in
  let ptm := case_motive (case_predicate_context ci.(ci_ind) md id p) p in
  let ptm' := case_motive (case_predicate_context ci.(ci_ind) md id p') p' in
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps') ->
  typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cd).1)
    (case_branch_type ci.(ci_ind) md id p br ptm i cd).2 (tSort p.(psort)) ->
  cumulSpec0 typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p' br ptm' i cd).1) Conv
    (case_branch_type ci.(ci_ind) md id p br ptm i cd).2
    (case_branch_type ci.(ci_ind) md id p' br ptm' i cd).2 (tSort p.(psort)).
Proof.
  intros p' ptm ptm' hret' sorted.
  pose proof (oldParameters := cumul_ctx_inst_left parameters).
  assert (shape' : wf_predicate md id p').
  { destruct shape as [count names]. split; [|exact names]. cbn.
    pose proof (length := All2_length (cumul_ctx_inst_All2 parameters)). cbn in count. lia. }
  pose proof (oldConstructor := canonical_branch_constructor_from_sorted_branch wfΣ
    hwΓ declared shape instance oldParameters cache cached (typing_wf_local hret) sorted).
  cbn zeta in oldConstructor. rw (case_branch_context_eq cached) in oldConstructor.
  destruct (reconstructed_branch_constructor wfΣ hwΓ declared instance cached parameters oldConstructor)
    as [[newConstructor constructors] [branchContexts heads]].
  pose (Δ := inst_case_branch_context p' br).
  pose (n := #|cd.(cstr_args)|).
  pose (indices := fun pars => map (subst (List.rev pars) n)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) n)
      (map (subst_instance p.(puinst)) cd.(cstr_indices)))).
  pose (ctor := fun pars => tConstruct ci.(ci_ind) i p.(puinst)
    (map (lift0 n) pars ++ to_extended_list cd.(cstr_args))).
  pose proof (hwΔ := typing_wf_local newConstructor).
  change (wf_local Σ (Γ ,,, Δ)) in hwΔ.
  assert (size : #|Δ| = n).
  { unfold Δ. rw inst_case_branch_context_length.
    pose proof (length := All2_length cached). now rw cstr_branch_context_length in length. }
  destruct (cumul_typing wfΣ _ Conv _ _ _ heads) as [oldHead newHead].
  destruct (property1_ind_injective hInj (Γ ,,, Δ) ci.(ci_ind) p.(puinst) p.(puinst)
    _ _ _ _ _ oldHead newHead heads)
    as [md0 [id0 [declared0 [cu0 [cu0' [instances fullArguments]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 declared))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  assert (typedArguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) (Γ ,,, Δ)
    (map (lift0 n) p.(pparams) ++ indices p.(pparams))
    (map (lift0 n) params' ++ indices params') (List.rev (ind_telescope md id p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact fullArguments|]. intros a a' A compared.
    exact (compared, cumul_typing wfΣ _ Conv _ _ _ compared). }
  pose (lp := {| puinst := p.(puinst); pparams := map (lift0 n) p.(pparams);
    pcontext := p.(pcontext); preturn := lift n #|case_predicate_context ci.(ci_ind) md id p| p.(preturn);
    psort := p.(psort); pindices := indices p.(pparams) |}).
  pose (lp' := {| puinst := p.(puinst); pparams := map (lift0 n) params';
    pcontext := p.(pcontext); preturn := lift n #|case_predicate_context ci.(ci_ind) md id p'| ret';
    psort := ps'; pindices := indices params' |}).
  assert (leftShape : wf_predicate md id lp).
  { destruct shape as [count names]. split; [now cbn; rw length_map|exact names]. }
  assert (rightShape : wf_predicate md id lp').
  { destruct shape' as [count names]. split; [now cbn; rw length_map|exact names]. }
  assert (leftContext : case_predicate_context ci.(ci_ind) md id lp =
    lift_context n 0 (case_predicate_context ci.(ci_ind) md id p)).
  { symmetry. exact (lift_recovered_predicate_context wfΣ n (proj1 declared) shape). }
  assert (rightContext : case_predicate_context ci.(ci_ind) md id lp' =
    lift_context n 0 (case_predicate_context ci.(ci_ind) md id p')).
  { symmetry. exact (lift_recovered_predicate_context wfΣ n (proj1 declared) shape'). }
  assert (leftReturn : typing Σ ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lp)
    lp.(preturn) (tSort p.(psort))).
  { rw leftContext. unfold lp; cbn. rw -size. exact (weakening_typing (wfΣ := wfΣ) hwΔ hret). }
  assert (rightReturn : typing Σ ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lp')
    lp'.(preturn) (tSort ps')).
  { rw rightContext. unfold lp'; cbn. rw -size. exact (weakening_typing (wfΣ := wfΣ) hwΔ hret'). }
  assert (sizes : #|case_predicate_context ci.(ci_ind) md id p| =
    #|case_predicate_context ci.(ci_ind) md id p'|).
  { rw (case_predicate_context_length shape) (case_predicate_context_length shape'). reflexivity. }
  assert (liftedReturns : cumulSpec0 typing Σ
    ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lp) Conv lp.(preturn) lp'.(preturn)
    (tSort p.(psort))).
  { rw leftContext. unfold lp, lp'; cbn. rw -size -sizes.
    exact (weakening_cumulSpec0 (wfΣ := wfΣ) hwΔ
      (wf_local_closed_context (typing_wf_local hret)) returns). }
  pose proof (predicateContexts := predicate_context_conversion_from_spines wfΣ (proj1 declared)
    leftShape rightShape instance instance (typing_wf_local leftReturn) (typing_wf_local rightReturn)
    cache cache instances typedArguments).
  pose proof (comparison := reconstructed_motive_spine_conversion wfΣ hInj hNorm
    (proj1 declared) leftShape rightShape instance instance cache cache leftReturn rightReturn
    (cumul_typing wfΣ _ Conv _ _ _ constructors).1 newConstructor instances typedArguments
    constructors predicateContexts liftedReturns).
  unfold case_type, case_motive in comparison.
  rw leftContext rightContext in comparison.
  unfold lp, lp' in comparison. cbn in comparison.
  rw case_branch_type_fst (case_branch_context_eq (p := p') cached).
  change (cumulSpec0 typing Σ (Γ ,,, Δ) Conv
    (case_branch_type ci.(ci_ind) md id p br ptm i cd).2
    (case_branch_type ci.(ci_ind) md id p' br ptm' i cd).2 (tSort p.(psort))).
  unfold case_branch_type, case_branch_type_gen, ptm, ptm', case_motive. cbn.
  rw !lift_it_mkLambda_or_LetIn !Nat.add_0_r. cbn. exact comparison.
Qed.
End BranchResultTransport.

(** The scrutinee may expose a different annotation of each parameter.
    Case recovery keeps its freshly reconstructed parameters and the exposed
    indices; this mixed spine still instantiates the original telescope. *)
Lemma reconstructed_case_argument_walk {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ params indices params' exposed tel partel npars}
    (count : #|params| = npars)
    (arguments : ctx_inst (typing Σ) Γ (params ++ indices) tel)
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ params params' partel)
    (scrutinee_arguments : cumul_ctx_inst
      (fun Δ a a' A => cumulSpec0 typing Σ Δ Conv a a' A) Γ (params ++ indices) exposed tel)
    (known : All (fun a => ∑ A, typing Σ Γ a A) (params' ++ List.skipn npars exposed)) :
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (params ++ indices)
    (params' ++ List.skipn npars exposed) tel.
Proof.
  assert (compared : All2 (cmp_at (Σ := Σ) Γ) (params ++ indices)
    (params' ++ List.skipn npars exposed)).
  { apply All2_app.
    - eapply All2_impl; [exact (cumul_ctx_inst_All2 parameters)|].
      intros a a' [A [conversion typed]] pb A0 B0 ha ha'.
      exact (conv_retarget (conv_to_pb conversion) ha).
    - pose proof (tail := All2_skipn _ _ _ _ _ npars (cumul_ctx_inst_All2 scrutinee_arguments)).
      rw -count skipn_all_app_eq // in tail. rw count in tail.
      eapply All2_impl; [exact tail|].
      intros a a' [A conversion] pb A0 B0 ha ha'.
      exact (conv_retarget (conv_to_pb conversion) ha). }
  exact (ctx_inst_cmp_at_typed (wfΣ := wfΣ) arguments known compared).
Qed.

Section Scrutinee.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (normalize : annotation_normalization_function (Σ := Σ)).

(** Conversion fixes the inductive head of a reconstructed scrutinee. Its
    instance and dependent arguments need only agree by conversion. *)
(** The exposed head of a reconstructed scrutinee's type is the inductive the
    reference assigns.  The head itself is data, read from the exposure; what
    it satisfies is a proposition, read from the certificates. *)
Lemma reconstructed_inductive_head fuel {Γ raw c ind u args}
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (subjects : ∥ cumulSpec0 typing Σ Γ Conv c inferred.π1 (tInd ind u args) ∥)
    X e
    (runs : expose_type_head (sq wfΣ) (sq hInj) normalize fuel Γ inferred.π2.π1
      (is_type_of_typing (sq wfΣ) (map_squash fst inferred.π2.π2))
      = Some (existT _ X e)) :
  ∥ ∑ u' args' md id,
    (X = tInd ind u' args') × declared_inductive Σ ind md id ×
    consistent_instance_ext Σ md.(ind_universes) u ×
    consistent_instance_ext Σ md.(ind_universes) u' ×
    cmp_universe_instance (compare_universe Σ Conv) u u' ×
    cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ args args' (List.rev (ind_telescope md id u)) ∥.
Proof.
  pose proof (sub := subjects). destruct sub as [subjects0].
  pose proof (hpf := inferred.π2.π2). destruct hpf as [[ht readback]].
  pose proof (exposed := e). destruct exposed as [[red normal]].
  apply sq.
  pose proof (assigned := (cumul_typing wfΣ Γ Conv _ _ _ subjects0).2).
  exact (deep_ind_agreement_left (inferred_type_head_agreement wfΣ hInj
    ht assigned red normal (PCUICDeepNormal.dn_whnf_ind Σ Γ ind u args))).
Qed.
End Scrutinee.

Record case_branch_input := {
  input_constructor : constructor_body;
  input_raw_branch : Ast.branch Ast.term;
  input_reference_branch : branch term
}.

Section Branches.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotation_normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw))
  (validate : forall Γ, ∥ wf_local Σ Γ ∥ -> forall t,
    option (metadata_result (Σ := Σ) Γ t)).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

Definition context_recovery_available Γ Δ : Type :=
  forall hwΓ, {hwΔ & validate_context (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    validate Γ hwΓ Δ = Some hwΔ}.

Definition branch_inference_ready Γ ci md id p ptm i (input : case_branch_input) : Type :=
  let cd := input.(input_constructor) in
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let cbty := case_branch_type ci md id p br ptm i cd in
  (raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) *
  context_recovery_available Γ cbty.1 *
  (forall hwΔ, {inferred & (infer (Γ ,,, cbty.1) hwΔ raw.(Ast.bbody) = Some inferred) *
    ∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) inferred.π1 cbty.2 ∥}).

Definition branch_reconstruction_agreement Γ ci md id p ptm i input (out : branch term) : Type :=
  let cd := input.(input_constructor) in
  let br := input.(input_reference_branch) in
  let cbty := case_branch_type ci md id p br ptm i cd in
  (out.(bcontext) = br.(bcontext)) *
  ∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) out.(bbody) cbty.2 ∥.

(** Branch recovery uses the declared telescope with the reference names.
    Only the body is reconstructed, and its conversion is read at the
    dependent branch type supplied by the existing PCUIC case rule. *)
Lemma recover_branches_complete Γ ci md id p ptm inputs i
    (ready : Alli (branch_inference_ready Γ ci md id p ptm) i inputs)
    (hwΓ : ∥ wf_local Σ Γ ∥) :
  {result & (recover_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      infer validate Γ hwΓ ci md p (map input_constructor inputs) (map input_raw_branch inputs) = Some result) *
    All2i (branch_reconstruction_agreement Γ ci md id p ptm) i inputs result.π1}.
Proof.
  induction inputs as [|[cd raw br] inputs ih] in i, ready |- *.
  - eexists. split; [reflexivity|constructor].
  - depelim ready. match goal with h : branch_inference_ready _ _ _ _ _ _ _ _ |- _ =>
      destruct h as [[[names cache] contexts] bodies]
    end.
    pose proof (restored := recover_context_cache names cache).
    cbn [recover_branches List.map input_constructor input_raw_branch].
    revert restored. cbn [input_reference_branch input_raw_branch input_constructor] in *.
    intro restored.
    destruct (computable_eq_dec raw.(Ast.bcontext)
      (map decl_name (map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci md cd))))
      as [checked|invalid].
    2: { exfalso. apply invalid. now rw restored. }
    cbn [branch_inference_ready] in bodies.
    rw case_branch_type_fst in bodies.
    match goal with |- context [validate_context _ _ _ _ _ _ _ _ _ _ ?Δ] =>
      assert (same_context : Δ = case_branch_context ci md p (map decl_name br.(bcontext)) cd)
        by now rw restored
    end.
    pose proof (available' := contexts hwΓ).
    rw case_branch_type_fst in available'.
    rw -same_context in available'.
    destruct available' as [hwΔ accepted]. rw accepted.
    rw -same_context in bodies.
    destruct (bodies hwΔ) as [[body [A hpf]] [found compared]]. rw found.
    destruct (ih (S i) ready) as [[brs tail] [success comparisons]]. rw success.
    eexists. split; [reflexivity|]. constructor; [|exact comparisons].
    split; [exact restored|].
    cbn [branch_reconstruction_agreement input_constructor input_reference_branch].
    rw case_branch_type_fst. cbn in compared. now rw same_context in compared.
Qed.

Definition typed_branch_inference_ready Γ (ci : case_info) md id p ptm i input : Type :=
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i input.(input_constructor) in
  ((raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md input.(input_constructor))) *
  (∥ typing Σ (Γ ,,, cbty.1) cbty.2 (tSort p.(psort)) ∥ *
    validation_available validate (Γ ,,, cbty.1) cbty.2) *
  (forall hwΔ, {inferred & (infer (Γ ,,, cbty.1) hwΔ raw.(Ast.bbody) = Some inferred) *
    ∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) inferred.π1 cbty.2 ∥}).

Definition certified_branch_inference_ready Γ (ci : case_info) md id p ptm
    (sort_branches : branch_type_checker (Σ := Σ) Γ ci.(ci_ind) md id p ptm) i input : Type :=
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let cd := input.(input_constructor) in
  let placeholder := {| bcontext := br.(bcontext); bbody := tRel 0 |} in
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  ((raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)) *
  (forall cached hwΔ, {sorted & sort_branches i cd placeholder cached hwΔ = Some sorted}) *
  (forall hwΔ, {inferred & (infer (Γ ,,, cbty.1) hwΔ raw.(Ast.bbody) = Some inferred) *
    ∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) inferred.π1 cbty.2 ∥}).

Lemma recover_certified_branches_complete Γ ci md id p ptm inputs i
    (sort_branches : branch_type_checker (Σ := Σ) Γ ci.(ci_ind) md id p ptm)
    (ready : Alli (certified_branch_inference_ready Γ ci md id p ptm sort_branches) i inputs)
    (context_certificates : All (fun cd =>
      ∥ constructor_context_certificate (Σ := Σ) Γ ci.(ci_ind) md p cd ∥)
      (map input_constructor inputs))
    (hwΓ : ∥ wf_local Σ Γ ∥) :
  {result & (recover_typed_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel
      infer Γ hwΓ ci md id p ptm i (map input_constructor inputs)
      (map input_raw_branch inputs) context_certificates sort_branches = Some result) *
    All2i (branch_reconstruction_agreement Γ ci.(ci_ind) md id p ptm) i inputs result.π1}.
Proof.
  induction inputs as [|[cd raw br] inputs ih] in i, ready, context_certificates |- *.
  - eexists. split; [reflexivity|constructor].
  - depelim ready. match goal with h : certified_branch_inference_ready _ _ _ _ _ _ _ _ _ |- _ =>
      destruct h as [[[names cache] sorting] bodies]
    end.
    pose proof (restored := recover_context_cache names cache).
    cbn [recover_typed_branches List.map input_constructor input_raw_branch].
    destruct (split_case_certificates cd (map input_constructor inputs) context_certificates)
      as [context_rule rest_rules].
    revert restored. cbn [input_reference_branch input_raw_branch input_constructor] in *.
    intro restored.
    destruct (computable_eq_dec raw.(Ast.bcontext)
      (map decl_name (map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd))))
      as [checked|invalid].
    2: { exfalso. apply invalid. now rw restored. }
    destruct (context_names_dec
      (map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd))
      (cstr_branch_context ci.(ci_ind) md cd)) as [cached|invalid].
    2: { exfalso. apply invalid. now rw restored. }
    revert checked cached. rw restored. intros checked cached.
    pose (hwΔ := map_squash
      (fun c : constructor_context_certificate (Σ := Σ) Γ ci.(ci_ind) md p cd =>
        c {| bcontext := br.(bcontext); bbody := tRel 0 |} cached) context_rule).
    destruct (sorting cached hwΔ) as [sorted accepted].
    unfold hwΔ in accepted. rw accepted.
    destruct (bodies hwΔ) as [[body [A hpf]] [found compared]].
    change (infer (Γ ,,, (case_branch_type ci.(ci_ind) md id p
      {| bcontext := br.(bcontext); bbody := tRel 0 |} ptm i cd).1) hwΔ raw.(Ast.bbody) =
      Some (existT _ body (existT _ A hpf))) in found.
    unfold hwΔ in found. rw found.
    destruct (answers (check_metadata_inferred_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel sorted A (map_squash fst hpf)
      (map_squash (fun h => (cumul_typing wfΣ _ Conv _ _ _ h).2) compared)))
      as [hb checkedbody]. rw checkedbody.
    destruct (ih (S i) ready rest_rules) as [[brs tail] [success comparisons]]. rw success.
    eexists. split; [reflexivity|]. constructor; [|exact comparisons].
    split; [reflexivity|exact compared].
Qed.

(** Expected branch types are checked before the body is inferred. The
    returned certificate types the recovered body at that expected type. *)
Lemma recover_typed_branches_complete Γ ci md id p ptm inputs i
    (ready : Alli (typed_branch_inference_ready Γ ci md id p ptm) i inputs)
    (context_certificates : All (fun cd =>
      ∥ constructor_context_certificate (Σ := Σ) Γ ci.(ci_ind) md p cd ∥)
      (map input_constructor inputs))
    (hwΓ : ∥ wf_local Σ Γ ∥) :
  {result & (recover_typed_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel
      infer Γ hwΓ ci md id p ptm i (map input_constructor inputs)
      (map input_raw_branch inputs) context_certificates
      (metadata_branch_type_checker (sq wfΣ) (sq hInj) normalize head_fuel validate
        Γ ci.(ci_ind) md id p ptm) = Some result) *
    All2i (branch_reconstruction_agreement Γ ci.(ci_ind) md id p ptm) i inputs result.π1}.
Proof.
  apply recover_certified_branches_complete.
  eapply Alli_impl; [exact ready|]. intros n input [[names [hT types]] bodies].
  unfold certified_branch_inference_ready. split; [|exact bodies].
  split; [exact names|]. intros cached hwΔ.
  unfold metadata_branch_type_checker.
  exact (answers (sort_metadata_at_complete wfΣ hInj hNorm normalize head_fuel
    validate hwΔ hT (types hwΔ))).
Qed.
End Branches.

Lemma eventually_alli {X} (P : nat -> X -> nat -> Type) i xs :
  Alli (fun i x => eventually (P i x)) i xs ->
  eventually (fun fuel => Alli (fun i x => P i x fuel) i xs).
Proof.
  induction 1 as [i|i x xs head tail ih].
  - exists 0. intros. constructor.
  - destruct (eventually_pair (P i x)
      (fun fuel => Alli (fun i x => P i x fuel) (S i) xs) head ih)
      as [bound success].
    exists bound. intros fuel enough. destruct (success fuel enough) as [first rest].
    now constructor.
Qed.

Section EventualBranches.
Context {cf : checker_flags} {Σ : global_env_ext} (settings : validation_settings Σ)
  (infer : nat -> forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).
Local Abbreviation conversion_budget := settings.(validation_conversion_budget).
Local Abbreviation head_fuel := settings.(validation_head_fuel).

Definition eventual_branch_input Γ (ci : case_info) md id p ptm i input : Type :=
  let cd := input.(input_constructor) in
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  typing Σ (Γ ,,, cbty.1) cbty.2 (tSort p.(psort)) *
  eventually (fun fuel => forall hwΔ,
    {result & (infer fuel (Γ ,,, cbty.1) hwΔ raw.(Ast.bbody) = Some result) *
      ∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) result.π1 cbty.2 ∥}).

Lemma eventual_branch_input_ready Γ ci md id p ptm i input
    (source : eventual_branch_input Γ ci md id p ptm i input) :
  eventually (fun fuel => typed_branch_inference_ready (infer fuel) (configured_validation settings fuel)
    Γ ci md id p ptm i input).
Proof.
  destruct source as [[[names cache] hT] bodies].
  destruct (validate_annotations_complete settings hT) as [type_bound types].
  destruct bodies as [body_bound bodies].
  exists (Nat.max type_bound body_bound). intros fuel enough.
  split.
  - split; [exact (names, cache)|]. split; [exact (sq hT)|]. apply types. lia.
  - apply bodies. lia.
Qed.

(** For a fixed predicate, declaration typing and recursive body completeness
    provide all validation bounds; no validation-success hypothesis is needed. *)
Theorem recover_typed_branches_eventual Γ ci md id p ptm inputs i
    (source : Alli (eventual_branch_input Γ ci md id p ptm) i inputs) :
  eventually (fun fuel => forall context_certificates hwΓ,
    {result & (recover_typed_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel
        (infer fuel) Γ hwΓ ci md id p ptm i
        (map input_constructor inputs) (map input_raw_branch inputs) context_certificates
        (metadata_branch_type_checker (sq wfΣ) (sq hInj) normalize head_fuel
          (configured_validation settings fuel) Γ ci.(ci_ind) md id p ptm) = Some result) *
      All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci.(ci_ind) md id p ptm)
        i inputs result.π1}).
Proof.
  assert (ready : Alli (fun i input => eventually (fun fuel =>
    typed_branch_inference_ready (infer fuel) (configured_validation settings fuel)
      Γ ci md id p ptm i input)) i inputs).
  { eapply Alli_impl; [exact source|]. intros n input complete.
    exact (eventual_branch_input_ready _ _ _ _ _ _ _ _ complete). }
  destruct (eventually_alli _ _ _ ready) as [bound complete].
  exists bound. intros fuel enough context_certificates hwΓ.
  exact (recover_typed_branches_complete wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel (infer fuel)
    (configured_validation settings fuel) Γ ci md id p ptm inputs i
    (complete fuel enough) context_certificates hwΓ).
Qed.
End EventualBranches.

Section BranchConversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The recovery comparison is precisely the body comparison required by
    PCUIC case congruence, read in the instantiated cached branch context. *)
Lemma recovered_branch_comparisons Γ ci md id p ptm inputs i outputs
    (caches : Alli (fun _ input => eq_context_upto_names
      input.(input_reference_branch).(bcontext)
      (cstr_branch_context ci md input.(input_constructor))) i inputs)
    (compared : All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci md id p ptm)
      i inputs outputs) :
  ∑ types, ∥ cumul_branches (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
    Γ p (map input_reference_branch inputs) outputs types ∥.
Proof.
  induction compared as [i|i input out inputs outputs [same bodies] rest ih].
  - exists []. apply sq. constructor.
  - depelim caches. cbn beta in *. destruct (ih caches) as [types tail].
    exists ((case_branch_type ci md id p input.(input_reference_branch) ptm i
      input.(input_constructor)).2 :: types).
    pose proof (bds := bodies). destruct bds as [bodies0].
    pose proof (tl := tail). destruct tl as [tail0].
    apply sq. constructor; [|exact tail0]. split.
    + rw same. reflexivity.
    + rw case_branch_type_fst in bodies0.
      rw (case_branch_context_eq a) in bodies0.
      exact bodies0.
Qed.
End BranchConversion.

Section CaseBranchConversion.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** With the predicate and scrutinee fixed, recovering convertible branch
    bodies preserves conversion of the entire case expression. *)
Theorem recovered_case_branches_conversion Γ ci p c inputs outputs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (hc : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
      md id p.(pindices) (case_predicate_context ci.(ci_ind) md id p))
    (left : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) (map input_reference_branch inputs))
    (right : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) outputs)
    (caches : Alli (fun _ input => eq_context_upto_names input.(input_reference_branch).(bcontext)
      (cstr_branch_context ci.(ci_ind) md input.(input_constructor))) 0 inputs)
    (compared : All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci.(ci_ind) md id p
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) 0 inputs outputs) :
  ∥ cumulSpec0 typing Σ Γ Conv
    (tCase ci p c (map input_reference_branch inputs)) (tCase ci p c outputs)
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c) ∥.
Proof.
  destruct (recovered_branch_comparisons _ _ _ _ _ _ _ _ _ caches compared)
    as [types comparisons].
  pose proof (cmp := comparisons). destruct cmp as [comparisons0]. apply sq.
  pose proof (sorted := case_type_sorting (wfΣ := wfΣ) declared hret side hc).
  eapply cumul_Case with (typs := types) (mdecl := md) (idecl := id)
    (ps := p.(psort)) (ps' := p.(psort)) (indices := p.(pindices)) (indices' := p.(pindices));
    try eassumption; try exact comparisons0.
  - apply compare_sort_refl.
  - exact (ComputationalSoundness.case_predicate_comparison_refl side hret).
  - now apply cumul_Refl.
  - exact (type_Case Σ Γ ci p c outputs p.(pindices) p.(psort) md id
      declared hret hc side right sorted).
Qed.
End CaseBranchConversion.

Section PredicateTransport.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma reconstructed_predicate_context_conversion {Γ ci md id p p' ps ps'}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (left : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
      p.(pindices) (case_predicate_context ci.(ci_ind) md id p))
    (right : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
      p'.(pindices) (case_predicate_context ci.(ci_ind) md id p'))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))) :
  conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p').
Proof.
  destruct left as [np pred cu hw cache elim rel typed fin eta indices sort].
  destruct right as [np' pred' cu' hw' cache' elim' rel' typed' fin' eta' indices' sort'].
  pose proof (hwΓ := (All_local_env_app_inv hw).1).
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred). }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    symmetry. exact (proj1 pred'). }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (parts := cumul_ctx_inst_All2 arguments).
  pose proof (prefix := All2_firstn _ _ _ _ _ #|p.(pparams)| parts).
  rw (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (same_count : #|p.(pparams)| = #|p'.(pparams)|) by lia.
  rw same_count (firstn_app_left _ _ _ eq_refl) in prefix.
  assert (parameters : All2 (fun a a' => ∑ A, typing Σ Γ a A *
      cumulSpec0 typing Σ Γ Conv a a' A) p.(pparams) p'.(pparams)).
  { eapply All2_impl; [exact prefix|]. intros a a' [A [conv [ha ha']]].
    exists A. exact (ha, conv). }
  rw (case_predicate_context_eq cache) (case_predicate_context_eq cache') in hw, hw' |- *.
  exact (alpha_predicate_ctx_cc_names (wfΣ := wfΣ) hwΓ declared cu cu' instances
    count count' sub sub' compared parameters cache cache' hw hw').
Qed.

(** Branch-context transport needs only the constructor declaration and the
    checked parameter walks. Its well-formedness certificates are derived,
    rather than supplied by metadata validation. *)
Lemma reconstructed_branch_context_conversion {Γ ind k md id cd p p' br br'}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (instance' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (parameters' : ctx_inst (typing Σ) Γ p'.(pparams)
      (List.rev (subst_instance p'.(puinst) md.(ind_params))))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (cache : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd))
    (cache' : eq_context_upto_names br'.(bcontext) (cstr_branch_context ind md cd)) :
  conv_ctx Σ (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd)
    (Γ ,,, case_branch_context ind md p' (forget_types br'.(bcontext)) cd).
Proof.
  assert (count : context_assumptions md.(ind_params) = #|p.(pparams)|).
  { pose proof (bound := ctx_inst_length parameters).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  assert (count' : context_assumptions md.(ind_params) = #|p'.(pparams)|).
  { pose proof (bound := ctx_inst_length parameters').
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) hwΓ (proj1 declared)
    instance instance' instances count count' arguments) as [sp [sp' [sub [sub' compared]]]].
  pose proof (hw := recovered_constructor_context_wf wfΣ (p := p) hwΓ declared instance parameters cache).
  pose proof (hw' := recovered_constructor_context_wf wfΣ (p := p') hwΓ declared instance' parameters' cache').
  rw (case_branch_context_eq cache) (case_branch_context_eq cache') in hw, hw' |- *.
  exact (alpha_branch_ctx_cc_names (wfΣ := wfΣ) hwΓ declared instance instance' instances
    count count' sub sub' compared cache cache' hw hw').
Qed.

(** Read the recovered body comparisons in the source predicate's branch
    contexts and expected types, as required by case congruence. *)
Lemma reconstructed_recovered_branch_comparisons Γ ci md id p p' ptm ptm' inputs i outputs
    (hwΓ : wf_local Σ Γ)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (instance' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (parameters' : ctx_inst (typing Σ) Γ p'.(pparams)
      (List.rev (subst_instance p'.(puinst) md.(ind_params))))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (source : Alli (fun n input =>
      declared_constructor Σ (ci, n) md id input.(input_constructor) *
      (eq_context_upto_names input.(input_reference_branch).(bcontext)
        (cstr_branch_context ci md input.(input_constructor)) *
       typing Σ (Γ ,,, (case_branch_type ci md id p input.(input_reference_branch) ptm n input.(input_constructor)).1)
         input.(input_reference_branch).(bbody)
         (case_branch_type ci md id p input.(input_reference_branch) ptm n input.(input_constructor)).2)) i inputs)
    (compared : All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci md id p' ptm') i inputs outputs) :
  ∑ types, ∥ cumul_branches (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
    Γ p (map input_reference_branch inputs) outputs types ∥.
Proof.
  induction compared as [i|i input out inputs outputs [same bodies] rest ih].
  - exists []. apply sq. constructor.
  - depelim source.
    match goal with h : declared_constructor _ _ _ _ _ * _ |- _ =>
      destruct h as [declared [cached typed]] end.
    destruct (ih source) as [types tail].
    assert (cached' : eq_context_upto_names out.(bcontext) (cstr_branch_context ci md input.(input_constructor)))
      by now rw same.
    exists ((case_branch_type ci md id p input.(input_reference_branch) ptm i input.(input_constructor)).2 :: types).
    pose proof (bds := bodies). destruct bds as [bodies0].
    pose proof (tl := tail). destruct tl as [tail0]. apply sq.
    pose proof (contexts := reconstructed_branch_context_conversion hwΓ declared instance instance'
      instances parameters parameters' arguments cached cached').
    pose proof (hwSource := typing_wf_local typed).
    pose proof (hwTarget := cumulSpec0_wf_local bodies0).
    rw case_branch_type_fst in typed, hwSource, bodies0, hwTarget.
    rw same in contexts.
    pose proof (typedTarget := context_conversion_typing (wfΣ := wfΣ)
      (conv_ctx_sym hwSource hwTarget contexts) hwTarget typed).
    pose proof (bodyComparison := reconstructed_subject_retype wfΣ bodies0 typedTarget).
    pose proof (sourceComparison := context_conversion_cumulSpec0 (wfΣ := wfΣ) contexts hwSource bodyComparison).
    constructor; [|exact tail0]. split; [now rw same|].
    rw (case_branch_context_eq cached) in sourceComparison. exact sourceComparison.
Qed.

(** The result type is transported too: dependent motives may change their
    parameters, indices, scrutinee, return term and stored universe sort. *)
Theorem reconstructed_case_conversion (hInj : Property1 Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) Γ ci p p' c c' brs brs' md id ps ps' types
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps))
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
      p.(pindices) (case_predicate_context ci.(ci_ind) md id p))
    (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs)
    (hc : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (hret' : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn) (tSort ps'))
    (side' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
      p'.(pindices) (case_predicate_context ci.(ci_ind) md id p'))
    (branches' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs')
    (hc' : typing Σ Γ c' (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))))
    (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort ps))
    (scrutinees : cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (bodies : cumul_branches (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ p brs brs' types) :
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs')
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c).
Proof.
  pose proof (contexts := reconstructed_predicate_context_conversion declared side side' instances arguments).
  pose proof (hw := typing_wf_local hret).
  pose proof (hw' := typing_wf_local hret').
  pose proof (right_return_left := context_cumulativity_typing (wfΣ := wfΣ)
    (conv_ctx_cumul_ctx contexts) hw hret').
  pose proof (sorts := reconstructed_domain_sort wfΣ hInj hNorm returns right_return_left).
  destruct (case_predicate_conv_subslet wfΣ (typing_wf_local hc) declared side side' hc hc'
    instances arguments scrutinees) as [sind [sind' [sub [sub' compared]]]].
  exact (case_comparison_step (wfΣ := wfΣ)
    (Ξ := case_predicate_context ci.(ci_ind) md id p')
    declared hret side branches hc hret' side' branches' hc' sorts
    (case_cumul_predicate side side' arguments instances returns) scrutinees bodies
    sub sub' compared hret'
    (conv_ctx_cumul_ctx (conv_ctx_sym hw hw' contexts)) (conv_ctx_cumul_ctx contexts)
    returns ltac:(now symmetry)).
Qed.
End PredicateTransport.
