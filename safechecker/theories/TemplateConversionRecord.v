(* Distributed under the terms of the MIT license. *)
(** Typing the successive comparisons of dependent record fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICCtxInst PCUICSubslet
  PCUICAnnotatedSmash PCUICAnnotatedProjection PCUICProjectionConversion
  PCUICSubstCongr PCUICUnivSubst PCUICUnivSubstitutionConv PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICConversionBoundary PCUICCaseInstantiation PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICNormalComparisonSteps PCUICConstructorObserver.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateAnnotationCompleteness PCUICConversionCongruence
  TemplateConversion TemplateConversionComparison.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section RecordPrefix.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {Γ ind md id cd u pars c c'}
  (declared : declared_constructor Σ (ind, 0) md id cd)
  (projections : on_projections md ind.(inductive_mind) ind.(inductive_ind) id id.(ind_indices) cd)
  (instance : consistent_instance_ext Σ md.(ind_universes) u)
  (left : typing Σ Γ c (tInd ind u pars))
  (right : typing Σ Γ c' (tInd ind u pars))
  (count : #|pars| = md.(ind_npars))
  (parameters : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params)))).

(** Only observations preceding the target field are needed. In particular,
    the recursive comparison of that field is not a premise of its typing. *)
Lemma template_record_prefix_subslet limit
  (observations : forall k pd, k < limit -> nth_error id.(ind_projs) k = Some pd ->
    cumulSpec0 typing Σ Γ Conv
      (tProj (mkProjection ind md.(ind_npars) k) u pars pd.(proj_sort)@[u] c)
      (tProj (mkProjection ind md.(ind_npars) k) u pars pd.(proj_sort)@[u] c')
      (subst0 (c :: List.rev pars) pd.(proj_type)@[u])) :
  forall k, k <= limit -> k <= context_assumptions cd.(cstr_args) ->
    conv_subslet (Σ := Σ) Γ
      (projection_arguments ind md id u pars c k)
      (projection_arguments ind md id u pars c' k)
      (projection_prefix md cd u k).
Proof.
  intro k. induction k as [|k ih]; intros bounded size.
  - unfold projection_arguments, projection_prefix. cbn [PCUICAnnotatedProjection.record_projections app].
    rw Nat.sub_0_r projection_parameters_suffix.
    exact (conv_subslet_refl (projection_parameters_subslet declared projections instance left count parameters)).
  - specialize (ih ltac:(lia) ltac:(lia)).
    pose proof (fields_count := on_projs_all _ _ _ _ _ _ projections).
    destruct (nth_error id.(ind_projs) k) as [pd|] eqn:selected.
    2:{ apply nth_error_None in selected. lia. }
    pose proof (field := nth_error_alli selected (on_projs _ _ _ _ _ _ projections)).
    set (fields := smash_context [] (md.(ind_params) ,,, cd.(cstr_args))).
    set (N := context_assumptions cd.(cstr_args)) in *.
    change (match nth_error fields (N - S k) with
      | Some d => on_proj md id ind.(inductive_mind) ind.(inductive_ind) k pd d
      | None => False end) in field.
    destruct (nth_error fields (N - S k)) as [d|] eqn:lookup; [|contradiction field].
    pose proof (body := annotated_assumption_nth (assumption_context_smash_nil _) lookup).
    destruct d as [na [b|] A sd]; [discriminate body|].
    assert (suffix : skipn (N - S k) fields = vass na sd A :: skipn (N - k) fields).
    { rw (annotated_skipn_nth _ _ _ lookup). f_equal. f_equal. lia. }
    assert (field_type : forall t,
      subst0 (t :: List.rev pars) pd.(proj_type)@[u] =
      subst0 (projection_arguments ind md id u pars t k) A@[u]).
    { intro t. apply (instantiate_projection_type (d := vass na sd A));
        [exact field|exact (subst_instance_id_mdecl Σ u md instance)| |lia].
      rw count. symmetry. exact (onNpars (on_declared_inductive (proj1 declared)).1). }
    assert (projection : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd)
      by exact (conj declared (conj selected eq_refl)).
    pose proof (left_typed := declared_projection_typing projection left count parameters).
    pose proof (right_typed := declared_projection_typing projection right count parameters).
    pose proof (converted := observations k pd ltac:(lia) selected).
    rw (field_type c) in left_typed, converted. rw (field_type c') in right_typed.
    unfold projection_prefix. fold fields N. rw suffix.
    cbn [subst_instance subst_instance_context map_context_su].
    unfold projection_arguments. cbn [PCUICAnnotatedProjection.record_projections].
    rw nth_error_map selected. cbn [option_map app].
    constructor; assumption.
Qed.

(** The accepted prefix transports the right field to the left field's type.
    An inferred presentation of that type is handled by typing uniqueness. *)
Theorem template_record_field_retyping {k pd F}
  (selected : nth_error id.(ind_projs) k = Some pd)
  (observations : forall j previous, j < k -> nth_error id.(ind_projs) j = Some previous ->
    cumulSpec0 typing Σ Γ Conv
      (tProj (mkProjection ind md.(ind_npars) j) u pars previous.(proj_sort)@[u] c)
      (tProj (mkProjection ind md.(ind_npars) j) u pars previous.(proj_sort)@[u] c')
      (subst0 (c :: List.rev pars) previous.(proj_type)@[u]))
  (inferred : typing Σ Γ
    (tProj (mkProjection ind md.(ind_npars) k) u pars pd.(proj_sort)@[u] c) F) :
  typing Σ Γ (tProj (mkProjection ind md.(ind_npars) k) u pars pd.(proj_sort)@[u] c') F.
Proof.
  assert (bounded : k < context_assumptions cd.(cstr_args)).
  { pose proof (bound := nth_error_Some_length selected).
    rw (on_projs_all _ _ _ _ _ _ projections) in bound. exact bound. }
  destruct (projection_field_data (c := c) declared projections count selected bounded)
    as [na [A [lookup instantiate]]].
  pose proof (prefix := template_record_prefix_subslet k observations k ltac:(lia) ltac:(lia)).
  pose proof (fields_wf := projection_fields_wf declared projections instance left count parameters).
  pose proof (sorted := annotated_field_typing fields_wf lookup).
  assert (same_offset : S (context_assumptions cd.(cstr_args) - S k) =
    context_assumptions cd.(cstr_args) - k) by lia.
  rw same_offset in sorted.
  pose proof (types := typing_subst_congr_list (typing_wf_local left) prefix sorted).
  cbn [subst] in types.
  rw -(instantiate u instance) in types.
  assert (right_instantiate :
    subst0 (projection_arguments ind md id u pars c' k) A@[u] =
    subst0 (c' :: List.rev pars) pd.(proj_type)@[u]).
  { destruct (projection_field_data (c := c') declared projections count selected bounded)
      as [na' [A' [lookup' instantiate']]].
    rw lookup in lookup'. injection lookup' as names same_type. subst A'.
    exact (eq_sym (instantiate' u instance)). }
  rw right_instantiate in types.
  assert (projection : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd)
    by exact (conj declared (conj selected eq_refl)).
  pose proof (left_canonical := declared_projection_typing projection left count parameters).
  pose proof (right_canonical := declared_projection_typing projection right count parameters).
  pose proof (left_sorted := declared_projection_sorting projection left count parameters).
  eapply typing_along_cumul_path.
  - exact (typing_unique_path wfΣ _ _ _ _ left_canonical inferred).
  - eapply type_Cumul; [exact right_canonical|exact left_sorted|].
    now apply cumul_Sym.
Qed.
End RecordPrefix.

Definition template_record_projection ind md inst params c k (pd : projection_body) :=
  tProj (mkProjection ind md.(ind_npars) k) inst params pd.(proj_sort)@[inst] c.

Definition template_record_field_operation
  (infer : Ast.Env.context -> Ast.term -> option Ast.term)
  (sort_of : Ast.Env.context -> Ast.term -> option sort)
  (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
  Γ ind npars t u k :=
  let pr := mkProjection ind npars k in
  let left := Ast.tProj pr t in let right := Ast.tProj pr u in
  match infer Γ left with
  | Some field_type => match sort_of Γ field_type with
    | Some field_sort => compare Γ field_type field_sort left right
    | None => None end
  | None => None end.

Lemma template_compare_step_record declarations universes head sort_of infer compare neutral
  Γ A s t u ind inst args rawmd rawid
  (type_head : head Γ A = Some (Ast.mkApps (Ast.tInd ind inst) args))
  (left_head : head Γ t = Some t) (right_head : head Γ u = Some u)
  (lookup : template_inductive declarations ind = Some (rawmd, rawid))
  (record : template_eta_record rawid = true) :
  template_compare_step declarations universes head sort_of infer compare neutral Γ A s t u =
  template_compare_fields
    (template_record_field_operation infer sort_of compare Γ ind rawmd.(Ast.Env.ind_npars) t u)
    0 rawid.(Ast.Env.ind_projs).
Proof.
  unfold template_compare_step. rw type_head.
  destruct args as [|a args]; cbn [Ast.mkApps]; rw left_head right_head;
    cbn [AstUtils.decompose_app]; rw lookup record; reflexivity.
Qed.

Lemma template_compare_fields_map {X Y} (erase : X -> Y) compare k fields :
  template_compare_fields compare k (map erase fields) = template_compare_fields compare k fields.
Proof.
  induction fields as [|field fields ih] in k |- *; [reflexivity|].
  cbn [map template_compare_fields]. now rw ih.
Qed.

Section RecordComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {Γ ind md id cd inst params t u}
  (declared : declared_constructor Σ (ind, 0) md id cd)
  (record : eta_record id = true)
  (left : typing Σ Γ t (tInd ind inst params))
  (right : typing Σ Γ u (tInd ind inst params)).

Let field_conversion k pd :=
  ∥ ∑ A, cumulSpec0 typing Σ Γ Conv
    (template_record_projection ind md inst params t k pd)
    (template_record_projection ind md inst params u k pd) A ∥.

(** Eta reduces record conversion to its observations. Each observation may
    initially be presented at its own inferred type. *)
Theorem template_record_conversion_fields_iff :
  ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst params) ∥ <->
  forall k pd, nth_error id.(ind_projs) k = Some pd -> field_conversion k pd.
Proof.
  split.
  - intros [converted] k pd selected.
    pose proof (parameters := declared_observer_inductive_walk (wfΣ := wfΣ) (proj1 declared) left).
    destruct (eta_record_inv record) as [ctor [constructors [indices rest]]].
    rw /ind_telescope indices /app_context /= in parameters.
    pose proof (pairs := record_eta_projections_convert wfΣ declared record left right
      ltac:(apply cmp_universe_instance_refl; intro z; reflexivity)
      (cumul_ctx_inst_refl parameters) converted).
    apply sq. exact (All2_nth_error k
      (template_record_projection ind md inst params t k pd)
      (template_record_projection ind md inst params u k pd) pairs
      ltac:(unfold PCUICCumulativitySpec.record_projections; now rw nth_error_mapi selected)
      ltac:(unfold PCUICCumulativitySpec.record_projections; now rw nth_error_mapi selected)).
  - intro fields.
    assert (pairs : ∥ All2 (conversion_pair (Σ := Σ) Γ)
      (PCUICCumulativitySpec.record_projections ind md id inst params t)
      (PCUICCumulativitySpec.record_projections ind md id inst params u) ∥).
    { apply All2_sq. apply All2_from_nth_error.
      - unfold PCUICCumulativitySpec.record_projections. now rw !mapi_length.
      - intros k a b bound hl hr.
        unfold PCUICCumulativitySpec.record_projections in hl.
        unfold PCUICCumulativitySpec.record_projections in hr.
        rw nth_error_mapi in hl. rw nth_error_mapi in hr.
        destruct (nth_error id.(ind_projs) k) as [pd|] eqn:selected; [|discriminate hl].
        cbn in hl. cbn in hr. injection hl as <-. injection hr as <-.
        exact (fields k pd selected). }
    destruct pairs as [pairs].
    destruct (record_eta_walk (sq wfΣ) declared record (sq left)) as [walk].
    apply (record_eta_conversion_walk (sq wfΣ) declared record (sq left) (sq right)).
    apply sq. eapply cumul_ctx_inst_of_conv_pairs; [exact wfΣ|exact walk|].
    apply All2_app.
    + apply All2_refl. intros a A typed. exact (cumul_Refl typing Σ Γ Conv a A typed).
    + eapply All2_impl; [exact pairs|]. intros a b [A converted] B typed.
      exact (conversion_retype wfΣ converted typed).
Qed.

(** The record loop has the same verdict as conversion, provided each
    recursive field comparison is correct after the earlier ones accepted. *)
Theorem template_record_fields_correct compare answer
  (correct : forall k pd, nth_error id.(ind_projs) k = Some pd ->
    (forall j previous, j < k -> nth_error id.(ind_projs) j = Some previous ->
      field_conversion j previous) ->
    forall b, compare k = Some b -> (b = true <-> field_conversion k pd))
  (computed : template_compare_fields compare 0 id.(ind_projs) = Some answer) :
  template_verdict Σ Γ (tInd ind inst params) t u answer.
Proof.
  pose (R k := forall pd, nth_error id.(ind_projs) k = Some pd -> field_conversion k pd).
  assert (field_correct : forall k, 0 <= k < 0 + #|id.(ind_projs)| ->
    (forall j, j < k -> R j) ->
    forall b, compare k = Some b -> (b = true <-> R k)).
  { intros k bounds previous b found.
    destruct (nth_error id.(ind_projs) k) as [pd|] eqn:selected.
    - pose proof (component := correct k pd selected
        (fun j pd' smaller lookup => previous j smaller pd' lookup) b found).
      split.
      + intros accepted pd' selected'. rw selected in selected'. injection selected' as <-.
        exact ((proj1 component) accepted).
      + intro accepted. apply (proj2 component). exact (accepted pd selected).
    - apply nth_error_None in selected. lia. }
  pose proof (components := template_compare_fields_spec R compare 0 id.(ind_projs)
    ltac:(intros k smaller; lia) field_correct answer computed).
  unfold template_verdict. split.
  - intro accepted. apply (proj2 template_record_conversion_fields_iff).
    intros k pd selected. apply ((proj1 components) accepted k).
    + pose proof (nth_error_Some_length selected). lia.
    + exact selected.
  - intro converted. apply (proj2 components). intros k bounds pd selected.
    exact ((proj1 template_record_conversion_fields_iff) converted k pd selected).
Qed.

Theorem template_compare_step_record_correct declarations universes head sort_of infer compare neutral
  s rawmd rawid answer
  (type_head : head (trans_local Γ) (trans (tInd ind inst params)) = Some (trans (tInd ind inst params)))
  (left_head : head (trans_local Γ) (trans t) = Some (trans t))
  (right_head : head (trans_local Γ) (trans u) = Some (trans u))
  (lookup : template_inductive declarations ind = Some (rawmd, rawid))
  (raw_record : template_eta_record rawid = true)
  (fields : rawid.(Ast.Env.ind_projs) = map trans_projection_body id.(ind_projs))
  (correct : forall k pd, nth_error id.(ind_projs) k = Some pd ->
    (forall j previous, j < k -> nth_error id.(ind_projs) j = Some previous ->
      field_conversion j previous) ->
    forall b, template_record_field_operation infer sort_of compare (trans_local Γ)
      ind rawmd.(Ast.Env.ind_npars) (trans t) (trans u) k = Some b ->
      (b = true <-> field_conversion k pd))
  (computed : template_compare_step declarations universes head sort_of infer compare neutral
    (trans_local Γ) (trans (tInd ind inst params)) s (trans t) (trans u) = Some answer) :
  template_verdict Σ Γ (tInd ind inst params) t u answer.
Proof.
  rw (template_compare_step_record _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    type_head left_head right_head lookup raw_record) in computed.
  rw fields template_compare_fields_map in computed.
  exact (template_record_fields_correct _ _ correct computed).
Qed.
End RecordComparison.
