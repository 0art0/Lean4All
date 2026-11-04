(* Distributed under the terms of the MIT license. *)
(** Direct validation of the provisional signatures used while checking
    constructors. Only Template contexts and signatures survive extraction. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICTelescopeWf PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateEnvUniverses
  TemplateDirectCheck TemplateDirectCheckCasts TemplateDirectCheckRecursive
  TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck TemplateDirectEnvCheck TemplateStagedEnvironment
  TemplateIndCheck TemplateConstructorReadback PCUICTelescopeType.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_context_assumptions := template_assumptions.

Lemma direct_context_assumptions_trans Γ :
  direct_context_assumptions (trans_local Γ) = context_assumptions Γ.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih]; cbn; now rw ?ih.
Qed.
Lemma direct_context_assumptions_view declarations valid Γ :
  direct_context_assumptions (direct_context_view declarations valid Γ) = direct_context_assumptions Γ.
Proof.
  induction Γ as [|[na [b|] A] Γ ih]; cbn; now rw ?ih.
Qed.

Definition direct_arity_signature params indices (raw : Ast.Env.one_inductive_body) :=
  {| signature_name := raw.(Ast.Env.ind_name);
     signature_indices := indices;
     signature_sort := raw.(Ast.Env.ind_sort);
     signature_type := template_products params
       (template_products indices (Ast.tSort raw.(Ast.Env.ind_sort)));
     signature_relevance := raw.(Ast.Env.ind_relevance) |}.
Definition direct_arity_block params bodies (raw : Ast.Env.mutual_inductive_body) :=
  {| signature_finite := raw.(Ast.Env.ind_finite);
     signature_npars := raw.(Ast.Env.ind_npars); signature_npars_rec := raw.(Ast.Env.ind_npars_rec);
     signature_params := params;
     signature_bodies := bodies;
     signature_universes := raw.(Ast.Env.ind_universes);
     signature_variance := raw.(Ast.Env.ind_variance) |}.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).
Local Abbreviation view := (direct_context_view declarations valid_instance).
Local Abbreviation check_context := (direct_context declarations universes valid_sort valid_instance guard).

Definition direct_arity_body raw_params (raw : Ast.Env.one_inductive_body) :
    partial (option template_inductive_signature) :=
  if valid_sort raw.(Ast.Env.ind_sort) &&
     eqb (relevance_of_sort raw.(Ast.Env.ind_sort)) raw.(Ast.Env.ind_relevance) &&
     eqb raw.(Ast.Env.ind_type)
       (template_products raw_params (template_products raw.(Ast.Env.ind_indices) (Ast.tSort raw.(Ast.Env.ind_sort))))
  then direct_bind (check_context (view raw_params) raw.(Ast.Env.ind_indices)) (fun _ =>
    p_ret (Some (direct_arity_signature (view raw_params) (view raw.(Ast.Env.ind_indices)) raw)))
  else p_ret None.

Fixpoint direct_arity_bodies params (raws : list Ast.Env.one_inductive_body) :
    partial (option (list template_inductive_signature)) :=
  match raws with
  | [] => p_ret (Some [])
  | raw :: rest => direct_bind (direct_arity_body params raw) (fun b =>
      direct_bind (direct_arity_bodies params rest) (fun bs => p_ret (Some (b :: bs))))
  end.

Definition direct_arities_with_universe_check (valid_universes : unit -> bool) (kn : kername)
    (raw : Ast.Env.mutual_inductive_body) : partial (option template_mutual_signature) :=
  if direct_freshb kn declarations then
    if valid_universes tt then
      if Nat.eqb (direct_context_assumptions raw.(Ast.Env.ind_params)) raw.(Ast.Env.ind_npars)
        && (Nat.leb raw.(Ast.Env.ind_npars_rec) raw.(Ast.Env.ind_npars)
          && template_variance_universes_ok raw) then
        direct_bind (check_context [] raw.(Ast.Env.ind_params)) (fun _ =>
          direct_bind (direct_arity_bodies raw.(Ast.Env.ind_params) raw.(Ast.Env.ind_bodies)) (fun bodies =>
            p_ret (Some (direct_arity_block (view raw.(Ast.Env.ind_params)) bodies raw))))
      else p_ret None
    else p_ret None
  else p_ret None.
Definition direct_arities (kn : kername) (univs : ContextSet.t)
    (raw : Ast.Env.mutual_inductive_body) :=
  direct_arities_with_universe_check (fun _ => is_left (on_udecl_dec univs raw.(Ast.Env.ind_universes))) kn raw.

Lemma direct_arities_with_prepared_universes kn univs raw :
  direct_arities_with_universe_check
    (fun _ => on_full_prepared_udeclb univs raw.(Ast.Env.ind_universes)
      (prepare_universes (direct_ext_constraints univs raw.(Ast.Env.ind_universes)))) kn raw =
  direct_arities kn univs raw.
Proof.
  unfold direct_arities, direct_arities_with_universe_check, direct_ext_constraints.
  rw on_full_prepared_udeclb_prepare. reflexivity.
Qed.
End Algorithm.

Lemma direct_arity_signature_trans params indices raw :
  direct_arity_signature (trans_local params) (trans_local indices) raw =
  trans_inductive_signature (arity_body params indices raw.(Ast.Env.ind_sort)
    raw.(Ast.Env.ind_name) raw.(Ast.Env.ind_kelim) raw.(Ast.Env.ind_relevance)).
Proof.
  unfold direct_arity_signature, trans_inductive_signature, arity_body, ind_arity. cbn.
  f_equal. rw (template_products_trans indices (Sort.super raw.(Ast.Env.ind_sort)) (tSort raw.(Ast.Env.ind_sort))).
  rw (template_products_trans params (it_sort_of_prod indices (Sort.super raw.(Ast.Env.ind_sort))) _). reflexivity.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation view := (direct_context_view declarations valid_instance).

Lemma direct_arity_body_correct params raw_params raw
    (wfparams : wf_local Σ params) (params_view : trans_local params = view raw_params) :
  exists result, direct_arity_body declarations universes valid_sort valid_instance guard raw_params raw ↦ result /\
    match result with
    | None => True
    | Some signature => ∥ ∑ indices,
        wf_local Σ (params ,,, indices) * wf_sort Σ raw.(Ast.Env.ind_sort) *
        isSortRel raw.(Ast.Env.ind_sort) raw.(Ast.Env.ind_relevance) *
        (trans_inductive_signature (arity_body params indices raw.(Ast.Env.ind_sort)
          raw.(Ast.Env.ind_name) raw.(Ast.Env.ind_kelim) raw.(Ast.Env.ind_relevance)) = signature) ∥
    end.
Proof.
  unfold direct_arity_body.
  destruct (_ && _ && _) eqn:valid.
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  apply andb_true_iff in valid as [valid shape]. apply andb_true_iff in valid as [sorted relevant].
  destruct (direct_context_correct wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) valid_sort valid_instance
    sorts instances guard guard_sound params wfparams raw.(Ast.Env.ind_indices))
    as [[ss|] [checked sound]].
  all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). 2: { exists None. split; [rw -params_view; now apply direct_bind_none|exact I]. }
  destruct sound as [[indices [[wfindices erased] recorded]]].
  eexists. split.
  - rw -params_view. eapply direct_bind_some; [exact checked|apply hasdef_ret].
  - apply sq. exists indices. split; [split; [split|]|].
    + exact wfindices.
    + now apply sorts.
    + now apply eqb_eq in relevant.
    + rw -erased. symmetry. apply direct_arity_signature_trans.
Qed.

Lemma direct_arity_bodies_correct params raw_params raws
    (wfparams : wf_local Σ params) (params_view : trans_local params = view raw_params) :
  exists result, direct_arity_bodies declarations universes valid_sort valid_instance guard raw_params raws ↦ result /\
    match result with
    | None => True
    | Some signatures => ∥ ∑ bodies,
        (map trans_inductive_signature bodies = signatures) *
        (forall kn md, md.(ind_params) = params -> forall i,
          Alli (on_ind_body (lift_typing typing) Σ kn md) i (map arities_body bodies)) ∥
    end.
Proof.
  induction raws as [|raw rest ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists []. split; [reflexivity|]. intros. constructor.
  - cbn [direct_arity_bodies].
    destruct (direct_arity_body_correct params raw_params raw wfparams params_view)
      as [[signature|] [head sound]].
    all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). 2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct ih as [[signatures|] [tail restSound]].
    all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). 2: { exists None. split; [eapply direct_bind_some; [exact head|now apply direct_bind_none]|exact I]. }
    exists (Some (signature :: signatures)). split.
    + eapply direct_bind_some; [exact head|]. eapply direct_bind_some; [exact tail|apply hasdef_ret].
    + destruct sound as [[indices [[[wfindices sorted] relevant] erased]]].
      destruct restSound as [[bodies [erasedBodies validBodies]]].
      apply sq. exists (arity_body params indices raw.(Ast.Env.ind_sort)
        raw.(Ast.Env.ind_name) raw.(Ast.Env.ind_kelim) raw.(Ast.Env.ind_relevance) :: bodies).
      split.
      * cbn [map]. now rw erased erasedBodies.
      * intros kn md parameters i. constructor.
        -- exact (on_ind_body_arity wfΣ parameters wfindices sorted relevant).
        -- now apply validBodies.
Qed.
Theorem direct_arities_correct kn raw
    (own_universes : raw.(Ast.Env.ind_universes) = Σ.2) :
  exists result, direct_arities declarations universes valid_sort valid_instance guard
    kn Σ.1.(PCUICEnvironment.universes) raw ↦ result /\
    match result with
    | None => True
    | Some signature => ∥ ∑ m,
        wf (arities_env Σ kn m) * (trans_mutual_signature m = signature) *
        (m.(ind_universes) = Σ.2) ∥
    end.
Proof.
  unfold direct_arities, direct_arities_with_universe_check.
  destruct (direct_freshb kn declarations) eqn:fresh.
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct (on_udecl_dec _ _) as [udecl|bad].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (Nat.eqb _ _ && _) eqn:npars.
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  apply andb_true_iff in npars as [npars variance].
  apply andb_true_iff in variance as [recursive_bound variance].
  apply Nat.leb_le in recursive_bound.
  apply Nat.eqb_eq in npars.
  destruct (direct_context_correct wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) valid_sort valid_instance
    sorts instances guard guard_sound [] localenv_nil raw.(Ast.Env.ind_params))
    as [[ss|] [checked sound]].
  all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). 2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct sound as [[params [[wfparams erased] recorded]]].
  rw app_context_nil_l in wfparams.
  destruct (direct_arity_bodies_correct params raw.(Ast.Env.ind_params) raw.(Ast.Env.ind_bodies)
    wfparams erased) as [[signatures|] [checkedBodies bodiesSound]].
  all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). 2: { exists None. split; [eapply direct_bind_some; [exact checked|now apply direct_bind_none]|exact I]. }
  eexists. split.
  - eapply direct_bind_some; [exact checked|].
    eapply direct_bind_some; [exact checkedBodies|apply hasdef_ret].
  - destruct bodiesSound as [[bodies [bodiesErased bodiesValid]]].
    apply sq. exists (arities_block raw params bodies). split; [split|exact own_universes].
    2: { rw -erased -bodiesErased. reflexivity. }
    assert (parameters : context_assumptions params = raw.(Ast.Env.ind_npars)).
    { rw -direct_context_assumptions_trans erased direct_context_assumptions_view. exact npars. }
    assert (same_env : (mk_global_env Σ.1.(PCUICEnvironment.universes)
      Σ.1.(PCUICEnvironment.declarations) Σ.1.(retroknowledge), raw.(Ast.Env.ind_universes)) = Σ).
    { rw own_universes. destruct Σ as [g u]. destruct g. reflexivity. }
    split; [exact wfΣ.1|]. constructor; [exact wfΣ.2|].
    refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
    + exact udecl.
    + cbn. rw same_env.
      refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
      * exact (bodiesValid kn (arities_decl (arities_block raw params bodies)) eq_refl 0).
      * exact wfparams.
      * exact parameters.
      * apply (fun h : pcuic_inductive_variance_ok _ _ = true => h).
        rw pcuic_inductive_variance_ok_arities.
        now rw -(template_variance_universes_ok_spec raw).
      * exact recursive_bound.
Qed.
End Correctness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (source_settings : direct_complete_settings Σ)
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) =
    Some source_settings.(direct_complete_declarations)).
(** Arity validation starts from a completed prefix. Its context checker uses
    the completed implementation even when the supplied validators also serve
    a later provisional environment. *)
Local Definition settings : direct_complete_settings Σ := {|
  direct_complete_model := @completed_direct_check_model _ _ _ _ _ _ source_settings.(direct_complete_retro)
    source_settings.(direct_complete_environment) source_settings.(direct_complete_injectivity)
    (direct_complete_heads source_settings)
    source_settings.(direct_complete_normalization) source_settings.(direct_complete_comparison)
    source_settings.(direct_complete_declarations) translated;
  direct_complete_sort := source_settings.(direct_complete_sort);
  direct_complete_instance := source_settings.(direct_complete_instance);
  direct_complete_sorts := source_settings.(direct_complete_sorts);
  direct_complete_instances := source_settings.(direct_complete_instances);
  direct_complete_guard := source_settings.(direct_complete_guard);
  direct_complete_guard_sound := source_settings.(direct_complete_guard_sound);
  direct_complete_guard_total := source_settings.(direct_complete_guard_total) |}.
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).

Lemma direct_arity_body_complete params indices raw
    (typed : wf_local Σ (params ,,, indices))
    (sorted : wf_sort Σ raw.(Ast.Env.ind_sort))
    (relevant : isSortRel raw.(Ast.Env.ind_sort) raw.(Ast.Env.ind_relevance))
    (erased : raw.(Ast.Env.ind_indices) = trans_local indices)
    (shape : raw.(Ast.Env.ind_type) = template_products (trans_local params)
      (template_products raw.(Ast.Env.ind_indices) (Ast.tSort raw.(Ast.Env.ind_sort)))) :
  direct_arity_body declarations universes valid_sort valid_instance guard
    (trans_local params) raw ↦ Some (completed_inductive_signature raw).
Proof.
  pose proof (wfparams := (All_local_env_app_inv typed).1).
  destruct (direct_context_complete settings [] params) as [paramsView paramsChecked].
  { now rw app_context_nil_l. }
  destruct (direct_context_complete settings params indices typed) as [indicesView [ss indicesChecked]].
  unfold direct_arity_body.
  rw (proj2 (settings.(direct_complete_sorts) _) sorted).
  change (relevance_of_sort raw.(Ast.Env.ind_sort) = raw.(Ast.Env.ind_relevance)) in relevant.
  rw relevant eqb_refl shape eqb_refl. cbn [andb]. rw paramsView erased.
  eapply direct_bind_some; [exact indicesChecked|]. rw indicesView.
  unfold direct_arity_signature, completed_inductive_signature. rw shape erased.
  apply hasdef_ret.
Qed.

Lemma direct_arity_body_complete_typed kn md i b raw
    (typed : on_ind_body (lift_typing typing) Σ kn md i b)
    (erased : completed_inductive_signature raw = trans_inductive_signature b) :
  direct_arity_body declarations universes valid_sort valid_instance guard
    (trans_local md.(ind_params)) raw ↦ Some (trans_inductive_signature b).
Proof.
  pose proof (f_equal signature_indices erased) as indices.
  pose proof (f_equal signature_sort erased) as sorted.
  pose proof (f_equal signature_type erased) as shape.
  pose proof (f_equal signature_relevance erased) as relevant.
  cbn in indices, sorted, shape, relevant.
  destruct (onArity typed) as [unused [s [arity rel]]].
  rw (ind_arity_eq typed) in arity.
  destruct (it_mkProd_or_LetIn_body (wfΣ := settings.(direct_complete_environment)) _ _ _ _ _ arity) as [T indexType].
  rw app_context_nil_l in indexType.
  destruct (it_mkProd_or_LetIn_body (wfΣ := settings.(direct_complete_environment)) _ _ _ _ _ indexType) as [U sortType].
  rw -erased. eapply direct_arity_body_complete.
  - exact (typing_wf_local sortType).
  - rw sorted. exact (conv_boundary_Sort_wf sortType).
  - rw sorted relevant. exact (ind_relevance_compat typed).
  - exact indices.
  - rw shape (ind_arity_eq typed) indices sorted.
    rw (template_products_trans b.(ind_indices) (Sort.super b.(ind_sort)) (tSort b.(ind_sort))).
    rw (template_products_trans md.(ind_params) (it_sort_of_prod b.(ind_indices) (Sort.super b.(ind_sort))) _).
    reflexivity.
Qed.

Lemma direct_arity_bodies_complete kn md bs raws i
    (typed : Alli (on_ind_body (lift_typing typing) Σ kn md) i bs)
    (erased : map completed_inductive_signature raws = map trans_inductive_signature bs) :
  direct_arity_bodies declarations universes valid_sort valid_instance guard
    (trans_local md.(ind_params)) raws ↦ Some (map trans_inductive_signature bs).
Proof.
  induction typed in raws, erased |- *; destruct raws as [|raw raws]; try discriminate erased.
  - apply hasdef_ret.
  - pose proof (f_equal (fun xs => List.hd (completed_inductive_signature raw) xs) erased) as head.
    pose proof (f_equal (@List.tl template_inductive_signature) erased) as tail.
    cbn [map List.hd List.tl] in head, tail. cbn [direct_arity_bodies map].
    eapply direct_bind_some; [exact (direct_arity_body_complete_typed _ _ _ _ _ p head)|].
    eapply direct_bind_some; [exact (IHtyped raws tail)|apply hasdef_ret].
Qed.

Theorem direct_arities_complete kn md raw
    (typed : on_inductive (lift_typing typing) Σ kn md)
    (fresh : fresh_global kn Σ.1.(PCUICEnvironment.declarations))
    (udecl : on_udecl Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes))
    (erased : completed_mutual_signature raw = trans_mutual_signature md) :
  direct_arities declarations universes valid_sort valid_instance guard
    kn Σ.1.(PCUICEnvironment.universes) raw ↦ Some (trans_mutual_signature md).
Proof.
  pose proof (f_equal signature_params erased) as params.
  pose proof (f_equal signature_bodies erased) as bodies.
  pose proof (f_equal signature_npars erased) as npars.
  cbn in params, bodies, npars.
  destruct (direct_context_complete settings [] md.(ind_params)) as [paramsView [ss checked]].
  { rw app_context_nil_l. exact (onParams typed). }
  unfold direct_arities, direct_arities_with_universe_check.
  rw (proj2 (direct_freshb_spec _ _ _ translated) fresh).
  destruct (on_udecl_dec _ _) as [valid|invalid]; [|contradiction].
  assert (recursive_bound : Nat.leb raw.(Ast.Env.ind_npars_rec) raw.(Ast.Env.ind_npars) = true).
  { apply Nat.leb_le. pose proof (f_equal signature_npars_rec erased) as nrec.
    cbn in nrec. rw nrec npars. exact (onNparsRec typed). }
  rw recursive_bound params direct_context_assumptions_trans (onNpars typed) npars Nat.eqb_refl.
  rw (template_variance_universes_ok_spec raw md
    (f_equal signature_variance erased) (f_equal signature_universes erased)).
  pose proof (onVariance typed : pcuic_inductive_variance_ok kn md = true) as variance.
  apply andb_true_iff in variance as [-> _]. cbn.
  eapply direct_bind_some; [exact checked|].
  eapply direct_bind_some.
  - exact (direct_arity_bodies_complete kn md _ _ 0 (onInductives typed) bodies).
  - rw paramsView. replace (direct_arity_block (trans_local (ind_params md))
      (map trans_inductive_signature (ind_bodies md)) raw)
      with (completed_mutual_signature raw).
    + rw erased. apply hasdef_ret.
    + unfold direct_arity_block, completed_mutual_signature. now rw params bodies.
Qed.
End Completeness.

(** The public worker's certificate is erased. It records the checked prefix,
    at the declaration's own universes, and the same three theory assumptions
    as direct term inference. No annotated declaration is computed. *)
Inductive direct_arity_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (declarations : Ast.Env.global_declarations)
    (univs : ContextSet.t) (udecl : universes_decl) (retro : MetaRocq.Common.Environment.Retroknowledge.t) (valid_sort : sort -> bool)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) : Prop :=
| certify_direct_arities {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ∥ ->
    univs = Σ.1.(PCUICEnvironment.universes) -> udecl = Σ.2 -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    direct_recursive_guard_spec (Σ := Σ) guard ->
    direct_arity_certificate declarations univs udecl retro valid_sort guard.

Definition direct_prepared_arities_worker declarations univs prepared retro valid_sort guard kn raw :=
  direct_arities_with_universe_check declarations (template_prepared_universes prepared retro (template_quot_names_of declarations))
    valid_sort (direct_prepared_instanceb (direct_ext_levels univs raw.(Ast.Env.ind_universes)) prepared)
    guard (fun _ => on_full_prepared_udeclb univs raw.(Ast.Env.ind_universes) prepared) kn raw.

Definition direct_arities_worker declarations univs retro valid_sort guard kn raw :=
  let prepared := prepare_universes (direct_ext_constraints univs raw.(Ast.Env.ind_universes)) in
  direct_prepared_arities_worker declarations univs prepared retro valid_sort guard kn raw.

Definition direct_arities_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations univs retro valid_sort guard kn raw
    (certificate : direct_arity_certificate declarations univs raw.(Ast.Env.ind_universes) retro valid_sort guard) :
  defined (direct_arities_worker declarations univs retro valid_sort guard kn raw).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    univsEqual own retroEq sorts guarded].
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. rw univsEqual own retroEq.
  destruct (direct_arities_correct wfΣ hInj hHeads hNorm hComparison translated valid_sort
    (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _) guard guarded kn raw own)
    as [result [[domain computed] sound]].
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). exact domain.
Qed.

Definition check_template_direct_arities {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations univs retro valid_sort guard kn raw certificate :
    option template_mutual_signature :=
  value (direct_arities_worker declarations univs retro valid_sort guard kn raw)
    (direct_arities_domain declarations univs retro valid_sort guard kn raw certificate).

Theorem check_template_direct_arities_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations univs retro valid_sort guard kn raw certificate signature :
  check_template_direct_arities declarations univs retro valid_sort guard kn raw certificate = Some signature ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) m,
      @wf _ cf gc (arities_env Σ kn m) * (trans_mutual_signature m = signature) *
      (m.(ind_universes) = Σ.2) *
      staged_declarations_translation (arities_env Σ kn m).1.(PCUICEnvironment.declarations)
        (stage_arities declarations kn signature) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    univsEqual own retroEq sorts guarded].
  unfold direct_arities_worker, direct_prepared_arities_worker in computed. rw direct_arities_with_prepared_universes in computed. rw univsEqual own retroEq in computed.
  destruct (direct_arities_correct wfΣ hInj hHeads hNorm hComparison translated valid_sort
    (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _) guard guarded kn raw own)
    as [result [actual sound]].
  revert computed. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). intro computed.
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [[m [[wfAr erased] univsM]]]. apply sq. exists cf, Σ, m.
  split; [split; [split; assumption|exact univsM]|].
  rw -erased. exact (stage_arities_translation Σ declarations kn m translated).
Qed.

Theorem check_template_direct_arities_complete {pc : PositivityCriterion} {pst : PositivityStable} {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (settings : direct_complete_settings Σ)
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) =
      Some settings.(direct_complete_declarations)) kn md raw certificate
    (valid_instance : settings.(direct_complete_instance) = direct_instanceb (global_ext_levels Σ) Σ)
    (own : raw.(Ast.Env.ind_universes) = Σ.2)
    (typed : on_inductive (lift_typing typing) Σ kn md)
    (fresh : fresh_global kn Σ.1.(PCUICEnvironment.declarations))
    (udecl : on_udecl Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes))
    (erased : completed_mutual_signature raw = trans_mutual_signature md) :
  check_template_direct_arities settings.(direct_complete_declarations) Σ.1.(PCUICEnvironment.universes)
    Σ.1.(PCUICEnvironment.retroknowledge) settings.(direct_complete_sort) settings.(direct_complete_guard) kn raw certificate = Some (trans_mutual_signature md).
Proof.
  apply (proj1 (hasdef_equiv _ _ _)). unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. rw own.
  pose proof (complete := direct_arities_complete settings translated kn md raw typed fresh udecl erased).
  revert complete. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). intro complete.
  rw valid_instance in complete. exact complete.
Qed.
