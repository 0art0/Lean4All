(** Completeness half of TemplateDirectArityCheck, kept apart from its soundness half (TO_REVIEW note 53). *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICTelescopeWf PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck TemplateDirectEnvCheck TemplateStaged TemplateIndCheck TemplateConstructorReadback.
From MetaRocq.PCUIC Require Import PCUICTelescopeType.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require Import TemplateDirectArityCheck TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness.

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
