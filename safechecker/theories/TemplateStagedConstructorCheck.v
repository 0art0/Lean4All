(** Total checking of named constructor fields against a staged signature. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICSubstitution PCUICConversionBoundary PCUICUnivSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck
  TemplateDirectCheckRecursive TemplateStagedEnvironment TemplateStagedConversion
  PCUICConstructorType PCUICTelescopeType TemplateStagedDirectCheck
  TemplateDirectCheckAcceptanceHelpers TemplateEnvWalk TemplateBidirectional.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition staged_prepared_named_constructor ds levels prepared retro valid_sort guard kn i u params indices raw :=
  @direct_named_constructor (staged_completed_view ds) (template_prepared_universes prepared retro (staged_quot_names_of ds))
    (staged_direct_signatures ds) (staged_split_backend ds (template_prepared_universes prepared retro (staged_quot_names_of ds)))
    valid_sort (direct_prepared_instanceb levels prepared) guard kn i u params indices raw.

Definition staged_named_constructor ds levels constraints retro valid_sort guard kn i u params indices raw :=
  let prepared := prepare_universes constraints in
  staged_prepared_named_constructor ds levels prepared retro valid_sort guard kn i u params indices raw.

Inductive staged_constructor_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (ds : template_staged_declarations)
    (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t) (valid_sort : sort -> bool)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (kn : kername) (i : nat) (u : Instance.t) (params indices : Ast.Env.context) : Prop :=
| certify_staged_constructor {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds ∥ ->
    levels = global_ext_levels Σ -> constraints = Σ -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    direct_recursive_guard_spec (Σ := Σ) guard ->
    ∥ ∑ md id, declared_inductive Σ (mkInd kn i) md id *
      consistent_instance_ext Σ md.(ind_universes) u *
      (trans_local md.(ind_params)@[u] = params) *
      (trans_local id.(ind_indices)@[u] = indices) ∥ ->
    staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices.

Lemma staged_named_constructor_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn i u params indices raw
    (certificate : staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices) :
  defined (staged_named_constructor ds levels constraints retro valid_sort guard kn i u params indices raw).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [source]].
  destruct source as [md [id [[[declared consistent] parameters] arity_indices]]].
  subst levels constraints retro params indices.
  assert (wfempty : wf_local Σ []) by constructor.
  pose proof (context := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfempty declared consistent).1).
  rw app_context_nil_l /ind_telescope subst_instance_app_ctx in context.
  pose proof (parameters_wf := (All_local_env_app_inv context).1).
  destruct (direct_named_constructor_correct wfΣ hInj hNorm hComparison
    (staged_direct_environment_contract wfΣ ds translated)
    (staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded kn i u md.(ind_params)@[u] id.(ind_indices)@[u] id.(ind_sort)@[u] raw parameters_wf context)
    as [result [computed sound]].
  try unfold staged_named_constructor; try unfold staged_prepared_named_constructor; try rw (staged_quot_names_translated _ _ translated).
  destruct computed as [domain computed]. exact domain.
Qed.

Definition check_template_staged_named_constructor {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn i u params indices raw
    (certificate : staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices) :
    option direct_constructor_data :=
  value (staged_named_constructor ds levels constraints retro valid_sort guard kn i u params indices raw)
    (staged_named_constructor_domain ds levels constraints retro valid_sort guard kn i u params indices raw certificate).

Theorem check_template_staged_named_constructor_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn i u params indices raw
    certificate data :
  check_template_staged_named_constructor ds levels constraints retro valid_sort guard kn i u params indices raw certificate = Some data ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) (md : mutual_inductive_body) (id : one_inductive_body) (cd : constructor_body),
    declared_inductive Σ (mkInd kn i) md id *
    (trans_local md.(ind_params)@[u] = params) * (trans_local id.(ind_indices)@[u] = indices) *
    (cd.(cstr_type) = cstr_canonical u kn i md.(ind_params)@[u] cd.(cstr_args) cd.(cstr_indices) id.(ind_sort)@[u]) *
    (context_assumptions cd.(cstr_args) = cd.(cstr_arity)) *
    @typing cf gc Σ [] cd.(cstr_type)
      (tSort (it_sort_of_prod md.(ind_params)@[u] (it_sort_of_prod cd.(cstr_args) id.(ind_sort)@[u]))) *
    (direct_named_constructor_erasure cd = data.(direct_constructor_checked)) *
    (map decl_sort cd.(cstr_args) = data.(direct_constructor_sorts)) *
    constructor_adaptation template_adaptation raw data.(direct_constructor_checked) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [source]].
  destruct source as [md [id [[[declared consistent] parameters] arity_indices]]].
  subst levels constraints retro params indices.
  assert (wfempty : wf_local Σ []) by constructor.
  pose proof (context := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfempty declared consistent).1).
  rw app_context_nil_l /ind_telescope subst_instance_app_ctx in context.
  pose proof (parameters_wf := (All_local_env_app_inv context).1).
  destruct (direct_named_constructor_correct wfΣ hInj hNorm hComparison
    (staged_direct_environment_contract wfΣ ds translated)
    (staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded kn i u md.(ind_params)@[u] id.(ind_indices)@[u] id.(ind_sort)@[u] raw parameters_wf context)
    as [result [execution sound]].
  try unfold staged_named_constructor in computed; try unfold staged_prepared_named_constructor in computed; try rw (staged_quot_names_translated _ _ translated) in computed. try unfold staged_named_constructor; try unfold staged_prepared_named_constructor; try rw (staged_quot_names_translated _ _ translated). assert (result = Some data) by (eapply direct_hasdef_unique; [exact execution|exact computed]).
  subst result.
  destruct (direct_named_constructor_formation wfΣ kn i u _ _ md id raw data declared consistent eq_refl eq_refl sound)
    as [[cd [[[[[[[shape arity] wfargs] inst] typed] erased] args_sorts] adapted]]].
  apply sq. exists cf, Σ, md, id, cd. split; [|exact adapted].
  repeat first [assumption | reflexivity | split].
Qed.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) ds
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Theorem check_template_staged_named_constructor_complete kn i u params indices args xs s r raw
    (wfargs : wf_local Σ (params ,,, args)) (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, args) xs (List.rev (lift_context #|args| 0 indices)))
    (typed : typing Σ [] (cstr_canonical u kn i params args xs s) (tSort r))
    (rawargs : raw.(Ast.Env.cstr_args) = trans_local args)
    (rawindices : raw.(Ast.Env.cstr_indices) = map trans xs)
    (rawtype : raw.(Ast.Env.cstr_type) = trans (cstr_canonical u kn i params args xs s))
    (rawarity : raw.(Ast.Env.cstr_arity) = context_assumptions args) certificate :
  exists ss, check_template_staged_named_constructor ds (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
    kn i u (trans_local params) (trans_local indices) raw certificate =
    Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |}.
Proof.
  pose (settings := TemplateStagedDirectCheck.staged_direct_settings wfΣ hInj hHeads hNorm hComparison
    ds translated valid_sort sorts guard sound_guard complete_guard).
  destruct (direct_named_constructor_complete settings kn i u params indices args xs s r raw
    wfargs wfindices inst typed rawargs rawindices rawtype rawarity) as [ss computed].
  exists ss. try unfold check_template_staged_named_constructor; try (match goal with |- value _ ?d = _ => generalize d end); try unfold staged_named_constructor; try unfold staged_prepared_named_constructor; try rw (staged_quot_names_translated _ _ translated); try intro hdom. exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
End Completeness.
