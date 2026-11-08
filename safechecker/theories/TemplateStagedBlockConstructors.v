(** Total checking of encoded constructor lists against a staged signature. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICSubstitution PCUICConversionBoundary PCUICUnivSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectBlockConstructors TemplateStagedConstructorCheck TemplateDirectCheck
  TemplateDirectCheckRecursive TemplateStagedEnvironment TemplateStagedConversion
  PCUICConstructorType PCUICTelescopeType TemplateStagedDirectCheck
  TemplateDirectCheckAcceptance TemplateEnvWalk TemplateBidirectional.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition staged_prepared_block_constructors ds levels prepared retro valid_sort guard kn ninds i u params indices raws :=
  @direct_block_constructors (staged_completed_view ds) (template_prepared_universes prepared retro (staged_quot_names_of ds))
    (staged_direct_signatures ds) (staged_split_backend ds (template_prepared_universes prepared retro (staged_quot_names_of ds)))
    valid_sort (direct_prepared_instanceb levels prepared) guard kn ninds i u params indices raws.

Definition staged_block_constructors ds levels constraints retro valid_sort guard kn ninds i u params indices raws :=
  let prepared := prepare_universes constraints in
  staged_prepared_block_constructors ds levels prepared retro valid_sort guard kn ninds i u params indices raws.

Lemma staged_block_constructors_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn ninds i u params indices raws
    (certificate : staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices) :
  defined (staged_block_constructors ds levels constraints retro valid_sort guard kn ninds i u params indices raws).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [source]].
  destruct source as [md [id [[[declared consistent] parameters] arity_indices]]].
  subst levels constraints retro params indices.
  assert (wfempty : wf_local Σ []) by constructor.
  pose proof (context := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfempty declared consistent).1).
  rw app_context_nil_l /ind_telescope subst_instance_app_ctx in context.
  pose proof (parameters_wf := (All_local_env_app_inv context).1).
  destruct (direct_block_constructors_correct wfΣ hInj hNorm hComparison
    (staged_direct_environment_contract wfΣ ds translated)
    (staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded kn ninds i u md.(ind_params)@[u] id.(ind_indices)@[u] md id raws
    declared consistent eq_refl eq_refl parameters_wf context) as [result [computed sound]].
  try unfold staged_block_constructors; try unfold staged_prepared_block_constructors; try rw (staged_quot_names_translated _ _ translated). destruct computed as [domain computed]. exact domain.
Qed.

Definition check_template_staged_block_constructors {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn ninds i u params indices raws
    (certificate : staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices) :
    option (list direct_constructor_data) :=
  value (staged_block_constructors ds levels constraints retro valid_sort guard kn ninds i u params indices raws)
    (staged_block_constructors_domain ds levels constraints retro valid_sort guard kn ninds i u params indices raws certificate).

Theorem check_template_staged_block_constructors_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn ninds i u params indices raws
    certificate datas :
  check_template_staged_block_constructors ds levels constraints retro valid_sort guard kn ninds i u params indices raws certificate = Some datas ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) (md : mutual_inductive_body) (id : one_inductive_body),
    declared_inductive Σ (mkInd kn i) md id *
    (trans_local md.(ind_params)@[u] = params) * (trans_local id.(ind_indices)@[u] = indices) *
    All2 (@direct_constructor_evidence cf gc pc pst Σ kn ninds i u md.(ind_params)@[u] id.(ind_indices)@[u] id.(ind_sort)@[u]) raws datas ∥.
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
  destruct (direct_block_constructors_correct wfΣ hInj hNorm hComparison
    (staged_direct_environment_contract wfΣ ds translated)
    (staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded kn ninds i u md.(ind_params)@[u] id.(ind_indices)@[u] md id raws
    declared consistent eq_refl eq_refl parameters_wf context) as [result [execution sound]].
  try unfold staged_block_constructors in computed; try unfold staged_prepared_block_constructors in computed; try rw (staged_quot_names_translated _ _ translated) in computed. try unfold staged_block_constructors; try unfold staged_prepared_block_constructors; try rw (staged_quot_names_translated _ _ translated). assert (result = Some datas) by (eapply direct_hasdef_unique; [exact execution|exact computed]).
  subst result. destruct sound as [sound]. apply sq. exists cf, Σ, md, id.
  repeat first [assumption | reflexivity | split].
Qed.

