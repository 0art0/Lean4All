(* Distributed under the terms of the MIT license. *)
(** Typed pending signatures justify the complete direct body worker. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveAssembly TemplateDirectInductiveCheck
  TemplateStagedEnvironment TemplateDirectConversionModel TemplateDirectBlockConstructors
  TemplateStagedBlockConstructors TemplateDirectCheck TemplateDirectCheckRecursive TemplateDirectCheckAcceptance
  TemplateDirectArityCheck TemplateIndCheck TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Body.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) kn md
  (wfAr : wf (arities_env Σ kn md))
  (hInj : Property1 (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md)) {hretroW : RetroknowledgeWellformed (arities_env Σ kn md)}
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
  (hComparison : DeclarativeComparisonInjectivity (arities_env Σ kn md))
  ds (translated : staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
  (valid_sort : sort -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort (arities_env Σ kn md) s)
  guard (guarded : direct_recursive_guard_spec (Σ := arities_env Σ kn md) guard)
  (formed : on_inductive (lift_typing typing) Σ kn (arities_decl md)).

Lemma direct_inductive_body_correct i body raw
    (bodyValid : on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
    (declared : declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body))
    (consistent : consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md))
    (params_identity : md.(ind_params)@[abstract_ind_instance md] = md.(ind_params))
    (indices_identity : body.(ind_indices)@[abstract_ind_instance md] = body.(ind_indices))
    (sort_identity : body.(ind_sort)@[abstract_ind_instance md] = body.(ind_sort))
    (wfparams : wf_local (arities_env Σ kn md) md.(ind_params))
    (wfindices : wf_local (arities_env Σ kn md) (md.(ind_params) ,,, body.(ind_indices))) :
  exists result,
    direct_inductive_body ds (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md) (arities_env Σ kn md).1.(retroknowledge)
      valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        direct_same_signature body completed *
        on_ind_body (lift_typing typing) Σ kn md i completed *
        (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed = Some checked) *
        All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
          raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥
    end.
Proof.
  pose proof (contract := staged_direct_environment_contract wfAr ds translated).
  destruct (direct_block_constructors_correct wfAr hInj hNorm hComparison contract
    (staged_direct_conversion_contract wfAr hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md))
    sorts (direct_instanceb_spec _ _) guard guarded kn #|md.(ind_bodies)| i (abstract_ind_instance md)
    md.(ind_params) body.(ind_indices) (arities_decl md) (arities_body body) raw.(Ast.Env.ind_ctors)
    declared consistent params_identity indices_identity wfparams wfindices)
    as [[datas|] [computed sound]].
  - destruct sound as [evidence]. cbn in evidence. rw sort_identity in evidence.
    destruct (direct_finish_constructor_checks_correct Σ kn md wfAr hInj hHeads hNorm hComparison ds
      (@direct_environment_view _ _ _ _ contract) formed i body raw datas bodyValid evidence)
      as [result [finished accepted]].
    exists result. split; [|exact accepted]. unfold direct_inductive_body.
    eapply direct_bind_some; [|exact finished].
    cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.u
      TemplateDirectInductiveCheck.params trans_mutual_signature trans_inductive_signature
      signature_bodies signature_params signature_universes signature_indices].
    try unfold staged_prepared_block_constructors. try rw (staged_quot_names_translated _ _ translated). rw length_map. exact computed.
  - exists None. split; [|exact I]. unfold direct_inductive_body. apply direct_bind_none.
    cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.u
      TemplateDirectInductiveCheck.params trans_mutual_signature trans_inductive_signature
      signature_bodies signature_params signature_universes signature_indices].
    try unfold staged_prepared_block_constructors. try rw (staged_quot_names_translated _ _ translated). rw length_map. exact computed.
Qed.
End Body.

From MetaRocq.SafeChecker Require Import TemplateDirectInductiveMetadata.

Section Bodies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) kn md
  (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ} (wfAr : wf (arities_env Σ kn md)) (own : md.(ind_universes) = Σ.2)
  (hInj : Property1 (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md))
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
  (hComparison : DeclarativeComparisonInjectivity (arities_env Σ kn md))
  ds (translated : staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
  (valid_sort : sort -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort (arities_env Σ kn md) s)
  guard (guarded : direct_recursive_guard_spec (Σ := arities_env Σ kn md) guard).

Lemma direct_inductive_bodies_correct i bodies raws
    (selected : Alli (fun j body => nth_error md.(ind_bodies) j = Some body) i bodies) :
  exists result,
    direct_inductive_bodies ds (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md) (arities_env Σ kn md).1.(retroknowledge)
      valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        All2 direct_same_signature bodies completed *
        Alli (on_ind_body (lift_typing typing) Σ kn md) i completed *
        All2 (fun source raw => trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
          (abstract_ind_instance md) source = Some raw) completed checked *
        All2 (fun raw source => All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
          (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) source.(ind_ctors)) raws completed ∥
    end.
Proof.
  induction selected as [i|i body bodies found selected ih] in raws |- *; destruct raws as [|raw raws];
    cbn [map direct_inductive_bodies].
  - exists (Some []). split; [apply hasdef_ret|apply sq; exists []; repeat split; constructor].
  - exists None. split; [apply hasdef_ret|exact I].
  - exists None. split; [apply hasdef_ret|exact I].
  - destruct (direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
      as [[valid declared consistent parameters indices sort wfparams wfindices]].
    destruct (direct_inductive_body_correct Σ kn md wfAr hInj hHeads hNorm hComparison ds translated
      valid_sort sorts guard guarded (direct_arities_formation Σ kn md own wfAr)
      i body raw valid declared consistent parameters indices sort wfparams wfindices)
      as [[checked|] [computed sound]].
    2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct (ih raws) as [[checkedTail|] [tail tailSound]].
    2: { exists None. split; [eapply direct_bind_some; [exact computed|now apply direct_bind_none]|exact I]. }
    exists (Some (checked :: checkedTail)). split.
    + eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact tail|apply hasdef_ret].
    + destruct sound as [[source [[[same formed] erased] readback]]],
        tailSound as [[sources [[[sameTail formedTail] erasedTail] readbackTail]]].
      apply sq. exists (source :: sources). repeat split; constructor; assumption.
Qed.
End Bodies.

Lemma direct_all_bodies_selected (bodies : list one_inductive_body) :
  Alli (fun i body => nth_error bodies i = Some body) 0 bodies.
Proof.
  apply forall_nth_error_Alli. intros i body found. exact found.
Qed.
