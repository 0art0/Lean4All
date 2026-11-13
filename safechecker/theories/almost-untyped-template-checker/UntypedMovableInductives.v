(* Distributed under the terms of the MIT license. *)
(** Movable inductive arguments use the ordinary untyped comparison graph.
    A chain of the complete nodes supplies the binder-stable entry goals. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICConversionChain PCUICCtxInst PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICIndMovable PCUICChainCollapse.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains PCUICSafeConversionNodeWalk
  TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCoreSize.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedSource UntypedCompleteness UntypedMovableCompleteness UntypedMovableEntries.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module EC := PCUICSafeConversionElChains.
Module NW := PCUICSafeConversionNodeWalk.

Section Inductives.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}
 {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}.
Local Abbreviation body := (@execution_step declarations universes backend engine).
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

Lemma movable_ind_arguments_complete bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
 Γ ind u u' args args' md id v s s' n n'
 (declared : declared_inductive Σ ind md id)
 (variance : ind_var ind md id = Some v)
 (typedL : typing Σ Γ (tInd ind u args) (tSort s))
 (typedR : typing Σ Γ (tInd ind u' args') (tSort s'))
 (left : C.deep_args Σ Γ args (List.rev (ind_telescope md id u)) n)
 (right : C.deep_args Σ Γ args' (List.rev (ind_telescope md id u')) n')
 (bounds : All (fun x => ∑ A nA so m,
   C.deep_normal Σ Γ x m A nA so × nf_core_size m < bound) args) :
 exists answer,
   orec_returns body (Untyped.all_conv (trans_local Γ) (map trans args) (map trans args')) (Some answer) /\
   (∥ Chain Σ Γ (tInd ind u args) (tInd ind u' args') ∥ -> answer = true).
Proof.
 assert (telescope : forall w, List.rev (ind_telescope md id w) =
   subst_telescope [] 0 (ind_declared_telescope md id)@[w]).
 { intro w. rw PCUICCtxInst.subst_telescope_empty.
   unfold ind_telescope, ind_declared_telescope. apply PCUICUnivSubst.rev_subst_instance. }
 destruct (NW.deep_args_transport _ _ _ _ _ (telescope u) left) as [left' _].
 destruct (NW.deep_args_transport _ _ _ _ _ (telescope u') right) as [right' _].
 assert (mov : movable_tel [] (ind_declared_telescope md id) = true).
 { apply (ind_movable_tel ind). exact (PCUICChainCollapse.ind_var_movable _ _ _ _ variance).1. }
 assert (inv : NW.walk_inv (Σ := Σ) Γ [] [] []).
 { intros j l e. destruct j; discriminate e. }
 destruct (movable_arguments_walk wfΣ hInj hNorm hComparison bound Γ u u'
   (fun pre σ σ' d tel f g nf nA nf' nA' normalL normalR hm movable invariant lower =>
     untyped_movable_entry wfΣ hInj hHeads hNorm hComparison bound ih
       Γ pre σ σ' u u' d tel f g nf nA nf' nA' hm movable invariant normalL normalR lower)
   (ind_declared_telescope md id) [] [] [] args args' n n' mov inv left' right' bounds)
   as [answer [run complete]].
 exists answer. split; [exact run|]. intros [nodes]. apply complete. apply sq.
 exact (EC.ind_nodes_goal wfΣ hNorm hInj declared variance typedL typedR nodes).2.
Qed.
End Inductives.
