From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Fixpoints and cofixpoints in the one-context checker: the two blocks are
    compared definition by definition, the types in the ambient context and
    the bodies under the LEFT block's context. The specification's congruence
    rules ([conv_Fix], [conv_CoFix]) take each side's own typing data from
    its inversion; the right bodies are read in the left context by context
    conversion ([def_body_moved]). *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedCumulTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Syntax Require Import PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations TemplateConversionSimulations TemplateConversionSplitNeutrals PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedSpineNormal.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes PCUICSafeConversionView.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICChainCollapse PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
Import TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionFoundations.TemplateConversionContexts.
Set Default Goal Selector "!".

Lemma trans_fix_inv t ds k : spine_plain t -> trans t = Ast.tFix ds k ->
 ∑ ds0, (strip_up t = tFix ds0 k) × (ds = map template_erased_definition ds0).
Proof.
 unfold spine_plain, plain.
 induction t; cbn; intro pl; try discriminate.
 - exact (IHt pl).
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - intros [= <- <-]. exists mfix. split; reflexivity.
 - destruct prim as [tag value]. destruct value; discriminate.
 - contradiction.
Qed.

Lemma trans_cofix_inv t ds k : spine_plain t -> trans t = Ast.tCoFix ds k ->
 ∑ ds0, (strip_up t = tCoFix ds0 k) × (ds = map template_erased_definition ds0).
Proof.
 unfold spine_plain, plain.
 induction t; cbn; intro pl; try discriminate.
 - exact (IHt pl).
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - intros [= <- <-]. exists mfix. split; reflexivity.
 - destruct prim as [tag value]. destruct value; discriminate.
 - contradiction.
Qed.

Section Fix.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Local Abbreviation under := (returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations))).

Local Abbreviation typeCheck d e :=
 (if Nat.eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
     eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance)
  then Untyped.conv d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) else Untyped.pure (Some false)).

(** The types, with the metadata the checker equates. *)
Lemma block_types Γ : forall ds es,
 Forall2 (fun d e => under (if Nat.eqb (template_erased_definition d).(TemplateBasicAst.rarg)
     (template_erased_definition e).(TemplateBasicAst.rarg) &&
     eqb (template_erased_definition d).(TemplateBasicAst.dname).(binder_relevance)
       (template_erased_definition e).(TemplateBasicAst.dname).(binder_relevance)
   then Untyped.conv (trans_local Γ) (template_erased_definition d).(TemplateBasicAst.dtype)
     (template_erased_definition e).(TemplateBasicAst.dtype)
   else Untyped.pure (Some false)) (Some true)) ds es ->
 All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
 All (on_def_type (lift_typing1 (typing Σ)) Γ) es ->
 ∥ All2 (fun d d' =>
     d.(rarg) = d'.(rarg)
     × PCUICConversionChain.Chain Σ Γ d.(dtype) d'.(dtype)
     × eq_binder_annot d.(dname) d'.(dname)
     × (relevance_of_sort d.(dsort) = relevance_of_sort d'.(dsort))) ds es ∥.
Proof.
 intros ds es checks. induction checks as [|d e ds es check _ ih]; intros typedL typedR.
 - apply sq. constructor.
 - inversion typedL as [|? ? onTypeL typedL']; subst. inversion typedR as [|? ? onTypeR typedR']; subst.
   destruct (ih typedL' typedR') as [tail].
   cbn [template_erased_definition TemplateBasicAst.rarg TemplateBasicAst.dname TemplateBasicAst.dtype] in check.
   destruct (Nat.eqb d.(rarg) e.(rarg)) eqn:rargs; [|apply under_ret_inv in check; discriminate check].
   destruct (eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)) eqn:names;
     [|apply under_ret_inv in check; discriminate check].
   cbn [andb] in check. apply under_conv_true in check. cbn [sound_request] in check.
   apply Nat.eqb_eq in rargs. apply ReflectEq.eqb_eq in names.
   destruct (def_type_typing (sq onTypeL)) as [typeL]. destruct (def_type_typing (sq onTypeR)) as [typeR].
   pose proof (join := check eq_refl Γ _ _ eq_refl eq_refl eq_refl _ _ typeL typeR (inr (_; _; (eq_refl, eq_refl)))).
   destruct (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_join_type_chain wfΣ hInj hHeads hNorm hComparison join typeL typeR) as [ch].
   apply sq. constructor; [|exact tail].
   exact (rargs, (ch, (names, PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj ch typeL typeR))).
Qed.

(** The definitions, bodies compared under the left block. *)
Lemma block_definitions Γ ds0 es0
 (hwL : wf_local Σ (Γ ,,, fix_context ds0))
 (moves : PCUICSafeConversionView.EC.ctx_moves (Σ := Σ) (Γ ,,, fix_context ds0) (Γ ,,, fix_context es0))
 (elen : #|fix_context es0| = #|fix_context ds0|) : forall ds es,
 All2 (fun d d' =>
     d.(rarg) = d'.(rarg)
     × PCUICConversionChain.Chain Σ Γ d.(dtype) d'.(dtype)
     × eq_binder_annot d.(dname) d'.(dname)
     × (relevance_of_sort d.(dsort) = relevance_of_sort d'.(dsort))) ds es ->
 Forall2 (fun d e => under (Untyped.conv (template_fix_context (map template_erased_definition ds0) ++ trans_local Γ)
   (template_erased_definition d).(TemplateBasicAst.dbody) (template_erased_definition e).(TemplateBasicAst.dbody))
   (Some true)) ds es ->
 All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
 All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds0) Γ) ds ->
 All (on_def_body (lift_typing1 (typing Σ)) (fix_context es0) Γ) es ->
 ∥ All2 (fun d d' =>
     PCUICConversionChain.Chain Σ Γ d.(dtype) d'.(dtype)
     × convSpec0 typing Σ (Γ ,,, fix_context ds0)  d.(dbody) d'.(dbody) (lift0 #|fix_context ds0| d.(dtype))
     × Box (d.(rarg) = d'.(rarg))
     × Box (eq_binder_annot d.(dname) d'.(dname))
     × Box (relevance_of_sort d.(dsort) = relevance_of_sort d'.(dsort))) ds es ∥.
Proof.
 assert (context : template_fix_context (map template_erased_definition ds0) ++ trans_local Γ
   = trans_local (Γ ,,, fix_context ds0)).
 { rewrite <- trans_fix_context. unfold trans_local, app_context. symmetry. apply map_app. }
 intros ds es relation. induction relation as [|d e ds es [rargs [ch [names sorts]]] _ ih];
   intros checks typedL bodiesL bodiesR.
 - apply sq. constructor.
 - inversion checks as [|? ? ? ? check checks']; subst.
   inversion typedL as [|? ? onTypeL typedL']; subst.
   inversion bodiesL as [|? ? onBodyL bodiesL']; subst.
   inversion bodiesR as [|? ? onBodyR bodiesR']; subst.
   destruct (ih checks' typedL' bodiesL' bodiesR') as [tail].
   cbn [template_erased_definition TemplateBasicAst.dbody] in check.
   destruct (def_body_typing (sq onBodyL)) as [bodyL].
   destruct (def_body_typing (sq onBodyR)) as [bodyR].
   pose proof (moved := PCUICSafeConversionView.EC.ctx_moves_typing wfΣ moves bodyR).
   rewrite elen in moved.
   pose proof (lifted := PCUICNormalSound.chain_weakening_0 wfΣ hwL ch).
   apply under_conv_true in check. cbn [sound_request] in check.
   destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison
     (check eq_refl (Γ ,,, fix_context ds0) _ _ context eq_refl eq_refl) bodyL moved lifted) as [bodies].
   apply sq. constructor; [|exact tail].
   exact (ch, (bodies, (box rargs, (box names, box sorts)))).
Qed.

Lemma recursive_block_sound Γ ds0 es0
 (execution : under (Untyped.recursive_block (trans_local Γ)
   (map template_erased_definition ds0) (map template_erased_definition es0)) (Some true))
 (wfΓ : wf_local Σ Γ)
 (typedL : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds0)
 (bodiesL : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds0) Γ) ds0)
 (typedR : All (on_def_type (lift_typing1 (typing Σ)) Γ) es0)
 (bodiesR : All (on_def_body (lift_typing1 (typing Σ)) (fix_context es0) Γ) es0) :
 ∥ chain_mfixpoint Σ Γ ds0 es0 ∥.
Proof.
 unfold Untyped.recursive_block in execution.
 match type of execution with context [Nat.eqb ?a ?b] => destruct (Nat.eqb a b) eqn:lengths end;
   [|apply under_ret_inv in execution; discriminate execution].
 apply under_and_then_true in execution as [types bodies].
 apply under_all_pairs_true in types, bodies. apply Forall2_map_inv in types, bodies.
 destruct (block_types Γ ds0 es0 types typedL typedR) as [relation].
 pose proof (hwL := alpha_wf_local_fix_context wfΓ bodiesL).
 pose proof (hwR := alpha_wf_local_fix_context wfΓ bodiesR).
 pose proof (moves := PCUICSafeConversionView.ctx_moves_fix_context_chain wfΣ Γ ds0 es0 hwL hwR
   (All2_impl relation (fun d e r => r.2.1))).
 assert (elen : #|fix_context es0| = #|fix_context ds0|).
 { rewrite !fix_context_length. symmetry. exact (All2_length relation). }
 exact (block_definitions Γ ds0 es0 hwL moves elen ds0 es0 relation bodies typedL bodiesL
   bodiesR).
Qed.

(** The two node shapes. *)
Lemma fix_sound Γ' ds k es l r :
 under (Untyped.neutral_step declarations universes Γ' (Ast.tFix ds k) (Ast.tFix es l)) r ->
 neutral_sound (Σ := Σ) Γ' (Ast.tFix ds k) (Ast.tFix es l) r.
Proof.
 intros execution same Γ t u -> et eu plT plU. subst r.
 symmetry in et, eu.
 destruct (trans_fix_inv _ _ _ plT et) as [ds0 [-> ->]]. destruct (trans_fix_inv _ _ _ plU eu) as [es0 [-> ->]].
 intros A B left right.
 unfold Untyped.neutral_step in execution.
 match type of execution with context [template_partial_shortcut ?a ?b] =>
   destruct (template_partial_shortcut a b) eqn:shortcut end.
 { exact (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.template_stuck_shortcut_conversion
     wfΣ hInj hHeads hNorm hComparison (tFix ds0 k) (tFix es0 l) eq_refl eq_refl shortcut Γ A B left right). }
 cbn beta iota match in execution.
 destruct (Nat.eqb k l) eqn:indices; [|apply under_ret_inv in execution; discriminate execution].
 apply Nat.eqb_eq in indices. subst l.
 destruct (inversion_tFix (wfΣ := wfΣ) left) as [decl [wfΓ [_ [_ [types [bodies _]]]]]].
 destruct (inversion_tFix (wfΣ := wfΣ) right) as [decl' [_ [_ [_ [types' [bodies' _]]]]]].
 pose proof (block := recursive_block_sound Γ ds0 es0 execution wfΓ types bodies types' bodies').
 exact (PCUICSafeConversionView.fix_chain_conversion (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) eq_refl
   (sq left) (sq right) block).
Qed.

Lemma cofix_sound Γ' ds k es l r :
 under (Untyped.neutral_step declarations universes Γ' (Ast.tCoFix ds k) (Ast.tCoFix es l)) r ->
 neutral_sound (Σ := Σ) Γ' (Ast.tCoFix ds k) (Ast.tCoFix es l) r.
Proof.
 intros execution same Γ t u -> et eu plT plU. subst r.
 symmetry in et, eu.
 destruct (trans_cofix_inv _ _ _ plT et) as [ds0 [-> ->]]. destruct (trans_cofix_inv _ _ _ plU eu) as [es0 [-> ->]].
 intros A B left right.
 unfold Untyped.neutral_step in execution.
 match type of execution with context [template_partial_shortcut ?a ?b] =>
   destruct (template_partial_shortcut a b) eqn:shortcut end.
 { exact (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.template_stuck_shortcut_conversion
     wfΣ hInj hHeads hNorm hComparison (tCoFix ds0 k) (tCoFix es0 l) eq_refl eq_refl shortcut Γ A B left right). }
 cbn beta iota match in execution.
 destruct (Nat.eqb k l) eqn:indices; [|apply under_ret_inv in execution; discriminate execution].
 apply Nat.eqb_eq in indices. subst l.
 destruct (inversion_tCoFix (wfΣ := wfΣ) left) as [decl [wfΓ [_ [_ [types [bodies _]]]]]].
 destruct (inversion_tCoFix (wfΣ := wfΣ) right) as [decl' [_ [_ [_ [types' [bodies' _]]]]]].
 pose proof (block := recursive_block_sound Γ ds0 es0 execution wfΓ types bodies types' bodies').
 exact (PCUICSafeConversionView.cofix_chain_conversion (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) eq_refl
   (sq left) (sq right) block).
Qed.
End Fix.
