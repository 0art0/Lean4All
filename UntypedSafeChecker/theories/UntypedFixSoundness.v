(* Distributed under the terms of the MIT license. *)
(** Fixpoints and cofixpoints in the one-context checker: the two blocks are
    compared definition by definition, the types in the ambient context and
    the bodies under the LEFT block's context. The specification's congruence
    rules ([cumul_Fix], [cumul_CoFix]) take each side's own typing data from
    its inversion; the right bodies are read in the left context by context
    conversion ([def_body_moved]). *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedCumulTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Syntax Require Import PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionFoundations TemplateConversionSimulations TemplateConversionSplitNeutrals
  PCUICConversionCongruence PartialFixpoint PartialFixpointGraph.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionFoundations.TemplateConversionContexts.
Set Default Goal Selector "!".

Lemma trans_fix_inv t ds k : trans t = Ast.tFix ds k ->
 ∑ ds0, (t = tFix ds0 k) × (ds = map template_erased_definition ds0).
Proof.
 destruct t; cbn; try discriminate.
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - intros [= <- <-]. exists mfix. split; reflexivity.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma trans_cofix_inv t ds k : trans t = Ast.tCoFix ds k ->
 ∑ ds0, (t = tCoFix ds0 k) × (ds = map template_erased_definition ds0).
Proof.
 destruct t; cbn; try discriminate.
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - intros [= <- <-]. exists mfix. split; reflexivity.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Section Fix.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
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
     × (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
     × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
     × eq_binder_annot d.(dname) d'.(dname)
     × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds es ∥.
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
   destruct (check eq_refl Γ _ _ eq_refl eq_refl eq_refl _ _ typeL typeR (inr (_; _; (eq_refl, eq_refl)))) as [conv].
   pose proof (common := (cumul_typing wfΣ _ _ _ _ _ conv).2).
   apply sq. constructor; [|exact tail].
   exact (rargs, (conv, (common, (names, sort_of_type_unique wfΣ hNorm hInj common typeR)))).
Qed.

(** The definitions, bodies compared under the left block. *)
Lemma block_definitions Γ ds0 es0
 (hwL : wf_local Σ (Γ ,,, fix_context ds0))
 (ccfix : cumul_ctx Σ (Γ ,,, fix_context ds0) (Γ ,,, fix_context es0))
 (elen : #|fix_context es0| = #|fix_context ds0|) : forall ds es,
 All2 (fun d d' =>
     d.(rarg) = d'.(rarg)
     × (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
     × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
     × eq_binder_annot d.(dname) d'.(dname)
     × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds es ->
 Forall2 (fun d e => under (Untyped.conv (template_fix_context (map template_erased_definition ds0) ++ trans_local Γ)
   (template_erased_definition d).(TemplateBasicAst.dbody) (template_erased_definition e).(TemplateBasicAst.dbody))
   (Some true)) ds es ->
 All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
 All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds0) Γ) ds ->
 All (on_def_body (lift_typing1 (typing Σ)) (fix_context es0) Γ) es ->
 ∥ All2 (fun d d' =>
     cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))
     × cumulSpec0 typing Σ (Γ ,,, fix_context ds0) Conv d.(dbody) d'.(dbody) (lift0 #|fix_context ds0| d.(dtype))
     × Box (d.(rarg) = d'.(rarg))
     × Box (eq_binder_annot d.(dname) d'.(dname))
     × Box (compare_sort Σ Conv d.(dsort) d'.(dsort))) ds es ∥.
Proof.
 assert (context : template_fix_context (map template_erased_definition ds0) ++ trans_local Γ
   = trans_local (Γ ,,, fix_context ds0)).
 { rewrite <- trans_fix_context. unfold trans_local, app_context. symmetry. apply map_app. }
 intros ds es relation. induction relation as [|d e ds es [rargs [conv [common [names sorts]]]] _ ih];
   intros checks typedL bodiesL bodiesR.
 - apply sq. constructor.
 - inversion checks as [|? ? ? ? check checks']; subst.
   inversion typedL as [|? ? onTypeL typedL']; subst.
   inversion bodiesL as [|? ? onBodyL bodiesL']; subst.
   inversion bodiesR as [|? ? onBodyR bodiesR']; subst.
   destruct (ih checks' typedL' bodiesL' bodiesR') as [tail].
   cbn [template_erased_definition TemplateBasicAst.dbody] in check.
   pose proof (typeL := def_type_typing (sq onTypeL)).
   pose proof (bodyL := def_body_typing (sq onBodyL)).
   pose proof (bodyR := def_body_typing (sq onBodyR)).
   destruct (def_body_moved (sq wfΣ) (sq (rargs, (names, sorts))) (sq ccfix) (sq hwL) elen typeL bodyL (sq conv) bodyR)
     as [moved].
   destruct (def_lifted_sorting (sq wfΣ) bodyL typeL) as [sorted].
   destruct bodyL as [bodyL].
   apply under_conv_true in check. cbn [sound_request] in check.
   destruct (check eq_refl (Γ ,,, fix_context ds0) _ _ context eq_refl eq_refl _ _ bodyL moved
     (inl (d.(dsort); cumul_Refl typing Σ _ Conv _ _ sorted))) as [bodies].
   apply sq. constructor; [|exact tail].
   exact (conv, (bodies, (box rargs, (box names, box sorts)))).
Qed.

Lemma recursive_block_sound Γ ds0 es0
 (execution : under (Untyped.recursive_block (trans_local Γ)
   (map template_erased_definition ds0) (map template_erased_definition es0)) (Some true))
 (wfΓ : wf_local Σ Γ)
 (typedL : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds0)
 (bodiesL : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds0) Γ) ds0)
 (typedR : All (on_def_type (lift_typing1 (typing Σ)) Γ) es0)
 (bodiesR : All (on_def_body (lift_typing1 (typing Σ)) (fix_context es0) Γ) es0) :
 ∥ cumul_mfixpoint (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) (compare_sort Σ Conv) Γ ds0 es0 ∥.
Proof.
 unfold Untyped.recursive_block in execution.
 match type of execution with context [Nat.eqb ?a ?b] => destruct (Nat.eqb a b) eqn:lengths end;
   [|apply under_ret_inv in execution; discriminate execution].
 apply under_and_then_true in execution as [types bodies].
 apply under_all_pairs_true in types, bodies. apply Forall2_map_inv in types, bodies.
 destruct (block_types Γ ds0 es0 types typedL typedR) as [relation].
 pose proof (hwL := alpha_wf_local_fix_context wfΓ bodiesL).
 destruct (recursive_contexts_conv (sq wfΣ) (sq hwL)
   (sq (All2_impl relation (fun d e r => r.2)))) as [contexts].
 assert (elen : #|fix_context es0| = #|fix_context ds0|).
 { rewrite !fix_context_length. symmetry. exact (All2_length relation). }
 exact (block_definitions Γ ds0 es0 hwL (conv_ctx_cumul_ctx contexts) elen ds0 es0 relation bodies typedL bodiesL
   bodiesR).
Qed.

(** The two node shapes. *)
Lemma fix_sound Γ' ds k es l r :
 under (Untyped.neutral_step declarations universes Γ' (Ast.tFix ds k) (Ast.tFix es l)) r ->
 neutral_sound (Σ := Σ) Γ' (Ast.tFix ds k) (Ast.tFix es l) r.
Proof.
 intros execution same Γ t u -> et eu A B left right. subst r.
 symmetry in et, eu.
 destruct (trans_fix_inv _ _ _ et) as [ds0 [-> ->]]. destruct (trans_fix_inv _ _ _ eu) as [es0 [-> ->]].
 unfold Untyped.neutral_step in execution.
 match type of execution with context [template_partial_shortcut ?a ?b] =>
   destruct (template_partial_shortcut a b) eqn:shortcut end.
 { exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.template_partial_shortcut_sound
     wfΣ hInj hNorm (tFix ds0 k) (tFix es0 l) Γ shortcut A B left right). }
 cbn beta iota match in execution.
 destruct (Nat.eqb k l) eqn:indices; [|apply under_ret_inv in execution; discriminate execution].
 apply Nat.eqb_eq in indices. subst l.
 destruct (inversion_tFix (wfΣ := wfΣ) left) as [decl [wfΓ [guard [nth [types [bodies [wff obs]]]]]]].
 destruct (inversion_tFix (wfΣ := wfΣ) right) as [decl' [_ [guard' [_ [types' [bodies' [wff' obs']]]]]]].
 destruct (recursive_block_sound Γ ds0 es0 execution wfΓ types bodies types' bodies') as [defs].
 apply sq. refine (conversion_retype wfΣ _ left).
 eapply cumul_Fix; [exact nth|exact wfΓ|exact guard|exact guard'|exact types|exact bodies
   |exact types'|exact bodies'|exact wff|exact wff'|exact defs|exact obs|exact obs'].
Qed.

Lemma cofix_sound Γ' ds k es l r :
 under (Untyped.neutral_step declarations universes Γ' (Ast.tCoFix ds k) (Ast.tCoFix es l)) r ->
 neutral_sound (Σ := Σ) Γ' (Ast.tCoFix ds k) (Ast.tCoFix es l) r.
Proof.
 intros execution same Γ t u -> et eu A B left right. subst r.
 symmetry in et, eu.
 destruct (trans_cofix_inv _ _ _ et) as [ds0 [-> ->]]. destruct (trans_cofix_inv _ _ _ eu) as [es0 [-> ->]].
 unfold Untyped.neutral_step in execution.
 match type of execution with context [template_partial_shortcut ?a ?b] =>
   destruct (template_partial_shortcut a b) eqn:shortcut end.
 { exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.template_partial_shortcut_sound
     wfΣ hInj hNorm (tCoFix ds0 k) (tCoFix es0 l) Γ shortcut A B left right). }
 cbn beta iota match in execution.
 destruct (Nat.eqb k l) eqn:indices; [|apply under_ret_inv in execution; discriminate execution].
 apply Nat.eqb_eq in indices. subst l.
 destruct (inversion_tCoFix (wfΣ := wfΣ) left) as [decl [wfΓ [guard [nth [types [bodies wff]]]]]].
 destruct (inversion_tCoFix (wfΣ := wfΣ) right) as [decl' [_ [guard' [_ [types' [bodies' wff']]]]]].
 destruct (recursive_block_sound Γ ds0 es0 execution wfΓ types bodies types' bodies') as [defs].
 apply sq. refine (conversion_retype wfΣ _ left).
 eapply cumul_CoFix; [exact nth|exact wfΓ|exact guard|exact guard'|exact types|exact bodies
   |exact types'|exact bodies'|exact wff|exact wff'|exact defs].
Qed.
End Fix.
