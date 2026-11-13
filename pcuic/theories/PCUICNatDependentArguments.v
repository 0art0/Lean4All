(* Distributed under the terms of the MIT license. *)
(** Retyping dependent arithmetic arguments after a certified data conversion.
    The argument itself, including any SProp proof, is left unchanged. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSubstCongr
 PCUICAnnotatedCumulTyping PCUICWeakeningTyp PCUICClosedTyp PCUICSubslet.

Section Arguments.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).

(** In particular, a proof mapper whose domain mentions a Boolean computation
    can be passed unchanged when that computation is converted to true/false.
    Only its assigned type is transported; its body is never inspected. *)
Lemma arithmetic_dependent_argument Γ Ξ ss ss' na s A argument :
 wf_local Σ Γ ->
 typing Σ Ξ A (tSort s) ->
 conv_subslet (Σ := Σ) Γ ss ss' Ξ ->
 typing Σ Γ argument (subst0 ss A) ->
 conv_subslet (Σ := Σ) Γ (argument :: ss) (argument :: ss')
   (Ξ ,, vass na s A).
Proof.
 intros local sorted related typed.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local sorted) as sorted_here.
 pose proof (typing_subst_congr_list (wfΣ := wfΣ) local related sorted_here) as domains.
 cbn in domains.
 pose proof (conv_typing wfΣ _ _ _ _ domains).2 as target_sorted.
 apply conv_subslet_ass; [exact related|exact typed| |now apply conv_Refl].
 exact (type_Conv Σ Γ argument _ _ s typed target_sorted domains).
Qed.

(** A finite open equation and data-argument congruence compose into the
    instantiated equation. Registration must supply the actual open equation,
    obtained from the reference checker, rather than a mathematical axiom. *)
Lemma arithmetic_dependent_equation Γ Ξ ss ss' lhs rhs T :
 wf_local Σ Γ ->
 conv_subslet (Σ := Σ) Γ ss ss' Ξ ->
 convSpec0 typing Σ Ξ lhs rhs T ->
 subst0 ss T = subst0 ss' T ->
 convSpec0 typing Σ Γ (subst0 ss lhs) (subst0 ss' rhs) (subst0 ss T).
Proof.
 intros local related equation types.
 pose proof (conv_typing wfΣ _ _ _ _ equation).1 as left_typed.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local left_typed) as left_here.
 pose proof (typing_subst_congr_list (wfΣ := wfΣ) local related left_here) as arguments.
 pose proof (typing_wf_local left_typed) as source_local.
 pose proof (subject_closed (wfΣ := wfΣ) left_typed) as closed_left.
 pose proof (conv_typing wfΣ _ _ _ _ equation).2 as right_typed.
 pose proof (subject_closed (wfΣ := wfΣ) right_typed) as closed_right.
 pose proof (type_closed (wfΣ := wfΣ) left_typed) as closed_type.
 pose proof (convSpec0_weaken_ctx (wfΣ := wfΣ) local source_local
   closed_left closed_right closed_type equation) as equation_here.
 pose proof (conv_subslet_subst_conv (wfΣ := wfΣ) local
   (typing_wf_local left_here) (conv_subslet_right related) equation_here) as instantiated.
 rewrite <- types in instantiated.
 eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact arguments|exact instantiated].
Qed.
Lemma arithmetic_dependent_argument_sort Γ Ξ ss ss' na declared_sort actual_sort A argument :
 wf_local Σ Γ ->
 typing Σ Ξ A (tSort actual_sort) ->
 conv_subslet (Σ := Σ) Γ ss ss' Ξ ->
 typing Σ Γ argument (subst0 ss A) ->
 conv_subslet (Σ := Σ) Γ (argument :: ss) (argument :: ss')
   (Ξ ,, vass na declared_sort A).
Proof.
 intros local sorted related typed.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local sorted) as sorted_here.
 pose proof (typing_subst_congr_list (wfΣ := wfΣ) local related sorted_here) as domains.
 pose proof (conv_typing wfΣ _ _ _ _ domains).2 as target_sorted.
 apply conv_subslet_ass;[exact related|exact typed| |now apply conv_Refl].
 exact (type_Conv Σ Γ argument _ _ actual_sort typed target_sorted domains).
Qed.

End Arguments.
