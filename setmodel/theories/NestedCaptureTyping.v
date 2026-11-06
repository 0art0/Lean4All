(* Distributed under the terms of the MIT license. *)
(** The pruned context embeds back into its source by a total renaming. Thus
    checking compressed terms/conversions can be validated in the original
    context. The forward direction below handles variables and local unfolding;
    full typing strengthening and well-formedness of the compressed context
    are not established here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
 PCUICRenameDef PCUICRenameConv PCUICRenameTyp PCUICOnFreeVars PCUICClosedTyp
 PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureRenaming.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma capture_prune_support Γ roots protected mask t :
 capture_prune Γ roots protected = Some mask -> In t roots -> on_free_vars (capture_selected mask) t.
Proof.
 intros computed member. pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [_ supported] _].
 now apply forallb_forall with (x := t) in supported.
Qed.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
Theorem capture_typing_restore mask Γ t A :
 capture_dependencies mask Γ -> wf_local Σ Γ ->
 on_free_vars (capture_selected mask) t -> on_free_vars (capture_selected mask) A ->
 typing Σ (capture_context mask Γ) (capture_term mask t) (capture_term mask A) -> typing Σ Γ t A.
Proof.
 intros dependencies context_ok term_ok type_ok typed.
 pose proof (typing_rename (wfΣ := wfΣ) context_ok (capture_embedding_renaming _ _ dependencies) typed) as restored.
 now rw (capture_term_restore _ _ term_ok) (capture_term_restore _ _ type_ok) in restored.
Qed.
Theorem capture_conversion_restore mask Γ pb t u A :
 capture_dependencies mask Γ -> wf_local Σ Γ ->
 on_free_vars (capture_selected mask) t -> on_free_vars (capture_selected mask) u ->
 on_free_vars (capture_selected mask) A ->
 cumulSpec0 typing Σ (capture_context mask Γ) pb (capture_term mask t) (capture_term mask u) (capture_term mask A) ->
 cumulSpec0 typing Σ Γ pb t u A.
Proof.
 intros dependencies context_ok left_ok right_ok type_ok compared.
 assert (renamed : renaming (shiftnP #|capture_context mask Γ| xpred0) Σ
    (capture_context mask Γ) Γ (capture_up mask)).
 { split; [exact context_ok|].
   eapply urenaming_impl; [|exact (capture_embedding_renaming _ _ dependencies)].
   intro i. rw /shiftnP /closedP /xpred0 /xpredT. destruct (i <? #|capture_context mask Γ|); cbn; auto. }
 assert (scoped : is_closed_context (capture_context mask Γ)).
 { rw -is_closed_ctx_closed. now apply capture_context_scoped. }
 pose proof (cumulSpec0_rename (wfΣ := wfΣ) renamed scoped compared) as restored.
 now rw (capture_term_restore _ _ left_ok) (capture_term_restore _ _ right_ok)
   (capture_term_restore _ _ type_ok) in restored.
Qed.
Theorem capture_prune_typing_restore Γ roots protected mask t A :
 capture_prune Γ roots protected = Some mask -> wf_local Σ Γ -> In t roots -> In A roots ->
 typing Σ (capture_context mask Γ) (capture_term mask t) (capture_term mask A) -> typing Σ Γ t A.
Proof.
 intros computed context_ok term_member type_member typed.
 pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [dependencies _] _].
 eapply capture_typing_restore; [exact dependencies|exact context_ok| | |exact typed];
 eapply capture_prune_support; eassumption.
Qed.

Theorem capture_variable_typed mask Γ i d :
 capture_dependencies mask Γ -> capture_selected mask i -> nth_error Γ i = Some d ->
 wf_local Σ (capture_context mask Γ) ->
 typing Σ (capture_context mask Γ) (capture_term mask (tRel i))
   (capture_term mask (lift0 (S i) d.(decl_type))).
Proof.
 intros dependencies selected found context_ok.
 unfold capture_term. rw (lift0_rename _ _) (rename_compose _ _ _).
 rw (capture_lifted_term _ _ _ selected) -(lift0_rename _ _).
 cbn [rename]. eapply type_Rel with (decl := map_decl (capture_term (skipn (S i) mask)) d); [exact context_ok|].
 exact (capture_context_lookup mask Γ i d (capture_dependencies_length _ _ dependencies) selected found).
Qed.
Theorem capture_local_unfolding mask Γ i d body pb :
 capture_dependencies mask Γ -> capture_selected mask i -> nth_error Γ i = Some d -> d.(decl_body) = Some body ->
 wf_local Σ (capture_context mask Γ) ->
 cumulSpec0 typing Σ (capture_context mask Γ) pb
   (capture_term mask (tRel i)) (capture_term mask (lift0 (S i) body))
   (capture_term mask (lift0 (S i) d.(decl_type))).
Proof.
 intros dependencies selected found defined context_ok.
 unfold capture_term. rw !(lift0_rename _ _) !(rename_compose _ _ _).
 rw !(capture_lifted_term _ _ _ selected) -!(lift0_rename _ _).
 cbn [rename]. eapply cumul_rel with (decl := map_decl (capture_term (skipn (S i) mask)) d); [exact context_ok| |].
 - exact (capture_context_lookup mask Γ i d (capture_dependencies_length _ _ dependencies) selected found).
 - cbn. now rw defined.
Qed.
End Typing.
