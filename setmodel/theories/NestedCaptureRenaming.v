(* Distributed under the terms of the MIT license. *)
(** Pruning induces the kernel's partial renaming relation on retained
    variables. This supplies lookup, lifted-type and definition-body transport,
    including existing guard preservation. It is not a total source-context
    renaming or a general typing-strengthening theorem. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
 PCUICRenameDef PCUICGuardSpecification PCUICOnFreeVars PCUICOnFreeVarsConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma capture_down_above mask i k : capture_selected mask i ->
 capture_down mask (S i + k) = S (capture_down mask i) + capture_down (skipn (S i) mask) k.
Proof.
 induction mask as [|b rest IH] in i |- *; destruct i; cbn; try discriminate.
 - destruct b; cbn; [reflexivity|discriminate].
 - destruct b; cbn; intro selected; rw (IH i selected); lia.
Qed.
Lemma capture_context_lookup mask Γ i d : #|mask| = #|Γ| ->
 capture_selected mask i -> nth_error Γ i = Some d ->
 nth_error (capture_context mask Γ) (capture_down mask i) =
 Some (map_decl (capture_term (skipn (S i) mask)) d).
Proof.
 induction mask as [|b rest IH] in Γ,i |- *; destruct Γ as [|a tail]; cbn; try discriminate.
 - intros _ selected. destruct i; discriminate.
 - intros count selected found. destruct i.
   + destruct b; cbn in selected; [|discriminate]. injection found as <-. reflexivity.
   + destruct b; cbn in selected |- *; apply IH; try assumption; lia.
Qed.
Lemma capture_lifted_term mask i t : capture_selected mask i ->
 rename (capture_down mask ∘ rshiftk (S i)) t =
 rename (rshiftk (S (capture_down mask i))) (capture_term (skipn (S i) mask) t).
Proof.
 intro selected. unfold capture_term. rw (rename_compose _ _ t).
 apply rename_ext. intro k. exact (capture_down_above mask i k selected).
Qed.
Theorem capture_partial_renaming mask Γ : capture_dependencies mask Γ ->
 urenaming (capture_selected mask) Γ (capture_context mask Γ) (capture_down mask).
Proof.
 intros dependencies i d selected found.
 exists (map_decl (capture_term (skipn (S i) mask)) d). split.
 - apply capture_context_lookup; [now apply capture_dependencies_length|exact selected|exact found].
 - split; [reflexivity|]. split.
   + apply capture_lifted_term, selected.
   + destruct d as [na body ty s]; destruct body; cbn; [|exact I].
     f_equal. apply capture_lifted_term, selected.
Qed.
Theorem capture_prune_renaming Γ roots protected mask : capture_prune Γ roots protected = Some mask ->
 urenaming (capture_selected mask) Γ (capture_context mask Γ) (capture_down mask).
Proof.
 intro computed. pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid=> [/andP [dependencies _] _]. now apply capture_partial_renaming.
Qed.

Section Guard.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
Theorem capture_prune_guard Γ roots protected mask kind mfix :
 capture_prune Γ roots protected = Some mask -> guard kind Σ Γ mfix ->
 guard kind Σ (capture_context mask Γ) (rename_mfix mfix (capture_down mask)).
Proof.
 intros computed guarded. eapply (guard_rename kind (capture_selected mask) Σ (wfΣ := wfΣ)); [exact (capture_prune_renaming _ _ _ _ computed)|exact guarded].
Qed.
End Guard.

Lemma capture_up_selected mask j : j < capture_count mask -> capture_selected mask (capture_up mask j).
Proof.
 induction mask as [|b rest IH] in j |- *; cbn; [lia|]. destruct b; destruct j; cbn; try (intro; reflexivity); intro bound; apply IH; lia.
Qed.
Lemma capture_down_up mask j : j < capture_count mask -> capture_down mask (capture_up mask j) = j.
Proof.
 induction mask as [|b rest IH] in j |- *; cbn; [lia|]. destruct b; destruct j; cbn; intro bound; try reflexivity; rw IH; lia.
Qed.
Lemma capture_selected_bound mask i : capture_selected mask i -> i < #|mask|.
Proof. induction mask as [|b rest IH] in i |- *; destruct i; cbn; try discriminate; intro h; [lia|specialize (IH i h); lia]. Qed.
Lemma capture_selected_above mask i k :
 capture_selected mask (S i + k) = capture_selected (skipn (S i) mask) k.
Proof.
 unfold capture_selected. induction mask as [|b rest IH] in i |- *; destruct i; cbn; auto.
 all: try apply IH; destruct k; reflexivity.
Qed.
Lemma capture_dependency_lookup mask Γ i d : capture_dependencies mask Γ ->
 capture_selected mask i -> nth_error Γ i = Some d ->
 on_free_vars_decl (capture_selected (skipn (S i) mask)) d.
Proof.
 induction mask as [|b rest IH] in Γ,i |- *; destruct Γ as [|a tail]; cbn [capture_dependencies]; try discriminate.
 - intros _ selected. destruct i; discriminate.
 - move/andP=> [deps hd]. intros selected found. destruct i.
   + destruct b; cbn in selected; [|discriminate]. injection found as <-. exact hd.
   + destruct b; cbn in selected |- *; eapply IH; eassumption.
Qed.
Lemma capture_lifted_restore mask i t : capture_selected mask i ->
 on_free_vars (capture_selected (skipn (S i) mask)) t ->
 rename (capture_up mask ∘ rshiftk (S (capture_down mask i))) (capture_term (skipn (S i) mask) t) =
 rename (rshiftk (S i)) t.
Proof.
 intros selected supported. rw -(rename_compose _ _ (capture_term (skipn (S i) mask) t)).
 rw -(capture_lifted_term mask i t selected).
 rw -(rename_compose _ _ t).
 change (rename (capture_up mask) (capture_term mask (rename (rshiftk (S i)) t)) = rename (rshiftk (S i)) t).
 apply capture_term_restore. rw on_free_vars_rename.
 eapply on_free_vars_impl; [|exact supported]. intros k hk.
 change (capture_selected mask (S i + k)). now rw capture_selected_above.
Qed.
Theorem capture_embedding_renaming mask Γ : capture_dependencies mask Γ ->
 renaming_closed (capture_context mask Γ) Γ (capture_up mask).
Proof.
 intros dependencies j copied closed found.
 pose proof (capture_context_length _ _ (capture_dependencies_length _ _ dependencies)) as size.
 assert (bound : j < capture_count mask) by (rw -size; now apply nth_error_Some_length in found).
 pose proof (capture_up_selected mask j bound) as selected.
 pose proof (capture_down_up mask j bound) as inverse.
 assert (old_bound : capture_up mask j < #|Γ|).
 { rw -(capture_dependencies_length _ _ dependencies). now apply capture_selected_bound. }
 destruct (nth_error Γ (capture_up mask j)) as [d|] eqn:old.
 2: { apply nth_error_None in old. lia. }
 pose proof (capture_context_lookup mask Γ _ d (capture_dependencies_length _ _ dependencies) selected old) as lookup.
 rw inverse found in lookup. injection lookup as ->.
 exists d. split; [reflexivity|]. split; [reflexivity|]. split.
 - pose proof (capture_dependency_lookup mask Γ _ d dependencies selected old) as support.
   destruct d as [na body ty s]; destruct body; cbn in support |- *;
   [move/andP: support=> [_ support]|];
   pose proof (capture_lifted_restore mask (capture_up mask j) ty selected support) as equation;
   now rw inverse in equation.
 - pose proof (capture_dependency_lookup mask Γ _ d dependencies selected old) as support.
   destruct d as [na body ty s]; destruct body; cbn in support |- *; [|exact I].
   move/andP: support=> [support _]. f_equal.
   pose proof (capture_lifted_restore mask (capture_up mask j) t selected support) as equation.
   now rw inverse in equation.
Qed.
