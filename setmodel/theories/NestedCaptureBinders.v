(* Distributed under the terms of the MIT license. *)
(** Reify scoped, nonrecursive captures as declaration-assembly binders.
    Typing is deliberately not inferred from syntactic scope. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICClosed.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations
 NestedCapturePruning NestedCaptureNonrecursive.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition nested_context_binder d :=
 {| nb_name := d.(decl_name); nb_sort := d.(decl_sort); nb_type := d.(decl_type) |}.
Definition nested_context_binders Γ := map nested_context_binder (List.rev Γ).
Lemma nested_context_binder_decl d : d.(decl_body) = None ->
 nested_binder_decl (nested_context_binder d) = d.
Proof. destruct d as [na [b|] A s]; cbn; [discriminate|reflexivity]. Qed.
Lemma nested_context_binders_context Γ : All (fun d => d.(decl_body) = None) Γ ->
 nested_binders_context (nested_context_binders Γ) = Γ.
Proof.
 intro assumptions. unfold nested_binders_context, nested_context_binders.
 rw map_map -map_rev List.rev_involutive.
 induction assumptions as [|d Γ head tail IH]; [reflexivity|].
 change (nested_binder_decl (nested_context_binder d) ::
   map (fun x => nested_binder_decl (nested_context_binder x)) Γ = d :: Γ).
 f_equal; [now apply nested_context_binder_decl|exact IH].
Qed.
Lemma nested_binders_valid_app source target Γ bs bs' :
 nested_binders_valid source target Γ bs ->
 nested_binders_valid source target (nested_binders_context bs ++ Γ) bs' ->
 nested_binders_valid source target Γ (bs ++ bs').
Proof.
 intros valid. induction valid as [Γ|Γ b bs head tail IH]; cbn [app]; intro rest; [exact rest|].
 constructor; [exact head|]. apply IH.
 unfold nested_binders_context in rest. cbn [map List.rev] in rest.
 rw -app_assoc in rest. exact rest.
Qed.
Theorem nested_context_binders_valid source target Γ :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ ->
 All (fun d => capture_block_free source d) Γ ->
 All (fun d => capture_block_free target d) Γ ->
 nested_binders_valid source target [] (nested_context_binders Γ).
Proof.
 induction Γ as [|d Γ IH]; intros assumptions scoped source_free target_free; [constructor|].
 inversion assumptions as [|? ? body_none tail_assumptions]; subst.
 inversion source_free as [|? ? head_source tail_source]; subst.
 inversion target_free as [|? ? head_target tail_target]; subst.
 rw closedn_ctx_cons in scoped. move/andP: scoped=> [tail_scoped head_scoped].
 unfold nested_context_binders. cbn [List.rev]. rw map_app.
 apply nested_binders_valid_app.
 - apply IH; assumption.
 - rw (nested_context_binders_context Γ tail_assumptions) app_nil_r.
   constructor; [|constructor].
   unfold nested_retained, no_block_occ, capture_block_free in *.
   cbn [nested_context_binder nb_type] in *.
   unfold closed_decl in head_scoped. rw body_none in head_scoped, head_source, head_target.
   cbn in head_scoped, head_source, head_target.
   rw andb_true_r in head_source. rw andb_true_r in head_target.
   apply/andP; split; [apply/andP; split|]; assumption.
Qed.
Lemma capture_context_assumptions_only mask Γ : All (fun d => d.(decl_body) = None) Γ ->
 All (fun d => d.(decl_body) = None) (capture_context mask Γ).
Proof.
 induction Γ as [|d Γ IH] in mask |- *; destruct mask as [|b mask]; cbn; intro assumptions;
 try constructor.
 inversion assumptions as [|? ? body_none tail]; subst.
 destruct b; cbn; [constructor; [cbn; now rw body_none|]|]; now apply IH.
Qed.
Lemma capture_context_block_free_all kn mask Γ : All (fun d => capture_block_free kn d) Γ ->
 All (fun d => capture_block_free kn d) (capture_context mask Γ).
Proof.
 induction Γ as [|d Γ IH] in mask |- *; destruct mask as [|b mask]; cbn; intro free;
 try constructor.
 inversion free as [|? ? head tail]; subst.
 destruct b; cbn; [constructor; [now apply capture_block_free_rename|]|]; now apply IH.
Qed.
Definition nested_capture_binders mask Γ := nested_context_binders (capture_context mask Γ).
Theorem nested_capture_binders_checked source target Γ roots protected mask :
 capture_prune Γ roots protected = Some mask ->
 All (fun d => d.(decl_body) = None) Γ ->
 All (fun d => capture_block_free source d) (capture_context mask Γ) ->
 All (fun d => capture_block_free target d) Γ ->
 (nested_binders_context (nested_capture_binders mask Γ) = capture_context mask Γ) *
 nested_binders_valid source target [] (nested_capture_binders mask Γ).
Proof.
 intros computed assumptions source_free target_free.
 pose proof (capture_context_assumptions_only mask Γ assumptions) as captured_assumptions.
 split; [now apply nested_context_binders_context|].
 apply nested_context_binders_valid; [exact captured_assumptions| |exact source_free|].
 - pose proof (capture_prune_valid _ _ _ _ computed) as valid.
   unfold capture_check in valid. move/andP: valid=> [dependencies _]. move/andP: dependencies=> [deps _].
   now apply capture_context_scoped.
 - now apply capture_context_block_free_all.
Qed.
