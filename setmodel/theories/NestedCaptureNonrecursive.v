(* Distributed under the terms of the MIT license. *)
(** Nonrecursive capture certificates and an exact obstruction for dependency-
    preserving pruning. This does not restrict production positivity checking. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureMinimality.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma capture_rename_block_free kn t : forall f,
 no_ind_occ kn t -> no_ind_occ kn (rename f t).
Proof.
 induction t using term_forall_list_ind; intros f h; cbn in *; rtoProp;
   unfold test_def in *; rw ?forallb_map.
 all: solve [repeat split; eauto; solve_all].
Qed.
Definition capture_block_free kn (d : context_decl) :=
 no_ind_occ kn d.(decl_type) && option_default (no_ind_occ kn) d.(decl_body) true.
Lemma capture_block_free_rename kn f d :
 capture_block_free kn d -> capture_block_free kn (map_decl (rename f) d).
Proof.
 destruct d as [na [b|] A s]; cbn; unfold capture_block_free; cbn.
 - move/andP=> [type_free body_free]. apply/andP; split; now apply capture_rename_block_free.
 - move/andP=> [type_free _]. rw andb_true_r. now apply capture_rename_block_free.
Qed.
Lemma capture_context_block_free kn mask Γ :
 capture_only (capture_block_free kn) mask Γ ->
 All (fun d => capture_block_free kn d) (capture_context mask Γ).
Proof.
 induction Γ as [|d Γ IH] in mask |- *; destruct mask as [|b mask]; cbn; try discriminate;
 [intro; constructor|].
 move/andP=> [tail head]. destruct b; cbn.
 - constructor; [now apply capture_block_free_rename|now apply IH].
 - now apply IH.
Qed.
Theorem capture_prune_nonrecursive kn Γ roots protected mask other :
 capture_prune Γ roots protected = Some mask -> capture_check Γ roots protected other ->
 capture_only (capture_block_free kn) other Γ ->
 All (fun d => capture_block_free kn d) (capture_context mask Γ).
Proof.
 intros computed valid permitted. apply capture_context_block_free.
 eapply capture_prune_only; eassumption.
Qed.

(** Success produces a genuinely block-free compressed context; failure proves
    that no valid capture mask can retain only block-free source declarations. *)
Definition capture_prune_nonrecursive_decision kn Γ roots protected mask
 (computed : capture_prune Γ roots protected = Some mask) :
 (All (fun d => capture_block_free kn d) (capture_context mask Γ)) +
 (forall other, capture_check Γ roots protected other ->
   capture_only (capture_block_free kn) other Γ = false).
Proof.
 destruct (capture_only (capture_block_free kn) mask Γ) eqn:permitted.
 - left. now apply capture_context_block_free.
 - right. eapply capture_prune_only_obstruction; eassumption.
Defined.
