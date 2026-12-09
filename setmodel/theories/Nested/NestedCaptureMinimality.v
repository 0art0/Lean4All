(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICOnFreeVars.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Nested.NestedCapturePruning Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Require Stdlib.micromega.Lia MetaRocq.PCUIC.PCUICSigmaCalculus.

(* ---- run 212: merged from NestedCaptureSupport.v ---- *)
Module NestedCaptureSupport.
(** Support can be intersected while retaining all annotated PCUIC syntax. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICOnFreeVars.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".

Lemma capture_shift_merge (p q r : nat -> bool) : (forall i, p i -> q i -> r i) ->
 forall n i, shiftnP n p i -> shiftnP n q i -> shiftnP n r i.
Proof.
 intros merge n i. unfold shiftnP. destruct (i <? n); cbn; auto.
Qed.
Lemma capture_support_merge t : forall (p q r : nat -> bool),
 (forall i, p i -> q i -> r i) ->
 on_free_vars p t -> on_free_vars q t -> on_free_vars r t.
Proof.
 induction t using term_forall_list_ind; simpl => //; solve_all.
 all: try (unfold test_def in *; rtoProp; now eauto using capture_shift_merge with all).
 all: (destruct a as [hd [hc ha]];
   first [now eapply hd; eauto | now eapply hc; eauto using capture_shift_merge | now eapply ha; eauto]).
Qed.

Definition capture_outside k n i := (i <? k) || (k+n <=? i).
Lemma capture_outside_shift p m k n i :
 shiftnP m p i -> capture_outside (m+k) n i ->
 shiftnP m (fun j => p j && capture_outside k n j) i.
Proof.
 unfold shiftnP, capture_outside.
 destruct (i <? m) eqn:local; cbn; [reflexivity|].
 move=> supported /orP [before|after]; rw supported /=; apply/orP.
 - left. apply Nat.ltb_lt. apply Nat.ltb_lt in before. apply Nat.ltb_ge in local. lia.
 - right. apply Nat.leb_le. apply Nat.leb_le in after. lia.
Qed.
Lemma capture_avoid_shift p m k n t :
 on_free_vars (fun i => shiftnP m p i && capture_outside (m+k) n i) t ->
 on_free_vars (shiftnP m (fun i => p i && capture_outside k n i)) t.
Proof.
 apply on_free_vars_impl. move=> i /andP [supported outside].
 now apply capture_outside_shift.
Qed.
Lemma capture_support_avoid t : forall p k n,
 on_free_vars p t -> noccur_between k n t ->
 on_free_vars (fun i => p i && capture_outside k n i) t.
Proof.
 induction t using term_forall_list_ind; simpl => //;
   unfold test_predicate_k, test_branch_k in *; solve_all.
 all: try (unfold test_def in *; rtoProp; now eauto using capture_avoid_shift with all).
 all: (destruct a as [hd [hc ha]];
   first [now eapply hd; eauto | now eapply hc; eauto using capture_avoid_shift | now eapply ha; eauto]).
Qed.
End NestedCaptureSupport.

(* ---- run 212: host file NestedCaptureMinimality.v ---- *)
(** The newest-first pruning pass computes the least valid capture mask. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnFreeVars.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning.
Import NestedCaptureMinimality.NestedCaptureSupport.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma capture_clear_zero b mask : capture_clear 0 (b::mask) = false::mask.
Proof. unfold capture_clear. rw mapi_cons. cbn. now rw mapi_cst_map map_id. Qed.
Lemma capture_clear_succ i b mask : capture_clear (S i) (b::mask) = b::capture_clear i mask.
Proof. unfold capture_clear. now rw mapi_cons. Qed.
Lemma capture_selected_clear mask i j :
 capture_selected (capture_clear i mask) j = if Nat.eqb j i then false else capture_selected mask j.
Proof.
 induction mask as [|b mask IH] in i,j |- *.
 - destruct j; cbn [capture_selected capture_clear mapi mapi_rec]; destruct (Nat.eqb _ _); reflexivity.
 -
 destruct i,j; rw ?capture_clear_zero ?capture_clear_succ; cbn; auto.
 exact (IH i j).
Qed.
Lemma capture_support_clear mask other i t :
 capture_selected other i = false ->
 on_free_vars (capture_selected mask) t -> on_free_vars (capture_selected other) t ->
 on_free_vars (capture_selected (capture_clear i mask)) t.
Proof.
 intros absent current alternative. eapply capture_support_merge; [|exact current|exact alternative].
 intros j selected allowed. rw capture_selected_clear.
 destruct (Nat.eqb_spec j i); [subst; congruence|exact selected].
Qed.
Lemma capture_decl_support_clear mask other i d :
 capture_selected other i = false ->
 on_free_vars_decl (capture_selected mask) d -> on_free_vars_decl (capture_selected other) d ->
 on_free_vars_decl (capture_selected (capture_clear i mask)) d.
Proof.
 destruct d as [na [body|] ty s]; cbn [on_free_vars_decl test_decl];
 [move=> absent /andP [hb ht] /andP [ob ot]; apply/andP; split|intros absent ht ot];
 eapply capture_support_clear; eassumption.
Qed.

Lemma capture_dependencies_clear Γ mask other i :
 capture_dependencies mask Γ -> capture_dependencies other Γ ->
 (forall j, j < i -> capture_selected mask j -> capture_selected other j) ->
 capture_selected other i = false -> capture_dependencies (capture_clear i mask) Γ.
Proof.
 induction Γ as [|d Γ IH] in mask,other,i |- *;
 destruct mask as [|b mask],other as [|c other]; cbn [capture_dependencies]; try discriminate.
 - intros. reflexivity.
 - move=> /andP [deps field] /andP [alternative otherfield] earlier absent.
   destruct i.
   + rw capture_clear_zero. cbn [capture_dependencies]. now rw deps andb_true_r.
   + rw capture_clear_succ. cbn [capture_dependencies]. apply/andP; split.
     * eapply IH; try eassumption. intros j bound selected.
       exact (earlier (S j) ltac:(lia) selected).
     * destruct b; [|reflexivity].
       assert (kept : c = true) by (exact (earlier 0 ltac:(lia) eq_refl)).
       subst c. eapply capture_decl_support_clear; eassumption.
Qed.

Lemma capture_check_clear Γ roots protected mask other i :
 capture_check Γ roots protected mask -> capture_check Γ roots protected other ->
 (forall j, j < i -> capture_selected mask j -> capture_selected other j) ->
 capture_selected other i = false -> capture_check Γ roots protected (capture_clear i mask).
Proof.
 move=> /andP [/andP [deps roots_ok] protection]
   /andP [/andP [alternative other_roots] other_protection] earlier absent.
 unfold capture_check. apply/andP; split; [apply/andP; split|].
 - eapply capture_dependencies_clear; eassumption.
 - apply forallb_forall. intros t member.
   eapply capture_support_clear; [exact absent| |];
     eapply forallb_forall; eassumption.
 - apply forallb_forall. intros j member.
   pose proof (proj1 (forallb_forall _ _) protection j member) as original.
   pose proof (proj1 (forallb_forall _ _) other_protection j member) as other_kept.
   rw capture_selected_clear. destruct (Nat.eqb_spec j i); [subst|exact original].
   rw absent in other_kept. now destruct (protected i).
Qed.

Lemma capture_clear_shrinks mask i j :
 capture_selected (capture_clear i mask) j -> capture_selected mask j.
Proof. rw capture_selected_clear. destruct (Nat.eqb j i); [discriminate|auto]. Qed.

Lemma capture_prune_indices_least Γ roots protected remaining :
 forall start mask other,
 #|Γ| <= start + remaining ->
 capture_check Γ roots protected mask -> capture_check Γ roots protected other ->
 (forall j, j < start -> capture_selected mask j -> capture_selected other j) ->
 forall j, capture_selected (capture_prune_indices Γ roots protected (seq start remaining) mask) j ->
 capture_selected other j.
Proof.
 induction remaining as [|remaining IH]; intros start mask other bound valid alternative earlier j selected.
 - cbn in selected. apply earlier; [|exact selected].
   move/andP: valid=> [/andP [deps _] _].
   pose proof (capture_dependencies_length _ _ deps) as length.
   assert (inside : j < #|mask|).
   { apply Nat.lt_nge. intro outside. unfold capture_selected in selected.
     rw (@nth_overflow bool mask j false outside) in selected. discriminate. }
   lia.
 - cbn [seq capture_prune_indices] in selected.
   destruct (capture_check Γ roots protected (capture_clear start mask)) eqn:cleared.
   + eapply (IH (S start)); [lia|exact cleared|exact alternative| |exact selected].
     intros k before kept. destruct (Nat.lt_ge_cases k start) as [old|now].
     * apply earlier; [exact old|]. now eapply capture_clear_shrinks.
     * assert (k = start) by lia. subst k.
       rw capture_selected_clear Nat.eqb_refl in kept. discriminate.
   + eapply (IH (S start)); [lia|exact valid|exact alternative| |exact selected].
     intros k before kept. destruct (Nat.lt_ge_cases k start) as [old|now].
     * now apply earlier.
     * assert (k = start) by lia. subst k.
       destruct (capture_selected other start) eqn:absent; [reflexivity|].
       pose proof (capture_check_clear _ _ _ _ _ _ valid alternative earlier absent) as accepted.
       congruence.
Qed.

Theorem capture_prune_least Γ roots protected mask other :
 capture_prune Γ roots protected = Some mask -> capture_check Γ roots protected other ->
 forall i, capture_selected mask i -> capture_selected other i.
Proof.
 unfold capture_prune. destruct (capture_check Γ roots protected (repeat true #|Γ|)) eqn:initial;
 [|discriminate]. intros computed alternative. injection computed as <-.
 eapply capture_prune_indices_least; [lia|exact initial|exact alternative|].
 intros i impossible. lia.
Qed.

Corollary capture_prune_excludes Γ roots protected mask other i :
 capture_prune Γ roots protected = Some mask -> capture_check Γ roots protected other ->
 capture_selected other i = false -> capture_selected mask i = false.
Proof.
 intros computed alternative absent. destruct (capture_selected mask i) eqn:selected; [|reflexivity].
 pose proof (capture_prune_least _ _ _ _ _ computed alternative i selected). congruence.
Qed.

(** Properties of retained source declarations are inherited from every valid
    competing mask. [capture_only] also checks the mask/context lengths. *)
Fixpoint capture_only (allowed : context_decl -> bool) mask Γ : bool :=
 match mask,Γ with
 | [],[] => true
 | b::mask,d::Γ => capture_only allowed mask Γ && (if b then allowed d else true)
 | _,_ => false
 end.
Lemma capture_only_subset allowed mask other Γ :
 #|mask| = #|Γ| ->
 (forall i, capture_selected mask i -> capture_selected other i) ->
 capture_only allowed other Γ -> capture_only allowed mask Γ.
Proof.
 induction Γ as [|d Γ IH] in mask,other |- *;
 destruct mask as [|b mask],other as [|c other]; cbn; try discriminate; [auto|].
 move=> length smaller /andP [tail head]. apply/andP; split.
 - eapply IH; [lia| |exact tail]. intros i selected. exact (smaller (S i) selected).
 - destruct b; [|reflexivity].
   assert (kept : c = true) by (exact (smaller 0 eq_refl)). now subst c.
Qed.
Theorem capture_prune_only Γ roots protected mask other allowed :
 capture_prune Γ roots protected = Some mask -> capture_check Γ roots protected other ->
 capture_only allowed other Γ -> capture_only allowed mask Γ.
Proof.
 intros computed valid permitted. eapply capture_only_subset; [| |exact permitted].
 - pose proof (capture_prune_valid _ _ _ _ computed) as checked. move/andP: checked=> [/andP [deps _] _].
   now apply capture_dependencies_length.
 - exact (capture_prune_least _ _ _ _ _ computed valid).
Qed.
Theorem capture_prune_only_iff Γ roots protected mask allowed :
 capture_prune Γ roots protected = Some mask ->
 (capture_only allowed mask Γ <->
   exists other, capture_check Γ roots protected other /\ capture_only allowed other Γ).
Proof.
 intro computed. split.
 - intro permitted. exists mask. split; [now eapply capture_prune_valid|exact permitted].
 - intros [other [valid permitted]]. eapply capture_prune_only; eassumption.
Qed.
Corollary capture_prune_only_obstruction Γ roots protected mask allowed :
 capture_prune Γ roots protected = Some mask -> capture_only allowed mask Γ = false ->
 forall other, capture_check Γ roots protected other -> capture_only allowed other Γ = false.
Proof.
 intros computed rejected other valid.
 destruct (capture_only allowed other Γ) eqn:permitted; [|reflexivity].
 pose proof (capture_prune_only _ _ _ _ _ _ computed valid permitted). congruence.
Qed.

(* ---- run 212: merged from NestedCaptureNonrecursive.v ---- *)
Module NestedCaptureNonrecursive.
(** Nonrecursive capture certificates and an exact obstruction for dependency-
    preserving pruning. This does not restrict production positivity checking. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.PCUICSigmaCalculus.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedCapturePruning.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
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
End NestedCaptureNonrecursive.
