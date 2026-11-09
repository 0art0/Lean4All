(* Distributed under the terms of the MIT license. *)
(** Dependency-aware capture pruning. Masks enumerate the context newest first.
    The pass removes a binder only when every retained declaration (including
    its annotations and optional definition) and every requested term still
    has all its dependencies. Protected common parameters are never removed.
    These are scope/renaming certificates, not a typing-strengthening theorem
    or a proof that recursive captures can always be eliminated. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICClosed PCUICSigmaCalculus
 PCUICOnFreeVars PCUICOnFreeVarsConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition capture_selected (mask : list bool) n := nth n mask false.
Fixpoint capture_count (mask : list bool) : nat :=
 match mask with [] => 0 | b::rest => (if b then 1 else 0) + capture_count rest end.
Fixpoint capture_down (mask : list bool) n : nat :=
 match mask,n with
 | [],n => n
 | true::rest,0 => 0
 | true::rest,S n => S (capture_down rest n)
 | false::rest,0 => 0
 | false::rest,S n => capture_down rest n
 end.
Fixpoint capture_up (mask : list bool) n : nat :=
 match mask,n with
 | [],n => n
 | true::rest,0 => 0
 | true::rest,S n => S (capture_up rest n)
 | false::rest,n => S (capture_up rest n)
 end.
Lemma capture_up_down mask n : capture_selected mask n -> capture_up mask (capture_down mask n) = n.
Proof. induction mask as [|b rest IH] in n |- *; destruct n; cbn; try discriminate;
 destruct b; cbn; try discriminate; intros h; [reflexivity|now rw IH|now rw IH]. Qed.
Lemma capture_down_bound mask n : capture_selected mask n -> capture_down mask n < capture_count mask.
Proof. induction mask as [|b rest IH] in n |- *; destruct n; cbn; try discriminate;
 destruct b; cbn; try discriminate; intro h; try lia; specialize (IH n h); lia. Qed.

Definition capture_term mask t := rename (capture_down mask) t.
Theorem capture_term_restore mask t : on_free_vars (capture_selected mask) t ->
 rename (capture_up mask) (capture_term mask t) = t.
Proof.
 intro supported. unfold capture_term. rw (rename_compose _ _ t).
 transitivity (rename (fun n => n) t); [|apply rename_ren_id].
 eapply rename_ext_cond; [|exact supported]. intros n hn. apply capture_up_down, hn.
Qed.
Theorem capture_term_scoped mask t : on_free_vars (capture_selected mask) t ->
 closedn (capture_count mask) (capture_term mask t).
Proof.
 intro supported. rw closedP_on_free_vars /capture_term on_free_vars_rename.
 eapply on_free_vars_impl; [|exact supported]. intros n hn.
 change ((if capture_down mask n <? capture_count mask then true else false) = true).
 now rw (proj2 (Nat.ltb_lt _ _) (capture_down_bound _ _ hn)).
Qed.
Lemma capture_decl_scoped mask d : on_free_vars_decl (capture_selected mask) d ->
 closed_decl (capture_count mask) (map_decl (capture_term mask) d).
Proof.
 destruct d as [na body s ty]; destruct body; cbn [on_free_vars_decl test_decl closed_decl map_decl];
 [move/andP=> [hb ht]; apply/andP; split|intro ht]; apply capture_term_scoped; assumption.
Qed.

Fixpoint capture_context (mask : list bool) (Γ : context) : context :=
 match mask,Γ with
 | b::rest,d::tail =>
   if b then map_decl (capture_term rest) d :: capture_context rest tail
   else capture_context rest tail
 | _,_ => []
 end.
Fixpoint capture_dependencies (mask : list bool) (Γ : context) : bool :=
 match mask,Γ with
 | [],[] => true
 | b::rest,d::tail => capture_dependencies rest tail &&
     (if b then on_free_vars_decl (capture_selected rest) d else true)
 | _,_ => false
 end.
Lemma capture_dependencies_length mask Γ : capture_dependencies mask Γ -> #|mask| = #|Γ|.
Proof. induction mask as [|b rest IH] in Γ |- *; destruct Γ as [|d tail]; cbn; try discriminate; auto.
 move/andP=> [h _]. f_equal. now apply IH. Qed.
Lemma capture_context_length mask Γ : #|mask| = #|Γ| -> #|capture_context mask Γ| = capture_count mask.
Proof. induction mask as [|b rest IH] in Γ |- *; destruct Γ as [|d tail]; cbn; try discriminate; auto.
 intro same. destruct b; cbn; rw IH; congruence. Qed.
Theorem capture_context_scoped mask Γ : capture_dependencies mask Γ -> closedn_ctx 0 (capture_context mask Γ).
Proof.
 induction mask as [|b rest IH] in Γ |- *; destruct Γ as [|d tail]; cbn [capture_dependencies capture_context]; try discriminate; [reflexivity|].
 move/andP=> [deps hd]. destruct b; cbn [capture_context] in hd |- *; [|now apply IH].
 rw closedn_ctx_cons. apply/andP; split; [now apply IH|].
 rw (capture_context_length _ _ (capture_dependencies_length _ _ deps)).
 now apply capture_decl_scoped.
Qed.
Definition capture_check (Γ : context) (roots : list term) (protected : nat -> bool) mask :=
 capture_dependencies mask Γ && forallb (on_free_vars (capture_selected mask)) roots &&
 forallb (fun i => negb (protected i) || capture_selected mask i) (seq 0 #|Γ|).
Definition capture_clear index mask := mapi (fun i b => if Nat.eqb i index then false else b) mask.
Fixpoint capture_prune_indices Γ roots protected indices mask :=
 match indices with
 | [] => mask
 | i::rest =>
   let candidate := capture_clear i mask in
   capture_prune_indices Γ roots protected rest
     (if capture_check Γ roots protected candidate then candidate else mask)
 end.
Definition capture_prune Γ roots protected : option (list bool) :=
 let initial := repeat true #|Γ| in
 if capture_check Γ roots protected initial then
 Some (capture_prune_indices Γ roots protected (seq 0 #|Γ|) initial)
 else None.
Lemma capture_prune_indices_valid Γ roots protected indices mask :
 capture_check Γ roots protected mask ->
 capture_check Γ roots protected (capture_prune_indices Γ roots protected indices mask).
Proof.
 induction indices as [|i rest IH] in mask |- *; cbn; [auto|].
 intro valid. destruct (capture_check Γ roots protected (capture_clear i mask)) eqn:ok; apply IH; assumption.
Qed.
Theorem capture_prune_valid Γ roots protected mask : capture_prune Γ roots protected = Some mask ->
 capture_check Γ roots protected mask.
Proof.
 unfold capture_prune. destruct (capture_check Γ roots protected (repeat true #|Γ|)) eqn:valid; try discriminate.
 intro same. injection same as <-. now apply capture_prune_indices_valid.
Qed.
Theorem capture_prune_scope Γ roots protected mask : capture_prune Γ roots protected = Some mask ->
 ((closedn_ctx 0 (capture_context mask Γ) = true) *
 All (fun t => closedn (capture_count mask) (capture_term mask t) /\
   rename (capture_up mask) (capture_term mask t) = t) roots)%type.
Proof.
 intro computed. pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [context_ok roots_ok] protection]. split.
 - now apply capture_context_scoped.
 - eapply All_impl; [apply forallb_All; exact roots_ok|]. intros t supported.
   split; [now apply capture_term_scoped|now apply capture_term_restore].
Qed.
Theorem capture_prune_protected Γ roots protected mask i :
 capture_prune Γ roots protected = Some mask -> i < #|Γ| -> protected i -> capture_selected mask i.
Proof.
 intros computed bound hp. pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [_ protection]. apply forallb_forall with (x := i) in protection.
 - now rw hp in protection.
 - apply in_seq. lia.
Qed.

Lemma capture_selected_initial n i : capture_selected (repeat true n) i = (i <? n).
Proof. unfold capture_selected. induction n in i |- *; destruct i; cbn; auto. Qed.
Lemma capture_initial_term n t : closedn n t -> on_free_vars (capture_selected (repeat true n)) t.
Proof.
 rw closedP_on_free_vars. intro scoped. eapply on_free_vars_impl; [|exact scoped].
 intros i hi. rw capture_selected_initial. unfold closedP in hi.
 destruct (i <? n); assumption.
Qed.
Lemma capture_initial_decl n d : closed_decl n d -> on_free_vars_decl (capture_selected (repeat true n)) d.
Proof.
 destruct d as [na body s ty]; destruct body; cbn [on_free_vars_decl test_decl closed_decl];
 [move/andP=> [hb ht]; apply/andP; split|intro ht]; now apply capture_initial_term.
Qed.
Lemma capture_initial_dependencies Γ : closedn_ctx 0 Γ -> capture_dependencies (repeat true #|Γ|) Γ.
Proof.
 induction Γ as [|d Γ IH]; cbn [length repeat capture_dependencies]; [reflexivity|].
 rw closedn_ctx_cons. move/andP=> [ctx decl]. apply/andP; split; [now apply IH|].
 now apply capture_initial_decl.
Qed.
Theorem capture_prune_total Γ roots protected : closedn_ctx 0 Γ ->
 forallb (closedn #|Γ|) roots -> ∑ mask, capture_prune Γ roots protected = Some mask.
Proof.
 intros ctx root_scope.
 assert (valid : capture_check Γ roots protected (repeat true #|Γ|)).
 { unfold capture_check. apply/andP; split.
   - apply/andP; split; [now apply capture_initial_dependencies|].
     apply All_forallb. eapply All_impl; [apply forallb_All; exact root_scope|].
     intros t ht. now apply capture_initial_term.
   - apply forallb_forall. intros i member. apply in_seq in member.
     assert (small : (i <? #|Γ|) = true) by (apply Nat.ltb_lt; lia).
     rw capture_selected_initial small. now destruct (protected i). }
 unfold capture_prune. rw valid. eexists. reflexivity.
Qed.
