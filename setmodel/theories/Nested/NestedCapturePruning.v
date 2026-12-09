(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Syntax.PCUICOnFreeVars.
Require MetaRocq.PCUIC.Conversion.PCUICRenameConv MetaRocq.PCUIC.PCUICSigmaCalculus.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp Stdlib.ssr.ssreflect.
Require Stdlib.ssr.ssrbool MetaRocq.Common.config MetaRocq.PCUIC.Syntax.PCUICRenameDef.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.Conversion.PCUICOnFreeVarsConv.
Require Stdlib.micromega.Lia MetaRocq.PCUIC.Typing.PCUICRenameTyp MetaRocq.PCUIC.Typing.PCUICClosedTyp.
Require MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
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

(* ---- run 212: merged from NestedCaptureInstantiation.v ---- *)
Module NestedCaptureInstantiation.
(** Capture transport for parameter-scoped constructor syntax, independent of
    the positivity rule used to open the container. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.Conversion.PCUICRenameConv MetaRocq.PCUIC.PCUICSigmaCalculus.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Lemma capture_constructor_instance mask u parameters abstracted :
 closedn #|parameters| abstracted ->
 capture_term mask (nested_constructor_instance u parameters abstracted) =
 nested_constructor_instance u (map (capture_term mask) parameters) abstracted.
Proof.
 intro scoped. unfold capture_term, nested_constructor_instance.
 rw rename_subst0 List.length_rev rename_closedn.
 - now rw closedn_subst_instance.
 - now rw map_rev.
Qed.
Lemma capture_constructor_support mask u parameters abstracted :
 forallb (on_free_vars (capture_selected mask)) parameters -> closedn #|parameters| abstracted ->
 on_free_vars (capture_selected mask) (nested_constructor_instance u parameters abstracted).
Proof.
 intros parameters_ok scoped. unfold nested_constructor_instance. apply on_free_vars_subst.
 - now rw forallb_rev.
 - rw List.length_rev on_free_vars_subst_instance.
   rw closedP_on_free_vars in scoped.
   eapply on_free_vars_impl; [|exact scoped]. intros i hi.
   unfold closedP, shiftnP in *. destruct (i <? #|parameters|); cbn in *; auto.
Qed.

Definition capture_instance_certificate mask Γ u parameters abstracted :=
 let instance := nested_constructor_instance u parameters abstracted in
 ((closedn_ctx 0 (capture_context mask Γ) = true) *
  (closedn (capture_count mask) (capture_term mask instance) = true) *
  (rename (capture_up mask) (capture_term mask instance) = instance) *
  (capture_term mask instance = nested_constructor_instance u
     (map (capture_term mask) parameters) abstracted))%type.
End NestedCaptureInstantiation.

(* ---- run 212: merged from NestedCaptureRenaming.v ---- *)
Module NestedCaptureRenaming.
(** Pruning induces the kernel's partial renaming relation on retained
    variables. This supplies lookup, lifted-type and definition-body transport,
    including existing guard preservation. It is not a total source-context
    renaming or a general typing-strengthening theorem. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICSigmaCalculus MetaRocq.PCUIC.Syntax.PCUICRenameDef MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.Conversion.PCUICOnFreeVarsConv.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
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
End NestedCaptureRenaming.

(* ---- run 212: merged from NestedCaptureTyping.v ---- *)
Module NestedCaptureTyping.
(** The pruned context embeds back into its source by a total renaming. Thus
    checking compressed terms/conversions can be validated in the original
    context. The forward direction below handles variables and local unfolding;
    full typing strengthening and well-formedness of the compressed context
    are not established here. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICSigmaCalculus MetaRocq.PCUIC.Syntax.PCUICRenameDef MetaRocq.PCUIC.Conversion.PCUICRenameConv MetaRocq.PCUIC.Typing.PCUICRenameTyp MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import NestedCapturePruning.NestedCaptureRenaming.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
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
 Σ ⨾ capture_context mask Γ ⊢ capture_term mask t : capture_term mask A -> Σ ⨾ Γ ⊢ t : A.
Proof.
 intros dependencies context_ok term_ok type_ok typed.
 pose proof (typing_rename (wfΣ := wfΣ) context_ok (capture_embedding_renaming _ _ dependencies) typed) as restored.
 now rw (capture_term_restore _ _ term_ok) (capture_term_restore _ _ type_ok) in restored.
Qed.
Theorem capture_conversion_restore mask Γ  t u A :
 capture_dependencies mask Γ -> wf_local Σ Γ ->
 on_free_vars (capture_selected mask) t -> on_free_vars (capture_selected mask) u ->
 on_free_vars (capture_selected mask) A ->
 Σ ⨾ capture_context mask Γ ⊢ capture_term mask t ≡ capture_term mask u : capture_term mask A ->
 Σ ⨾ Γ ⊢ t ≡ u : A.
Proof.
 intros dependencies context_ok left_ok right_ok type_ok compared.
 assert (renamed : renaming (shiftnP #|capture_context mask Γ| xpred0) Σ
    (capture_context mask Γ) Γ (capture_up mask)).
 { split; [exact context_ok|].
   eapply urenaming_impl; [|exact (capture_embedding_renaming _ _ dependencies)].
   intro i. rw /shiftnP /closedP /xpred0 /xpredT. destruct (i <? #|capture_context mask Γ|); cbn; auto. }
 assert (scoped : is_closed_context (capture_context mask Γ)).
 { rw -is_closed_ctx_closed. now apply capture_context_scoped. }
 pose proof (convSpec0_rename (wfΣ := wfΣ) renamed scoped compared) as restored.
 now rw (capture_term_restore _ _ left_ok) (capture_term_restore _ _ right_ok)
   (capture_term_restore _ _ type_ok) in restored.
Qed.
Theorem capture_prune_typing_restore Γ roots protected mask t A :
 capture_prune Γ roots protected = Some mask -> wf_local Σ Γ -> In t roots -> In A roots ->
 Σ ⨾ capture_context mask Γ ⊢ capture_term mask t : capture_term mask A -> Σ ⨾ Γ ⊢ t : A.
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
 Σ ⨾ capture_context mask Γ ⊢ capture_term mask (tRel i) :
   capture_term mask (lift0 (S i) d.(decl_type)).
Proof.
 intros dependencies selected found context_ok.
 unfold capture_term. rw (lift0_rename _ _) (rename_compose _ _ _).
 rw (capture_lifted_term _ _ _ selected) -(lift0_rename _ _).
 cbn [rename]. eapply type_Rel with (decl := map_decl (capture_term (skipn (S i) mask)) d); [exact context_ok|].
 exact (capture_context_lookup mask Γ i d (capture_dependencies_length _ _ dependencies) selected found).
Qed.
Theorem capture_local_unfolding mask Γ i d body  :
 capture_dependencies mask Γ -> capture_selected mask i -> nth_error Γ i = Some d -> d.(decl_body) = Some body ->
 wf_local Σ (capture_context mask Γ) ->
 Σ ⨾ capture_context mask Γ ⊢
   capture_term mask (tRel i) ≡ capture_term mask (lift0 (S i) body) :
   capture_term mask (lift0 (S i) d.(decl_type)).
Proof.
 intros dependencies selected found defined context_ok.
 unfold capture_term. rw !(lift0_rename _ _) !(rename_compose _ _ _).
 rw !(capture_lifted_term _ _ _ selected) -!(lift0_rename _ _).
 cbn [rename]. eapply conv_rel with (decl := map_decl (capture_term (skipn (S i) mask)) d); [exact context_ok| |].
 - exact (capture_context_lookup mask Γ i d (capture_dependencies_length _ _ dependencies) selected found).
 - cbn. now rw defined.
Qed.
End Typing.
End NestedCaptureTyping.

(* ---- run 212: merged from NestedHeadTranslation.v ---- *)
Module NestedHeadTranslation.
(** Translate symbolic arity heads, including occurrences inside annotations.
    Inserted prefixes are already target terms at the indicated binder depth.
    Constructor/case/projection metadata and their closed declaration contexts
    are unchanged: symbolic arity heads do not declare these operations. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICOnFreeVars MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Record nested_head_target := {
 nht_inductive : inductive;
 nht_instance : Instance.t;
 nht_prefix : list term
}.
Definition nested_head_translation := nat -> inductive -> Instance.t -> option nested_head_target.
Fixpoint nested_translate_heads (ρ : nested_head_translation) k (t : term) : term :=
 match t with
 | tRel n => tRel n | tVar n => tVar n
 | tEvar n args => tEvar n (map (nested_translate_heads ρ k) args)
 | tSort s => tSort s
 | tUp s s' A => tUp s s' (nested_translate_heads ρ k A)
 | tUpA T s' f => tUpA (nested_translate_heads ρ k T) s' (nested_translate_heads ρ k f)
 | tProd na sa sb A B => tProd na sa sb (nested_translate_heads ρ k A) (nested_translate_heads ρ (S k) B)
 | tLambda na sa sb A B t => tLambda na sa sb (nested_translate_heads ρ k A)
     (nested_translate_heads ρ (S k) B) (nested_translate_heads ρ (S k) t)
 | tLetIn na s v A t B => tLetIn na s (nested_translate_heads ρ k v) (nested_translate_heads ρ k A)
     (nested_translate_heads ρ (S k) t) (nested_translate_heads ρ (S k) B)
 | tApp na sa sb A B t a => tApp na sa sb (nested_translate_heads ρ k A)
     (nested_translate_heads ρ (S k) B) (nested_translate_heads ρ k t) (nested_translate_heads ρ k a)
 | tConst name u => tConst name u
 | tNat ind value => tNat ind value
 | tStr n p e => tStr n p (nested_translate_heads ρ k e)
 | tInd ind u args =>
   let args' := map (nested_translate_heads ρ k) args in
   match ρ k ind u with
   | Some target => tInd target.(nht_inductive) target.(nht_instance) (target.(nht_prefix) ++ args')
   | None => tInd ind u args'
   end
 | tConstruct ind c u args => tConstruct ind c u (map (nested_translate_heads ρ k) args)
 | tCase ci p t branches => tCase ci (map_predicate_k id (nested_translate_heads ρ) k p)
     (nested_translate_heads ρ k t) (map_branches_k (nested_translate_heads ρ) id k branches)
 | tProj p u args s t => tProj p u (map (nested_translate_heads ρ k) args) s (nested_translate_heads ρ k t)
 | tFix ds i => tFix (map (map_def (nested_translate_heads ρ k) (nested_translate_heads ρ (#|ds|+k))) ds) i
 | tCoFix ds i => tCoFix (map (map_def (nested_translate_heads ρ k) (nested_translate_heads ρ (#|ds|+k))) ds) i
 | tPrim p => tPrim (map_prim (nested_translate_heads ρ k) p)
 end.
Definition nested_lift_head_target k target :=
 {| nht_inductive := target.(nht_inductive); nht_instance := target.(nht_instance);
    nht_prefix := map (lift0 k) target.(nht_prefix) |}.
Definition nested_lift_head_translation (ρ : inductive -> Instance.t -> option nested_head_target) : nested_head_translation :=
 fun k ind u => option_map (nested_lift_head_target k) (ρ ind u).

Lemma nested_translate_heads_identity t k :
 nested_translate_heads (fun _ _ _ => None) k t = t.
Proof.
 induction t in k |- * using term_forall_list_ind; cbn in *;
   unfold map_def, map_predicate_k, map_branch_k in *; cbn in *;
   autorewrite with map; solve_all; try easy;
   repeat progress (f_equal; solve_all).
Qed.

Lemma nested_head_prefix_lift_supported P k prefix :
 forallb (on_free_vars P) prefix ->
 forallb (on_free_vars (shiftnP k P)) (map (lift0 k) prefix).
Proof.
 intro support. apply All_forallb, All_map. eapply All_impl; [now apply forallb_All|].
 intros t ht. apply on_free_vars_lift0.
 eapply on_free_vars_impl; [|exact ht].
 intros i hi. unfold addnP, shiftnP. replace (k + i - k) with i by lia.
 apply/orP. right. exact hi.
Qed.

Theorem nested_translate_heads_supported t : forall ρ P k,
 (forall depth ind u target, ρ depth ind u = Some target ->
    forallb (on_free_vars (shiftnP depth P)) target.(nht_prefix)) ->
 on_free_vars (shiftnP k P) t ->
 on_free_vars (shiftnP k P) (nested_translate_heads ρ k t).
Proof.
 induction t using term_forall_list_ind; simpl => //;
   unfold map_def, map_predicate_k, map_branch_k in *; cbn in *;
   try setoid_rewrite shiftnP_add.
 all: repeat match goal with h : _ |- _ => progress (setoid_rewrite shiftnP_add in h) end.
 all: solve_all.
 all: try (unfold test_def in *; rtoProp; eauto with all).
 all: try (destruct a as [hd [hc ha]]; eauto with all).
 { have arguments : forallb (on_free_vars (shiftnP k P)) (map (nested_translate_heads ρ k) args).
   { apply All_forallb, All_map. eapply All_impl; [exact H0|].
     intros x [ih supported]. exact (ih ρ P k H supported). }
   destruct (ρ k i u) eqn:found; cbn; [|exact arguments].
   rw forallb_app arguments andb_true_r. now eapply H. }
 all: cbn in *; setoid_rewrite shiftnP_add.
 all: repeat match goal with h : _ |- _ => progress (setoid_rewrite shiftnP_add in h) end.
 all: split; eauto with all.
Qed.

Corollary nested_translate_lifted_heads_supported ρ P k t :
 (forall ind u target, ρ ind u = Some target -> forallb (on_free_vars P) target.(nht_prefix)) ->
 on_free_vars (shiftnP k P) t ->
 on_free_vars (shiftnP k P) (nested_translate_heads (nested_lift_head_translation ρ) k t).
Proof.
 intros prefixes. apply nested_translate_heads_supported.
 intros depth ind u target. unfold nested_lift_head_translation.
 destruct (ρ ind u) as [original|] eqn:found; cbn; [|discriminate].
 intro equal. inversion equal; subst. cbn.
 apply nested_head_prefix_lift_supported. now eapply prefixes.
Qed.
End NestedHeadTranslation.

(* ---- run 212: merged from NestedHeadTranslationRenaming.v ---- *)
Module NestedHeadTranslationRenaming.
(** Head translation commutes with variable renaming when its inserted capture
    prefixes are renamed at the same binder depth. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.PCUICSigmaCalculus.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import NestedCapturePruning.NestedHeadTranslation.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Definition nested_map_head_target f target :=
 {| nht_inductive := target.(nht_inductive); nht_instance := target.(nht_instance);
    nht_prefix := map f target.(nht_prefix) |}.
Definition nested_rename_head_translation f (ρ : inductive -> Instance.t -> option nested_head_target) :=
 fun ind u => option_map (nested_map_head_target (rename f)) (ρ ind u).

Lemma nested_head_maps_rename ρ σ f k ts :
 All (fun t => forall depth, rename (shiftn depth f) (nested_translate_heads ρ depth t) =
   nested_translate_heads σ depth (rename (shiftn depth f) t)) ts ->
 map (rename (shiftn k f)) (map (nested_translate_heads ρ k) ts) =
 map (nested_translate_heads σ k) (map (rename (shiftn k f)) ts).
Proof. intro ready. induction ready; cbn; [reflexivity|]. f_equal; auto. Qed.

Theorem nested_translate_heads_rename ρ σ f t k :
 (forall depth ind u,
    option_map (nested_map_head_target (rename (shiftn depth f))) (ρ depth ind u) = σ depth ind u) ->
 rename (shiftn k f) (nested_translate_heads ρ k t) =
 nested_translate_heads σ k (rename (shiftn k f) t).
Proof.
 intro compatible. induction t in k |- * using term_forall_list_ind.
 all: cbn -[List.map] in *.
 all: unfold map_def, map_predicate_k, map_branch_k, map_predicate_shift,
   map_branches_shift, map_branch_shift in *.
 all: cbn -[List.map] in *.
 all: autorewrite with map in *.
 all: try setoid_rewrite shiftn_add.
 all: fold @List.map in *.
 all: autorewrite with map in *.
 all: try (solve [f_equal; solve_all]).
 - f_equal. exact (nested_head_maps_rename ρ σ f k l X).
 - have arguments := nested_head_maps_rename ρ σ f k args X.
   rw -(compatible k i u). destruct (ρ k i u) as [target|]; cbn -[List.map].
   + change (tInd target.(nht_inductive) target.(nht_instance)
       (map (rename (shiftn k f)) (target.(nht_prefix) ++ map (nested_translate_heads ρ k) args)) =
       tInd target.(nht_inductive) target.(nht_instance)
       (map (rename (shiftn k f)) target.(nht_prefix) ++
         map (nested_translate_heads σ k) (map (rename (shiftn k f)) args))).
     rw map_app arguments. reflexivity.
   + f_equal. exact arguments.
 - f_equal. exact (nested_head_maps_rename ρ σ f k args X).
 - destruct X as [params [indices [context return_type]]]. f_equal.
   + f_equal.
     * exact (nested_head_maps_rename ρ σ f k (pparams p) params).
     * exact (nested_head_maps_rename ρ σ f k (pindices p) indices).
     * apply return_type.
   + apply IHt.
   + induction X0 as [|b bs [branch_context body] rest IH]; cbn; [reflexivity|].
     f_equal; [|exact IH]. f_equal. setoid_rewrite shiftn_add. apply body.
 - f_equal; [exact (nested_head_maps_rename ρ σ f k pars X)|apply IHt].
 - f_equal.
   set (left := map (map_def (nested_translate_heads ρ k) (nested_translate_heads ρ (#|m|+k))) m).
   set (right := map (map_def (rename (shiftn k f)) (rename (shiftn #|m| (shiftn k f)))) m).
   change (map (map_def (rename (shiftn k f)) (rename (shiftn #|left| (shiftn k f)))) left =
     map (map_def (nested_translate_heads σ k) (nested_translate_heads σ (#|right|+k))) right).
   unfold left, right. rw !length_map !map_map. apply map_ext_in.
   intros d present. destruct (@All_In _ _ m d present X) as [[dtype_ready dbody_ready]]. unfold map_def; cbn.
   f_equal; [apply dtype_ready|]. setoid_rewrite shiftn_add. apply dbody_ready.
 - f_equal.
   set (left := map (map_def (nested_translate_heads ρ k) (nested_translate_heads ρ (#|m|+k))) m).
   set (right := map (map_def (rename (shiftn k f)) (rename (shiftn #|m| (shiftn k f)))) m).
   change (map (map_def (rename (shiftn k f)) (rename (shiftn #|left| (shiftn k f)))) left =
     map (map_def (nested_translate_heads σ k) (nested_translate_heads σ (#|right|+k))) right).
   unfold left, right. rw !length_map !map_map. apply map_ext_in.
   intros d present. destruct (@All_In _ _ m d present X) as [[dtype_ready dbody_ready]]. unfold map_def; cbn.
   f_equal; [apply dtype_ready|]. setoid_rewrite shiftn_add. apply dbody_ready.

Qed.

Lemma nested_lift_head_translation_rename ρ f depth ind u :
 option_map (nested_map_head_target (rename (shiftn depth f)))
   (nested_lift_head_translation ρ depth ind u) =
 nested_lift_head_translation (nested_rename_head_translation f ρ) depth ind u.
Proof.
 unfold nested_lift_head_translation, nested_rename_head_translation.
 destruct (ρ ind u) as [target|]; cbn; [|reflexivity].
 unfold nested_map_head_target, nested_lift_head_target. cbn -[List.map].
 f_equal. f_equal.
 change (map (rename (shiftn depth f)) (map (lift0 depth) target.(nht_prefix)) =
   map (lift0 depth) (map (rename f) target.(nht_prefix))).
 rw !map_map. apply map_ext. intro t. apply rename_shiftn.
Qed.

Theorem nested_translate_heads_capture mask ρ t :
 capture_term mask (nested_translate_heads (nested_lift_head_translation ρ) 0 t) =
 nested_translate_heads (nested_lift_head_translation
   (nested_rename_head_translation (capture_down mask) ρ)) 0 (capture_term mask t).
Proof.
 pose proof (nested_translate_heads_rename _ _ (capture_down mask) t 0
   (nested_lift_head_translation_rename ρ (capture_down mask))) as commutes.
 setoid_rewrite shiftn0 in commutes. exact commutes.
Qed.
End NestedHeadTranslationRenaming.

(* ---- run 212: merged from NestedHeadCaptureSupport.v ---- *)
Module NestedHeadCaptureSupport.
(** Captures inserted by head translation are additional pruning roots. A source
    field can be closed and still need these variables after translation. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICSigmaCalculus MetaRocq.PCUIC.Syntax.PCUICOnFreeVars.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import NestedCapturePruning.NestedHeadTranslation NestedCapturePruning.NestedHeadTranslationRenaming.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Definition nested_head_bindings := list ((inductive * Instance.t) * nested_head_target).
Fixpoint nested_head_lookup (bindings : nested_head_bindings) ind u :=
 match bindings with
 | [] => None
 | (head,target)::rest => if eqb (ind,u) head then Some target else nested_head_lookup rest ind u
 end.
Definition nested_head_capture_roots (bindings : nested_head_bindings) :=
 flat_map (fun entry => entry.2.(nht_prefix)) bindings.
Lemma nested_head_lookup_support P bindings ind u target :
 forallb (on_free_vars P) (nested_head_capture_roots bindings) ->
 nested_head_lookup bindings ind u = Some target ->
 forallb (on_free_vars P) target.(nht_prefix).
Proof.
 induction bindings as [|[head value] rest IH]; cbn; [discriminate|].
 rw forallb_app. move=> /andP [first remaining].
 destruct (eqb (ind,u) head); [intro same; now inversion same|].
 now apply IH.
Qed.
Lemma nested_translated_head_support mask bindings t :
 on_free_vars (capture_selected mask) t ->
 forallb (on_free_vars (capture_selected mask)) (nested_head_capture_roots bindings) ->
 on_free_vars (capture_selected mask)
   (nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) 0 t).
Proof.
 intros term_support roots_support.
 pose proof (nested_translate_lifted_heads_supported (nested_head_lookup bindings)
   (capture_selected mask) 0 t) as supported.
 setoid_rewrite shiftnP0 in supported. apply supported; [|exact term_support].
 intros ind u target found. eapply nested_head_lookup_support; eassumption.
Qed.
Definition nested_captured_head_translation mask bindings t :=
 nested_translate_heads
   (nested_lift_head_translation (nested_rename_head_translation (capture_down mask)
     (nested_head_lookup bindings))) 0 (capture_term mask t).
Definition nested_head_capture_certificate mask Γ bindings t :=
 ((closedn_ctx 0 (capture_context mask Γ) = true) *
  (closedn (capture_count mask) (nested_captured_head_translation mask bindings t) = true) *
  (rename (capture_up mask) (nested_captured_head_translation mask bindings t) =
    nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) 0 t))%type.
Theorem nested_head_capture_supported Γ bindings t mask :
 capture_dependencies mask Γ -> on_free_vars (capture_selected mask) t ->
 forallb (on_free_vars (capture_selected mask)) (nested_head_capture_roots bindings) ->
 nested_head_capture_certificate mask Γ bindings t.
Proof.
 intros dependencies term_support roots_support.
 pose proof (nested_translated_head_support mask bindings t term_support roots_support) as supported.
 unfold nested_head_capture_certificate, nested_captured_head_translation. rw -nested_translate_heads_capture.
 repeat split.
 - now apply capture_context_scoped.
 - now apply capture_term_scoped.
 - now apply capture_term_restore.
Qed.
Theorem nested_head_capture_correct Γ bindings t protected mask :
 capture_prune Γ (t :: nested_head_capture_roots bindings) protected = Some mask ->
 nested_head_capture_certificate mask Γ bindings t.
Proof.
 intro computed. pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid=> [/andP [dependencies roots] protected_ok].
 move/andP: roots=> [term_support roots_support].
 now apply nested_head_capture_supported.
Qed.

Record nested_head_capture_plan Γ bindings t protected := {
 nhcp_mask : list bool;
 nhcp_computed : capture_prune Γ (t::nested_head_capture_roots bindings) protected = Some nhcp_mask;
 nhcp_context_scope : closedn_ctx 0 (capture_context nhcp_mask Γ) = true;
 nhcp_term_scope : closedn (capture_count nhcp_mask) (nested_captured_head_translation nhcp_mask bindings t) = true;
 nhcp_restored : rename (capture_up nhcp_mask) (nested_captured_head_translation nhcp_mask bindings t) =
   nested_translate_heads (nested_lift_head_translation (nested_head_lookup bindings)) 0 t
}.
Definition nested_head_capture_total Γ bindings t protected :
 closedn_ctx 0 Γ -> closedn #|Γ| t ->
 forallb (closedn #|Γ|) (nested_head_capture_roots bindings) ->
 nested_head_capture_plan Γ bindings t protected.
Proof.
 intros context_scope term_scope prefix_scope.
 have roots_scope : forallb (closedn #|Γ|) (t::nested_head_capture_roots bindings).
 { cbn. now rw term_scope prefix_scope. }
 destruct (capture_prune_total Γ _ protected context_scope roots_scope) as [mask computed].
 destruct (nested_head_capture_correct Γ bindings t protected mask computed) as [[context_ok term_ok] restored].
 exact {| nhcp_mask := mask; nhcp_computed := computed; nhcp_context_scope := context_ok;
   nhcp_term_scope := term_ok; nhcp_restored := restored |}.
Defined.
End NestedHeadCaptureSupport.
