(* Distributed under the terms of the MIT license. *)
(** M2: captures read from comparison-positivity certificates.

    The certificate premise [nested_capture_free] (the paper's [rc_notin])
    forbids, in the computational skeleton of an opened occurrence, every
    recursive local. Since [f0829b59e] the recursive flags are closed under
    dependency ([nested_rec_flag]): a local is flagged when its type names an
    undeclared inductive or mentions, on its skeleton, an earlier flagged
    local. Since the block being declared is undeclared, every
    non-block-free local is excluded
    ([nested_capture_free_recursive_absent]).

    Capture pruning keeps the whole dependency cone of the roots and reads
    every annotation. So the computed mask is block free once the roots and
    the block-free locals of the context only depend on block-free locals
    ([capture_prune_block_free_of_scope]). This invariant is propagated along
    the certificate prefix that precedes an opening, including the positivity
    reductions ([capture_support_reduction]) and let substitutions, through
    constructor telescopes whose later fields do not mention earlier
    non-block-free fields ([capture_telescope_scope]). It is established from
    [rec_args_ok] for the owner's own fields.

    For arbitrary openings (children included), the dependency closure of the
    flags discharges the skeleton part of the former restriction R1 (no
    unflagged declaration mentions a flagged local); what remains is R2, a
    condition on annotations only ([capture_annotations_faithful],
    [capture_prune_block_free_of_annotations]). See the M2 entry of
    [NESTED_MODEL_HANDOFF.md]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICOnFreeVars PCUICClosed
 PCUICTyping PCUICPositivitySpecification PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityPlainOccurrence.
From MetaRocq.SetModel Require Import SupportedSpec NestedCapturePruning NestedCaptureMinimality
 NestedCaptureNonrecursive NestedCaptureIndependence NestedCaptureReduction
 NestedCaptureSourceScope NestedPositivityExpansion NestedPositivitySelection.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** * Block-free scope *)

Definition capture_bf_selected kn Γ := capture_selected (capture_nonrecursive_mask kn Γ).
Definition capture_bf_closed kn Γ := capture_dependencies (capture_nonrecursive_mask kn Γ) Γ.
Definition capture_bf_scope kn Γ t := on_free_vars (capture_bf_selected kn Γ) t.

Lemma capture_bf_selected_cons kn d Γ i :
 capture_bf_selected kn (d :: Γ) i =
 match i with 0 => capture_block_free kn d | S j => capture_bf_selected kn Γ j end.
Proof. now destruct i. Qed.

Lemma capture_bf_selected_push kn d Γ :
 capture_block_free kn d ->
 forall i, shiftnP 1 (capture_bf_selected kn Γ) i -> capture_bf_selected kn (d :: Γ) i.
Proof.
 intros free i h. rewrite capture_bf_selected_cons.
 destruct i as [|j]; [exact free|].
 unfold shiftnP in h. replace (S j - 1) with j in h by lia. exact h.
Qed.

Lemma capture_bf_closed_push kn d Γ :
 capture_bf_closed kn Γ ->
 (capture_block_free kn d -> on_free_vars_decl (capture_bf_selected kn Γ) d) ->
 capture_bf_closed kn (d :: Γ).
Proof.
 intros closed dep. unfold capture_bf_closed. cbn [capture_nonrecursive_mask map capture_dependencies].
 apply/andP; split; [exact closed|].
 destruct (capture_block_free kn d) eqn:free; [|reflexivity]. exact (dep eq_refl).
Qed.

(** ** The bridge: block-free scope makes the computed captures block free. *)
Theorem capture_prune_block_free_of_scope kn Γ roots (protected : nat -> bool) mask :
 capture_bf_closed kn Γ -> forallb (capture_bf_scope kn Γ) roots ->
 (forall i, protected i -> capture_bf_selected kn Γ i) ->
 capture_prune Γ roots protected = Some mask ->
 All (capture_block_free kn) (capture_context mask Γ).
Proof.
 intros deps roots_ok prot computed.
 eapply capture_prune_nonrecursive; [exact computed| |apply capture_nonrecursive_mask_only].
 unfold capture_check. apply/andP; split; [apply/andP; split; [exact deps|exact roots_ok]|].
 apply forallb_forall. intros i _. destruct (protected i) eqn:e; cbn; [exact (prot i e)|reflexivity].
Qed.

Theorem capture_prune_block_free_total kn Γ roots (protected : nat -> bool) :
 closedn_ctx 0 Γ -> forallb (closedn #|Γ|) roots ->
 capture_bf_closed kn Γ -> forallb (capture_bf_scope kn Γ) roots ->
 (forall i, protected i -> capture_bf_selected kn Γ i) ->
 ∑ mask, (capture_prune Γ roots protected = Some mask) *
   All (capture_block_free kn) (capture_context mask Γ).
Proof.
 intros scoped roots_scoped deps roots_ok prot.
 destruct (capture_prune_total Γ roots protected scoped roots_scoped) as [mask computed].
 exists mask. split; [exact computed|].
 exact (capture_prune_block_free_of_scope kn Γ roots protected mask deps roots_ok prot computed).
Defined.

(** * [rc_notin] excludes every non-block-free local *)

Lemma nested_capture_free_flags_nth flags k t :
 nested_capture_free_flags flags k t ->
 forall i, nth_error flags i = Some true -> noccur_plain (k + i) 1 t.
Proof.
 induction flags as [|b flags IH] in k |- *; intros h i e; [now destruct i|].
 cbn in h. move/andP: h=> [hb hr]. destruct i as [|i]; cbn in e.
 - injection e as ->. now rewrite Nat.add_0_r.
 - rewrite -Nat.add_succ_comm. now apply IH.
Qed.

Lemma no_ind_occ_undeclared_recursive (Σ : global_env) kn t :
 lookup_env Σ kn = None -> no_ind_occ kn t = false ->
 all_ind_occ (nested_declared Σ) t = false.
Proof.
 intros missing occurs. destruct (all_ind_occ _ t) eqn:all; [|reflexivity].
 idtac.
 move: occurs; rewrite (all_ind_occ_names _ _ all kn) //; move: missing; unfold nested_declared; cbn; destruct lookup_env; congruence.
Qed.

(** ** The dependency-closed flags *)
Lemma nested_rec_flags_length (Σ : global_env) Γ : #|nested_rec_flags Σ Γ| = #|Γ|.
Proof. induction Γ as [|d Γ IH]; cbn; [reflexivity|now rewrite IH]. Qed.

Lemma nested_rec_flags_nth (Σ : global_env) Γ i d :
 nth_error Γ i = Some d ->
 nth_error (nested_rec_flags Σ Γ) i = Some (nested_rec_flag Σ (nested_rec_flags Σ (skipn (S i) Γ)) d).
Proof.
 induction Γ as [|d' Γ IH] in i |- *; destruct i as [|i]; cbn; try discriminate.
 - now intros [= ->].
 - intros found. rewrite (IH i found). reflexivity.
Qed.

Lemma nested_recursive_decl_flag (Σ : global_env) flags d :
 nested_recursive_decl Σ d -> nested_rec_flag Σ flags d.
Proof. unfold nested_rec_flag. now move=> ->. Qed.

Theorem nested_capture_free_recursive_absent (Σ : global_env) kn Γ t :
 lookup_env Σ kn = None -> nested_capture_free Σ Γ t ->
 forall i d, nth_error Γ i = Some d -> no_ind_occ kn d.(decl_type) = false ->
 noccur_plain i 1 t.
Proof.
 intros missing free i d found occurs.
 apply (nested_capture_free_flags_nth _ 0 t free i).
 rewrite (nested_rec_flags_nth Σ Γ i d found). f_equal.
 apply nested_recursive_decl_flag. unfold nested_recursive_decl.
 now rewrite (no_ind_occ_undeclared_recursive Σ kn _ missing occurs).
Qed.

(** For assumption contexts, the locals excluded by [rc_notin] include every
    local that is not selected by the block-free mask. *)
Corollary nested_capture_free_block_free (Σ : global_env) kn Γ t :
 lookup_env Σ kn = None -> All (fun d => d.(decl_body) = None) Γ ->
 nested_capture_free Σ Γ t ->
 forall i, i < #|Γ| -> capture_bf_selected kn Γ i = false -> noccur_plain i 1 t.
Proof.
 intros missing assumptions free i bound unselected.
 destruct (nth_error Γ i) as [d|] eqn:found; [|apply nth_error_None in found; lia].
 eapply nested_capture_free_recursive_absent; [exact missing|exact free|exact found|].
 unfold capture_bf_selected, capture_selected, capture_nonrecursive_mask in unselected.
 erewrite nth_error_nth in unselected; [|rewrite nth_error_map found; reflexivity].
 eapply All_nth_error in assumptions; [|exact found].
 unfold capture_block_free in unselected. rewrite assumptions andb_true_r in unselected.
 exact unselected.
Qed.

(** * The certificate prefix before an opening

    [capture_opening_prefix] records the part of a positivity certificate
    ([cpa_product], [cpa_let], [cpa_reduction], equivalently [nfe_product],
    [nfe_let], [nfe_reduction]) leading from a field to the occurrence that
    [cpa_nested] opens. Captures are read on the reached occurrence, i.e.
    after the reductions and let substitutions. *)
Inductive capture_opening_prefix (Σ : global_env_ext) (kn : kername) :
 context -> term -> context -> term -> Type :=
| cop_here Γ t : capture_opening_prefix Σ kn Γ t Γ t
| cop_product Γ na sA sB A B Γ' t' :
   no_ind_occ kn A ->
   capture_opening_prefix Σ kn (vass na sA A :: Γ) B Γ' t' ->
   capture_opening_prefix Σ kn Γ (tProd na sA sB A B) Γ' t'
| cop_let Γ na s b A B T Γ' t' :
   capture_opening_prefix Σ kn Γ (subst [b] 0 B) Γ' t' ->
   capture_opening_prefix Σ kn Γ (tLetIn na s b A B T) Γ' t'
| cop_reduction Γ t u Γ' t' :
   positivity_reduction Σ Γ t u ->
   capture_opening_prefix Σ kn Γ u Γ' t' ->
   capture_opening_prefix Σ kn Γ t Γ' t'
| cop_up Γ s s' A Γ' t' :
   capture_opening_prefix Σ kn Γ A Γ' t' ->
   capture_opening_prefix Σ kn Γ (tUp s s' A) Γ' t'
| cop_upA Γ T s' f Γ' t' :
   capture_opening_prefix Σ kn Γ f Γ' t' ->
   capture_opening_prefix Σ kn Γ (tUpA T s' f) Γ' t'.

Lemma capture_opening_prefix_assumptions Σ kn Γ t Γ' t' :
 capture_opening_prefix Σ kn Γ t Γ' t' ->
 All (fun d => d.(decl_body) = None) Γ -> All (fun d => d.(decl_body) = None) Γ'.
Proof.
 induction 1; intros h; auto.
Qed.

Lemma capture_opening_prefix_closed Σ kn Γ t Γ' t' :
 capture_opening_prefix Σ kn Γ t Γ' t' ->
 closedn_ctx 0 Γ -> closedn #|Γ| t -> closedn_ctx 0 Γ' * closedn #|Γ'| t'.
Proof.
 induction 1 as [Γ t|Γ na sA sB A B Γ' t' _ _ IH|Γ na s b A B T Γ' t' _ IH|Γ t u Γ' t' red _ IH|Γ s s' A Γ' t' _ IH
   |Γ T s' f Γ' t' _ IH];
   intros ctx scope.
 - split; assumption.
 - cbn in scope. rtoProp.
   apply IH; [|assumption].
   rewrite closedn_ctx_cons ctx /=. unfold closed_decl. cbn. rewrite ?Nat.add_0_r. assumption.
 - apply IH; [exact ctx|]. exact (nested_capture_let_scoped _ _ _ _ _ _ _ scope).
 - apply IH; [exact ctx|]. exact (positivity_reduction_closed _ _ _ _ red _ scope).
 - apply IH; [exact ctx|]. exact scope.
 - apply IH; [exact ctx|]. cbn in scope. now move/andP: scope=> [_ scope].
Qed.

Lemma capture_opening_prefix_scope Σ kn Γ t Γ' t' :
 capture_opening_prefix Σ kn Γ t Γ' t' ->
 capture_bf_closed kn Γ -> capture_bf_scope kn Γ t ->
 capture_bf_closed kn Γ' * capture_bf_scope kn Γ' t'.
Proof.
 induction 1 as [Γ t|Γ na sA sB A B Γ' t' absent _ IH|Γ na s b A B T Γ' t' _ IH|Γ t u Γ' t' red _ IH|Γ s s' A Γ' t' _ IH
   |Γ T s' f Γ' t' _ IH];
   intros deps scope.
 - split; assumption.
 - unfold capture_bf_scope in scope. cbn in scope. move/andP: scope=> [domain codomain].
   have free : capture_block_free kn (vass na sA A) by rewrite /capture_block_free /= absent.
   apply IH.
   + apply capture_bf_closed_push; [exact deps|]. intros _. rewrite /on_free_vars_decl /test_decl /=.
     exact domain.
   + unfold capture_bf_scope. eapply on_free_vars_impl; [|exact codomain].
     exact (capture_bf_selected_push kn _ Γ free).
 - apply IH; [exact deps|]. unfold capture_bf_scope in scope |- *. cbn in scope.
   rtoProp. eapply on_free_vars_subst1; eassumption.
 - apply IH; [exact deps|]. exact (capture_support_reduction _ _ _ _ red _ scope).
 - apply IH; [exact deps|]. exact scope.
 - apply IH; [exact deps|]. unfold capture_bf_scope in scope |- *. cbn in scope.
   now move/andP: scope=> [_ scope].
Qed.

(** ** Captures of an opening reached through a certificate prefix *)
Theorem capture_opening_prefix_block_free Σ kn Γ t Γ' ind u args (protected : nat -> bool) :
 capture_opening_prefix Σ kn Γ t Γ' (tInd ind u args) ->
 closedn_ctx 0 Γ -> closedn #|Γ| t ->
 capture_bf_closed kn Γ -> capture_bf_scope kn Γ t ->
 (forall i, protected i -> capture_bf_selected kn Γ' i) ->
 ∑ mask, (capture_prune Γ' args protected = Some mask) *
   All (capture_block_free kn) (capture_context mask Γ').
Proof.
 intros prefix ctx scope deps supported prot.
 destruct (capture_opening_prefix_closed _ _ _ _ _ _ prefix ctx scope) as [ctx' scope'].
 destruct (capture_opening_prefix_scope _ _ _ _ _ _ prefix deps supported) as [deps' supported'].
 apply capture_prune_block_free_total; [exact ctx'|exact scope'|exact deps'| |exact prot].
 - (* cbn exposes the arguments' scope *) exact supported'.
Defined.

(** ** Owner-level fields

    For a field of a constructor whose telescope satisfies [rec_args_ok]
    (the [rel_block] discipline of the owner, also required for
    [nested_supported] blocks), every opening reached by the certificate
    prefix gets total, block-free captures. This extends
    [capture_rec_args_reduced_opening_total] from a pure reduction prefix to
    arbitrary [cpa_product]/[cpa_let]/[cpa_reduction] prefixes. *)
Theorem nested_field_opening_captures_block_free Σ kn Γ na s t Γ' ind u args
   (protected : nat -> bool) :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ -> closedn #|Γ| t ->
 rec_args_ok kn [] (List.rev Γ ++ [vass na s t]) ->
 capture_opening_prefix Σ kn Γ t Γ' (tInd ind u args) ->
 (forall i, protected i -> capture_bf_selected kn Γ' i) ->
 ∑ mask, (capture_prune Γ' args protected = Some mask) *
   All (capture_block_free kn) (capture_context mask Γ').
Proof.
 intros assumptions ctx scope independent prefix prot.
 destruct (capture_rec_args_field kn Γ na s t assumptions ctx scope independent) as [deps supported].
 exact (capture_opening_prefix_block_free Σ kn Γ t Γ' ind u args protected prefix ctx scope
   deps supported prot).
Defined.

(** ** Agreement with the certificate's [rc_notin] premise

    When the owner is undeclared in the certificate environment (as in
    [on_ctype_positive]), the premise [nested_capture_free] of [cpa_nested]
    excludes, from the opened occurrence's skeleton, exactly the locals that
    the block-free mask rejects; the computed captures above keep none of
    them. *)
Theorem nested_opening_captures_certificate (Σ : global_env_ext) kn Γ na s t Γ' ind u args
   (protected : nat -> bool) :
 lookup_env Σ kn = None ->
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ -> closedn #|Γ| t ->
 rec_args_ok kn [] (List.rev Γ ++ [vass na s t]) ->
 capture_opening_prefix Σ kn Γ t Γ' (tInd ind u args) ->
 nested_capture_free Σ Γ' (tInd ind u args) ->
 (forall i, protected i -> capture_bf_selected kn Γ' i) ->
 (forall i, i < #|Γ'| -> capture_bf_selected kn Γ' i = false ->
    noccur_plain i 1 (tInd ind u args)) *
 ∑ mask, (capture_prune Γ' args protected = Some mask) *
   All (capture_block_free kn) (capture_context mask Γ').
Proof.
 intros missing assumptions ctx scope independent prefix free prot. split.
 - apply (nested_capture_free_block_free Σ kn Γ' _ missing); [|exact free].
   exact (capture_opening_prefix_assumptions _ _ _ _ _ _ prefix assumptions).
 - exact (nested_field_opening_captures_block_free Σ kn Γ na s t Γ' ind u args protected
     assumptions ctx scope independent prefix prot).
Defined.

(** * Opening requests selected from a certificate

    [nested_select_positive_argument] turns a [cpa] certificate into a
    [nested_field_selection], whose top-level spine contains at most one
    [nested_opening_request] (with [nor_captures], the [rc_notin] premise).
    The spine leading to it is a [capture_opening_prefix]. *)
Section SelectedRequests.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).

Fixpoint nested_selected_request (selected : nested_selected_field Σ owner md) :
 option (nested_opening_request Σ owner md) :=
 match selected with
 | nsf_product _ _ _ _ rest => nested_selected_request rest
 | nsf_nested request => Some request
 | _ => None
 end.

Lemma no_block_occ_absent kn Γ t : no_block_occ kn Γ t -> no_ind_occ kn t.
Proof. unfold no_block_occ. now move/andP=> [_ h]. Qed.

Theorem nested_field_selection_prefix Γ t selected request :
 nested_field_selection Σ owner md Γ t selected ->
 nested_selected_request selected = Some request ->
 capture_opening_prefix Σ owner Γ t request.(nor_context)
   (tInd request.(nor_ind) request.(nor_instance) request.(nor_arguments)).
Proof.
 induction 1 as [Γ t free|Γ i args body found count free|Γ na sA sB A B selected free _ IH|
   Γ na s b A B T selected _ IH|Γ t reduct selected red _ IH|request'|Γ s s' A selected _ IH
   |Γ T s' f selected _ IH]; cbn; intros found_request.
 - discriminate.
 - discriminate.
 - eapply cop_product; [exact (no_block_occ_absent _ _ _ free)|exact (IH found_request)].
 - eapply cop_let. exact (IH found_request).
 - eapply cop_reduction; [exact red|exact (IH found_request)].
 - injection found_request as <-. apply cop_here.
 - apply cop_up. exact (IH found_request).
 - apply cop_upA. exact (IH found_request).
Defined.

(** M2 for owner-level fields: the opening request selected from the
    certificate of a field satisfying [rec_args_ok] comes with total
    captures that are block free, and these agree with its [nor_captures]
    premise. No capture hypothesis is assumed. *)
Theorem nested_request_captures_block_free Γ na s t selected request (protected : nat -> bool) :
 lookup_env Σ owner = None ->
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ -> closedn #|Γ| t ->
 rec_args_ok owner [] (List.rev Γ ++ [vass na s t]) ->
 nested_field_selection Σ owner md Γ t selected ->
 nested_selected_request selected = Some request ->
 (forall i, protected i -> capture_bf_selected owner request.(nor_context) i) ->
 (forall i, i < #|request.(nor_context)| ->
    capture_bf_selected owner request.(nor_context) i = false ->
    noccur_plain i 1 (tInd request.(nor_ind) request.(nor_instance) request.(nor_arguments))) *
 ∑ mask, (capture_prune request.(nor_context) request.(nor_arguments) protected = Some mask) *
   All (capture_block_free owner) (capture_context mask request.(nor_context)).
Proof.
 intros missing assumptions ctx scope independent selection found prot.
 exact (nested_opening_captures_certificate Σ owner Γ na s t _ _ _ _ protected missing
   assumptions ctx scope independent (nested_field_selection_prefix _ _ _ _ selection found)
   (nor_captures _ _ _ request) prot).
Defined.

End SelectedRequests.

(** * The general case: the unflagged mask

    [rc_notin] flags a local when its type names an undeclared inductive or
    mentions, on its skeleton, an earlier flagged local. Since the owner is
    undeclared, flagged locals include every local that is not block free
    ([capture_unflagged_mask_only]). The pruned captures of an opening are
    block free as soon as the unflagged locals are closed under dependencies
    (no unflagged declaration mentions a flagged local, annotations
    included: R1) and the roots mention no flagged local, annotations
    included (R2). On the skeleton both hold by construction: R1 by the
    dependency closure of [nested_rec_flag]
    ([nested_rec_flag_unflagged]), R2 by [rc_notin] itself. Only the
    annotation part remains ([capture_annotations_faithful]); the
    annotation-junk fixture of [NestedCaptureCertificatesTests.v] shows that
    PCUIC typing does not provide it. *)
Definition capture_unflagged_mask (Σ : global_env) (Γ : context) : list bool :=
 map negb (nested_rec_flags Σ Γ).

Lemma capture_unflagged_mask_length (Σ : global_env) Γ : #|capture_unflagged_mask Σ Γ| = #|Γ|.
Proof. unfold capture_unflagged_mask. now rewrite length_map nested_rec_flags_length. Qed.

Lemma capture_unflagged_mask_only (Σ : global_env) kn Γ :
 lookup_env Σ kn = None -> All (fun d => d.(decl_body) = None) Γ ->
 capture_only (capture_block_free kn) (capture_unflagged_mask Σ Γ) Γ.
Proof.
 intros missing assumptions. induction assumptions as [|d Γ body _ IH]; [reflexivity|].
 unfold capture_unflagged_mask in *. cbn [nested_rec_flags map capture_only].
 rewrite IH /=.
 destruct (nested_rec_flag Σ (nested_rec_flags Σ Γ) d) eqn:flag; [reflexivity|]. cbn.
 have nonrec : nested_recursive_decl Σ d = false.
 { destruct (nested_recursive_decl Σ d) eqn:e; [|reflexivity].
   now rewrite (nested_recursive_decl_flag Σ (nested_rec_flags Σ Γ) d e) in flag. }
 unfold nested_recursive_decl in nonrec.
 destruct (all_ind_occ (nested_declared Σ) (decl_type d)) eqn:all; [|discriminate].
 unfold capture_block_free. rewrite body andb_true_r.
 apply (all_ind_occ_names _ _ all kn).
 move: missing; unfold nested_declared; cbn; destruct lookup_env; congruence.
Qed.

Theorem capture_prune_block_free_of_unflagged (Σ : global_env) kn Γ roots
   (protected : nat -> bool) mask :
 lookup_env Σ kn = None -> All (fun d => d.(decl_body) = None) Γ ->
 capture_dependencies (capture_unflagged_mask Σ Γ) Γ ->
 forallb (on_free_vars (capture_selected (capture_unflagged_mask Σ Γ))) roots ->
 (forall i, protected i -> capture_selected (capture_unflagged_mask Σ Γ) i) ->
 capture_prune Γ roots protected = Some mask ->
 All (capture_block_free kn) (capture_context mask Γ).
Proof.
 intros missing assumptions deps roots_ok prot computed.
 eapply capture_prune_nonrecursive; [exact computed| |exact (capture_unflagged_mask_only Σ kn Γ missing assumptions)].
 unfold capture_check. apply/andP; split; [apply/andP; split; [exact deps|exact roots_ok]|].
 apply forallb_forall. intros i _. destruct (protected i) eqn:e; cbn; [exact (prot i e)|reflexivity].
Qed.

(** ** R1 on the skeleton is discharged by the dependency closure *)
Lemma nested_rec_flag_unflagged (Σ : global_env) flags d :
 nested_rec_flag Σ flags d = false ->
 nested_capture_free_flags flags 0 d.(decl_type) *
 option_default (nested_capture_free_flags flags 0) d.(decl_body) true.
Proof.
 unfold nested_rec_flag. intros h.
 apply orb_false_iff in h as [h body]. apply orb_false_iff in h as [_ ty].
 split; [now apply negbFE|].
 destruct (decl_body d) as [b|]; cbn in *; [|reflexivity].
 apply orb_false_iff in body as [_ hb]. now apply negbFE.
Qed.

(** Two free-variable tests combine. *)
Lemma shiftnP_impl2 (p q r : nat -> bool) k :
 (forall i, p i -> q i -> r i) -> forall i, shiftnP k p i -> shiftnP k q i -> shiftnP k r i.
Proof.
 intros h i. rewrite /shiftnP. destruct (i <? k); cbn; [reflexivity|]. apply h.
Qed.

Lemma forallb_impl2 {A} (fp fq fr : A -> bool) l :
 All (fun x => fp x -> fq x -> fr x) l -> forallb fp l -> forallb fq l -> forallb fr l.
Proof. induction 1; cbn => //. move=> /andP [? ?] /andP [? ?]. apply/andP; split; eauto. Qed.

Lemma on_free_vars_impl2 (p q r : nat -> bool) t :
 (forall i, p i -> q i -> r i) -> on_free_vars p t -> on_free_vars q t -> on_free_vars r t.
Proof.
 induction t in p, q, r |- * using PCUICInduction.term_forall_list_ind; cbn => //; intros h.
 all: try solve [intros hp hq; eauto].
 all: try solve [rewrite !forallb_forall; intros hp hq x inx; eapply All_forall in X; [|exact inx];
   cbn in X; exact (X p q r h (hp x inx) (hq x inx))].
 all: try solve [move=> /andP [? ?] /andP [? ?]; apply/andP; split;
   eauto using shiftnP_impl2].
 all: try solve [move=> /and3P [? ? ?] /and3P [? ? ?]; apply/and3P; split;
   eauto using shiftnP_impl2].
 all: try solve [move=> /and4P [? ? ? ?] /and4P [? ? ? ?]; apply/and4P; split;
   eauto using shiftnP_impl2].
 all: try solve [eapply forallb_impl2; eapply All_impl; [eassumption|]; cbn; eauto].
 - destruct X as [hpar [hind [_ hret]]].
   move=> /andP [/andP [pp pi] /andP [pr /andP [pc /andP [pt pb]]]] /andP [/andP [qp qi] /andP [qr /andP [_ /andP [qt qb]]]].
   apply/andP; split; [apply/andP; split|apply/andP; split; [|apply/andP; split; [exact pc|apply/andP; split; [eauto|]]]].
   + eapply forallb_impl2; [|exact pp|exact qp]. eapply All_impl; [exact hpar|]. cbn; eauto.
   + eapply forallb_impl2; [|exact pi|exact qi]. eapply All_impl; [exact hind|]. cbn; eauto.
   + eapply hret; [|exact pr|exact qr]. now apply shiftnP_impl2.
   + eapply forallb_impl2; [|exact pb|exact qb]. eapply All_impl; [exact X0|].
     intros br [_ hb]. move=> /andP [c bp] /andP [_ bq]. apply/andP; split; [exact c|].
     eapply hb; [|exact bp|exact bq]. now apply shiftnP_impl2.
 - move=> /andP [pp pt] /andP [qp qt]. apply/andP; split; [|eauto].
   eapply forallb_impl2; [|exact pp|exact qp]. eapply All_impl; [exact X|]. cbn; eauto.
 - eapply forallb_impl2. eapply All_impl; [exact X|]. intros d [hty hbo].
   rewrite /test_def. move=> /andP [pty pbo] /andP [qty qbo]. apply/andP; split; [eauto|].
   eapply hbo; [|exact pbo|exact qbo]. now apply shiftnP_impl2.
 - eapply forallb_impl2. eapply All_impl; [exact X|]. intros d [hty hbo].
   rewrite /test_def. move=> /andP [pty pbo] /andP [qty qbo]. apply/andP; split; [eauto|].
   eapply hbo; [|exact pbo|exact qbo]. now apply shiftnP_impl2.
 - destruct p0 as [? []]; cbn in *; try easy.
   destruct X as [hty [hdef hval]].
   move=> /andP [/andP [pv pd] pt] /andP [/andP [qv qd] qt].
   apply/andP; split; [apply/andP; split|eauto]; [|eauto].
   eapply forallb_impl2; [|exact pv|exact qv]. eapply All_impl; [exact hval|]. cbn; eauto.
Qed.

Definition capture_flag_scope k (flags : list bool) i :=
 (i <? k) || capture_selected (map negb flags) (i - k).

Lemma capture_flag_scope_0 flags : capture_flag_scope 0 flags ≐1 capture_selected (map negb flags).
Proof. intros i. now rewrite /capture_flag_scope Nat.sub_0_r. Qed.

(** [rc_notin]-style capture freedom, read on the annotation-erased view. *)
Lemma nested_capture_free_flags_plain flags k t :
 closedn (k + #|flags|) t -> nested_capture_free_flags flags k t ->
 on_free_vars (capture_flag_scope k flags) (plain_view t).
Proof.
 induction flags as [|b flags IH] in k |- *; cbn; intros scoped free.
 - rewrite Nat.add_0_r closedP_on_free_vars in scoped.
   eapply on_free_vars_impl; [|exact (plain_view_on_free_vars _ _ scoped)].
   intros i. rewrite /closedP /capture_flag_scope /capture_selected /=.
   destruct (i <? k); cbn; [reflexivity|discriminate].
 - move/andP: free=> [here rest].
   rewrite -Nat.add_succ_comm in scoped.
   have tail := IH (S k) scoped rest.
   have step : forall i, (if b then noccP k 1 i else true) ->
     capture_flag_scope (S k) flags i -> capture_flag_scope k (b :: flags) i.
   { intros i. rewrite /capture_flag_scope /noccP /capture_selected.
     destruct (Nat.ltb_spec i k); [reflexivity|].
     destruct (Nat.ltb_spec i (S k)); cbn.
     - replace (i - k) with 0 by lia. destruct b; cbn; [|reflexivity].
       destruct (Nat.leb_spec (k + 1) i); [lia|discriminate].
     - intros _. replace (i - k) with (S (i - S k)) by lia. now cbn. }
   destruct b.
   + rewrite (plain_view_noccur t (noccP k 1) k 1 (fun _ => eq_refl)) in here.
     exact (on_free_vars_impl2 _ _ _ _ step here tail).
   + eapply on_free_vars_impl; [|exact tail]. intros i. now apply step.
Qed.

(** ** R2: annotations add no flagged local

    [capture_annotation_faithful P t]: whenever the skeleton of [t] reads
    only [P]-locals, so does [t] with its annotations. *)
Definition capture_annotation_faithful (P : nat -> bool) (t : term) : Prop :=
 on_free_vars P (plain_view t) -> on_free_vars P t.

(** R2 for an assumption context (unflagged declarations, against the
    unflagged locals of their tail) and for the roots of an opening. *)
Fixpoint capture_annotations_faithful_context (mask : list bool) (Γ : context) : Prop :=
 match mask, Γ with
 | b :: rest, d :: tail => capture_annotations_faithful_context rest tail /\
     (b -> capture_annotation_faithful (capture_selected rest) d.(decl_type))
 | _, _ => True
 end.

Definition capture_annotations_faithful (Σ : global_env) (Γ : context) (roots : list term) : Prop :=
 capture_annotations_faithful_context (capture_unflagged_mask Σ Γ) Γ /\
 Forall (capture_annotation_faithful (capture_selected (capture_unflagged_mask Σ Γ))) roots.

(** R1 follows from R2: the dependency closure gives it on the skeleton. *)
Lemma capture_unflagged_dependencies (Σ : global_env) Γ :
 All (fun d => d.(decl_body) = None) Γ -> closedn_ctx 0 Γ ->
 capture_annotations_faithful_context (capture_unflagged_mask Σ Γ) Γ ->
 capture_dependencies (capture_unflagged_mask Σ Γ) Γ.
Proof.
 intros assumptions. induction assumptions as [|d Γ body _ IH]; [reflexivity|].
 rewrite closedn_ctx_cons /=. move/andP=> [scoped_tail scoped_d].
 unfold capture_unflagged_mask in *. cbn [nested_rec_flags map capture_dependencies
   capture_annotations_faithful_context].
 intros [faithful_tail faithful_d]. apply/andP; split; [exact (IH scoped_tail faithful_tail)|].
 destruct (nested_rec_flag Σ (nested_rec_flags Σ Γ) d) eqn:flag; cbn; [reflexivity|].
 destruct (nested_rec_flag_unflagged Σ _ d flag) as [ty _].
 rewrite /on_free_vars_decl /test_decl body /=.
 apply faithful_d; [reflexivity|].
 rewrite /test_decl body /= in scoped_d.
 rewrite -(nested_rec_flags_length Σ Γ) in scoped_d.
 rewrite -(capture_flag_scope_0 (nested_rec_flags Σ Γ)).
 exact (nested_capture_free_flags_plain _ 0 _ scoped_d ty).
Qed.

(** M2 for arbitrary openings: given [rc_notin] for the opened occurrence,
    the computed captures are block free under R2 alone. *)
Theorem capture_prune_block_free_of_annotations (Σ : global_env) kn Γ ind u args
   (protected : nat -> bool) mask :
 lookup_env Σ kn = None -> All (fun d => d.(decl_body) = None) Γ ->
 closedn_ctx 0 Γ -> forallb (closedn #|Γ|) args ->
 nested_capture_free Σ Γ (tInd ind u args) ->
 capture_annotations_faithful Σ Γ args ->
 (forall i, protected i -> capture_selected (capture_unflagged_mask Σ Γ) i) ->
 capture_prune Γ args protected = Some mask ->
 All (capture_block_free kn) (capture_context mask Γ).
Proof.
 intros missing assumptions scoped args_scoped free [faithful_ctx faithful_roots] prot computed.
 eapply capture_prune_block_free_of_unflagged; [exact missing|exact assumptions| |
   |exact prot|exact computed].
 - exact (capture_unflagged_dependencies Σ Γ assumptions scoped faithful_ctx).
 - have plain : on_free_vars (capture_flag_scope 0 (nested_rec_flags Σ Γ)) (plain_view (tInd ind u args)).
   { apply nested_capture_free_flags_plain; [|exact free].
     rewrite nested_rec_flags_length /=. exact args_scoped. }
   rewrite (on_free_vars_ext _ _ _ (capture_flag_scope_0 _)) in plain.
   cbn in plain. rewrite forallb_map in plain.
   apply forallb_forall. intros t int.
   eapply Forall_forall in faithful_roots; [|exact int]. apply faithful_roots.
   exact (proj1 (forallb_forall _ _) plain t int).
Qed.
