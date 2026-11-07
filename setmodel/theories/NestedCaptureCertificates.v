(* Distributed under the terms of the MIT license. *)
(** M2: captures read from comparison-positivity certificates.

    The certificate premise [nested_capture_free] (the paper's [rc_notin])
    forbids, in the computational skeleton of an opened occurrence, every
    local whose type names an undeclared inductive. Since the block being
    declared is undeclared, every non-block-free local is excluded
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

    Openings inside children (instantiated container constructors) are not
    covered here. See the M2 entry of [NESTED_MODEL_HANDOFF.md]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICOnFreeVars PCUICClosed
 PCUICTyping PCUICPositivitySpecification PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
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

Theorem nested_capture_free_recursive_absent (Σ : global_env) kn Γ t :
 lookup_env Σ kn = None -> nested_capture_free Σ Γ t ->
 forall i d, nth_error Γ i = Some d -> no_ind_occ kn d.(decl_type) = false ->
 noccur_plain i 1 t.
Proof.
 intros missing free i d found occurs.
 apply (nested_capture_free_flags_nth _ 0 t free i).
 unfold nested_rec_flags. rewrite nth_error_map found /=. unfold nested_recursive_decl.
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
   capture_opening_prefix Σ kn Γ t Γ' t'.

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
 induction 1 as [Γ t|Γ na sA sB A B Γ' t' _ _ IH|Γ na s b A B T Γ' t' _ IH|Γ t u Γ' t' red _ IH];
   intros ctx scope.
 - split; assumption.
 - cbn in scope. rtoProp.
   apply IH; [|assumption].
   rewrite closedn_ctx_cons ctx /=. unfold closed_decl. cbn. rewrite ?Nat.add_0_r. assumption.
 - apply IH; [exact ctx|]. exact (nested_capture_let_scoped _ _ _ _ _ _ _ scope).
 - apply IH; [exact ctx|]. exact (positivity_reduction_closed _ _ _ _ red _ scope).
Qed.

Lemma capture_opening_prefix_scope Σ kn Γ t Γ' t' :
 capture_opening_prefix Σ kn Γ t Γ' t' ->
 capture_bf_closed kn Γ -> capture_bf_scope kn Γ t ->
 capture_bf_closed kn Γ' * capture_bf_scope kn Γ' t'.
Proof.
 induction 1 as [Γ t|Γ na sA sB A B Γ' t' absent _ IH|Γ na s b A B T Γ' t' _ IH|Γ t u Γ' t' red _ IH];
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
   Γ na s b A B T selected _ IH|Γ t reduct selected red _ IH|request']; cbn; intros found_request.
 - discriminate.
 - discriminate.
 - eapply cop_product; [exact (no_block_occ_absent _ _ _ free)|exact (IH found_request)].
 - eapply cop_let. exact (IH found_request).
 - eapply cop_reduction; [exact red|exact (IH found_request)].
 - injection found_request as <-. apply cop_here.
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

    [rc_notin] flags a local when its type names an undeclared inductive.
    Since the owner is undeclared, flagged locals include every local that is
    not block free. The pruned captures of an opening are block free as soon
    as the unflagged locals are closed under dependencies (no unflagged
    declaration mentions a flagged local, annotations included), and the
    roots mention no flagged local, annotations included. [rc_notin] gives
    the second condition only on the annotation-free skeleton. Both
    conditions can fail for accepted certificates; see
    [NestedCaptureCertificatesTests.v] and the M2 entry of the handoff. *)
Definition capture_unflagged_mask (Σ : global_env) (Γ : context) : list bool :=
 map (fun d => negb (nested_recursive_decl Σ d)) Γ.

Lemma capture_unflagged_mask_only (Σ : global_env) kn Γ :
 lookup_env Σ kn = None -> All (fun d => d.(decl_body) = None) Γ ->
 capture_only (capture_block_free kn) (capture_unflagged_mask Σ Γ) Γ.
Proof.
 intros missing assumptions. induction assumptions as [|d Γ body _ IH]; [reflexivity|].
 cbn [capture_unflagged_mask map capture_only].
 change (capture_only (capture_block_free kn) (capture_unflagged_mask Σ Γ) Γ &&
   (if negb (nested_recursive_decl Σ d) then capture_block_free kn d else true)).
 rewrite IH /=. unfold nested_recursive_decl. rewrite negbK.
 destruct (all_ind_occ (nested_declared Σ) (decl_type d)) eqn:all; [|reflexivity].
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
