(* Distributed under the terms of the MIT license. *)
(** Construct fresh symbolic names for recursive specialization. Template
    erasure is used only to reuse a syntactic occurrence bound; no term or
    SProp proof body is evaluated. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityChecker.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint specialization_module n :=
 match n with 0 => MPfile [] | S n => MPdot (specialization_module n) "nested" end.
Lemma specialization_module_depth n : nested_module_depth (specialization_module n) = n.
Proof. induction n; cbn; congruence. Qed.
Definition specialization_term_bound t := nested_term_bound (trans t).
Lemma specialization_term_fresh name t : specialization_term_bound t < nested_name_depth name -> no_ind_occ name t.
Proof. intro smaller. rw -no_ind_occ_trans. now apply nested_term_bound_fresh. Qed.
Lemma specialization_lookup_fresh declarations name :
 nested_list_bound (fun d : kername * global_decl => nested_name_depth d.1) declarations < nested_name_depth name ->
 lookup_global declarations name = None.
Proof.
 induction declarations as [|[key decl] rest IH]; cbn [lookup_global fst snd]; intro smaller; [reflexivity|].
 destruct (eqb_spec name key); [subst; cbn [nested_list_bound fold_right fst] in smaller; lia|].
 apply IH. change (nested_name_depth key + nested_list_bound (fun d : kername * global_decl => nested_name_depth d.1) rest < nested_name_depth name) in smaller. lia.
Qed.
Record specialization_marker_fresh (Σ : global_env) owner (heads : list nesting_head) args sources marker := {
 smf_lookup : lookup_env Σ marker.(inductive_mind) = None;
 smf_owner : marker.(inductive_mind) <> owner;
 smf_index : marker.(inductive_ind) = 0;
 smf_heads : All (fun h => marker.(inductive_mind) <> h.1.(inductive_mind)) heads;
 smf_arguments : All (no_ind_occ marker.(inductive_mind)) args;
 smf_sources : All (no_ind_occ marker.(inductive_mind)) sources
}.
Definition specialization_marker_bound (Σ : global_env) owner (heads : list nesting_head) args sources :=
 (nested_name_depth owner +
 nested_list_bound (fun d : kername * global_decl => nested_name_depth d.1) Σ.(declarations) +
 nested_list_bound (fun h : nesting_head => nested_name_depth h.1.(inductive_mind)) heads +
 nested_list_bound specialization_term_bound args + nested_list_bound specialization_term_bound sources)%nat.
Definition specialization_marker Σ owner heads args sources :=
 mkInd (specialization_module (S (specialization_marker_bound Σ owner heads args sources)), "specialized") 0.
Theorem specialization_marker_correct Σ owner heads args sources :
 specialization_marker_fresh Σ owner heads args sources (specialization_marker Σ owner heads args sources).
Proof.
 assert (deep : nested_name_depth (specialization_marker Σ owner heads args sources).(inductive_mind) =
 S (specialization_marker_bound Σ owner heads args sources)).
 { unfold specialization_marker, nested_name_depth. cbn. now rw specialization_module_depth. }
 constructor.
 - apply specialization_lookup_fresh. rw deep. unfold specialization_marker_bound. lia.
 - intro same. rw same in deep. unfold specialization_marker_bound in deep. lia.
 - reflexivity.
 - apply In_All. intros h member same.
   pose proof (nested_list_bound_member (fun h : nesting_head => nested_name_depth h.1.(inductive_mind)) heads h member).
   rw same in deep. unfold specialization_marker_bound in deep. lia.
 - apply In_All. intros t member. apply specialization_term_fresh.
   pose proof (nested_list_bound_member specialization_term_bound args t member).
   rw deep. unfold specialization_marker_bound. lia.
 - apply In_All. intros t member. apply specialization_term_fresh.
   pose proof (nested_list_bound_member specialization_term_bound sources t member).
   rw deep. unfold specialization_marker_bound. lia.
Qed.
