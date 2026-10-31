(* Distributed under the terms of the MIT license. *)
(** The actual arguments of an opening suffice as capture roots for every
    parameter-scoped abstracted constructor. Compression commutes with opening
    instantiation. For checked
    declarations, abstracted-constructor scope follows from source typing and
    abstraction preservation. Source-context scope is still needed for planning.
    This does not establish removal of required recursive captures. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosed PCUICOnFreeVars
 PCUICRenameConv PCUICSigmaCalculus PCUICClosedTyp PCUICGuardSpecification
 PCUICCaseInstantiation.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySourceTyping
 PCUICNestedPositivityComparisonInvariants.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedPositivitySelection.
From Stdlib Require Import ssreflect ssrbool Lia.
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

Section Opening.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Definition nested_opening_capture (request : nested_opening_request Σ owner md) protected :=
 capture_prune request.(nor_context) request.(nor_arguments) protected.
Theorem nested_opening_capture_total request protected : closedn_ctx 0 request.(nor_context) ->
 ∑ mask, nested_opening_capture request protected = Some mask.
Proof.
 intro context_ok. apply capture_prune_total; [exact context_ok|].
 exact (nor_scoped _ _ _ request).
Qed.
Theorem nested_opening_constructor_capture request protected mask abstracted :
 nested_opening_capture request protected = Some mask ->
 let parameters := firstn request.(nor_block).(ind_npars) request.(nor_arguments) in
 closedn #|parameters| abstracted ->
 capture_instance_certificate mask request.(nor_context) request.(nor_instance) parameters abstracted.
Proof.
 intros computed parameters scoped. unfold capture_instance_certificate.
 set (instance := nested_constructor_instance request.(nor_instance) parameters abstracted).
 pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [dependencies arguments_ok] _].
 assert (parameters_ok : forallb (on_free_vars (capture_selected mask)) parameters).
 { apply All_forallb, All_firstn, forallb_All, arguments_ok. }
 pose proof (capture_constructor_support mask request.(nor_instance) parameters abstracted parameters_ok scoped) as support.
 repeat split.
 - now apply capture_context_scoped.
 - now apply capture_term_scoped.
 - now apply capture_term_restore.
 - now apply capture_constructor_instance.
Qed.
End Opening.

Section CheckedOpening.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Lemma nested_opening_sources_scoped (request : nested_opening_request Σ owner md) :
 All (fun cd => closedn #|firstn request.(nor_block).(ind_npars) request.(nor_arguments)|
   (nested_constructor_source request.(nor_ind).(inductive_mind) request.(nor_block) request.(nor_body) cd))
   request.(nor_body).(ind_ctors).
Proof.
 assert (head : mkInd request.(nor_ind).(inductive_mind) 0 = request.(nor_ind)).
 { pose proof (nor_index _ _ _ request) as zero. destruct (nor_ind request); cbn in *; now subst. }
 assert (declared : declared_inductive Σ (mkInd request.(nor_ind).(inductive_mind) 0)
   request.(nor_block) request.(nor_body)).
 { rw head. exact (nor_declared _ _ _ request). }
 pose proof (nested_declared_body_sources_typed (wfΣ := wfΣ) _ _ _ declared) as typed.
 assert (count : #|firstn request.(nor_block).(ind_npars) request.(nor_arguments)| =
   #|smash_context [] request.(nor_block).(ind_params)|).
 { rw length_firstn smash_context_length -(nor_parameters _ _ _ request).
   apply Nat.min_l. rw (nor_arity _ _ _ request).
   rw (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared).
   rw -(nor_parameters _ _ _ request). cbn. lia. }
 rw count. eapply All_impl; [exact typed|]. intros cd [T checked].
 exact (subject_closed (Σ := (Σ.1, request.(nor_block).(ind_universes))) (wfΣ := wfΣ) checked).
Qed.
Theorem nested_opening_abstracted_scoped (request : nested_opening_request Σ owner md)
 marker cd abstracted :
 In cd request.(nor_body).(ind_ctors) ->
 comparison_abstract_nested_constructor (cumulSpec0 typing)
   (Σ.1, request.(nor_block).(ind_universes)) request.(nor_ind) marker
   (abstract_ind_instance request.(nor_block)) request.(nor_uniform)
   (firstn request.(nor_uniform) (to_extended_list (smash_context [] request.(nor_block).(ind_params))))
   (smash_context [] request.(nor_block).(ind_params))
   (nested_constructor_source request.(nor_ind).(inductive_mind) request.(nor_block) request.(nor_body) cd)
   abstracted ->
 closedn #|firstn request.(nor_block).(ind_npars) request.(nor_arguments)| abstracted.
Proof.
 intros member abstracted_ok.
 destruct (All_In _ _ _ member (nested_opening_sources_scoped request)) as [closed].
 eapply nested_comparison_abstraction_closed; [exact abstracted_ok|exact closed].
Qed.
Corollary nested_checked_opening_capture (request : nested_opening_request Σ owner md)
 protected mask marker cd abstracted :
 nested_opening_capture Σ owner md request protected = Some mask ->
 In cd request.(nor_body).(ind_ctors) ->
 comparison_abstract_nested_constructor (cumulSpec0 typing)
   (Σ.1, request.(nor_block).(ind_universes)) request.(nor_ind) marker
   (abstract_ind_instance request.(nor_block)) request.(nor_uniform)
   (firstn request.(nor_uniform) (to_extended_list (smash_context [] request.(nor_block).(ind_params))))
   (smash_context [] request.(nor_block).(ind_params))
   (nested_constructor_source request.(nor_ind).(inductive_mind) request.(nor_block) request.(nor_body) cd)
   abstracted ->
 capture_instance_certificate mask request.(nor_context) request.(nor_instance)
   (firstn request.(nor_block).(ind_npars) request.(nor_arguments)) abstracted.
Proof.
 intros computed member abstraction.
 apply (nested_opening_constructor_capture Σ owner md request protected mask abstracted computed).
 exact (nested_opening_abstracted_scoped request marker cd abstracted member abstraction).
Qed.
End CheckedOpening.
