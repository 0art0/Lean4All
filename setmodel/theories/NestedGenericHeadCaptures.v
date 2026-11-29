(* Distributed under the terms of the MIT license. *)
(** Capture plans for translated generic constructors. External heads contribute
    their prefixes to pruning roots. The current copy's prefix is built from the
    selected mask afterwards, so self references do not force unused captures. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICOnFreeVars PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning NestedCaptureZeta NestedCaptureRenaming
 NestedHeadTranslation NestedHeadTranslationRenaming NestedHeadCaptureSupport
 NestedExpansionNumbering NestedGenericPositivity NestedGenericExpansion NestedGenericNumbering NestedGenericCaptureInstance NestedGenericCopyCaptures.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition nested_capture_arguments mask :=
 map (fun i => tRel (capture_up mask i)) (List.rev (seq 0 (capture_count mask))).
Lemma nested_capture_arguments_support mask :
 forallb (on_free_vars (capture_selected mask)) (nested_capture_arguments mask).
Proof.
 apply forallb_forall. intros t present.
 apply in_map_iff in present. destruct present as [i [<- inside]]. cbn.
 apply capture_up_selected. apply in_rev in inside. apply in_seq in inside. lia.
Qed.
Lemma nested_capture_arguments_compress mask :
 map (capture_term mask) (nested_capture_arguments mask) =
 map tRel (List.rev (seq 0 (capture_count mask))).
Proof.
 unfold nested_capture_arguments. rw map_map. apply map_ext_in. intros i inside. cbn.
 f_equal. apply capture_down_up. apply in_rev in inside. apply in_seq in inside. lia.
Qed.
Lemma nested_capture_arguments_length mask :
 #|nested_capture_arguments mask| = capture_count mask.
Proof. unfold nested_capture_arguments. now rw length_map List.length_rev length_seq. Qed.

Definition generic_copy_head_bindings copy target u mask external : nested_head_bindings :=
 ((copy.(nncopy_marker),copy.(nncopy_instance)),
   {| nht_inductive := target; nht_instance := u; nht_prefix := nested_capture_arguments mask |})::external.

(** Ancestor prefix roots use the same representatives as the current copy. *)
Definition capture_type_head_bindings (bindings : nested_head_bindings) : nested_head_bindings :=
 map (fun entry => (entry.1,
   {| nht_inductive := entry.2.(nht_inductive); nht_instance := entry.2.(nht_instance);
      nht_prefix := capture_type_roots entry.2.(nht_prefix) |})) bindings.
Lemma capture_type_head_binding_roots bindings :
 nested_head_capture_roots (capture_type_head_bindings bindings) =
 capture_type_roots (nested_head_capture_roots bindings).
Proof.
 induction bindings as [|[head target] rest IH]; [reflexivity|].
 change (capture_type_roots target.(nht_prefix) ++
   nested_head_capture_roots (capture_type_head_bindings rest) =
   capture_type_roots (target.(nht_prefix) ++ nested_head_capture_roots rest)).
 rw IH. unfold capture_type_roots. now rw map_app.
Qed.

Section Copies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Definition generic_head_capture_roots copy (origin : generic_copy_origin Σ owner md copy) external :=
 firstn (gco_uniform _ _ _ _ origin) copy.(nncopy_arguments) ++ nested_head_capture_roots external.
Definition generic_head_copy_instance copy (origin : generic_copy_origin Σ owner md copy) abstracted :=
 nested_generic_constructor_instance copy.(nncopy_instance) (gco_uniform _ _ _ _ origin)
   copy.(nncopy_arguments) (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) abstracted.
Definition generic_head_capture_certificate copy (origin : generic_copy_origin Σ owner md copy)
 target u mask external :=
 All2 (fun cd child => ∑ abstracted,
   generic_copy_abstraction Σ owner md copy origin cd abstracted *
   generic_copy_child_expansion Σ owner md copy origin child abstracted *
   nested_head_capture_certificate mask (gco_context _ _ _ _ origin)
     (generic_copy_head_bindings copy target u mask external)
     (generic_head_copy_instance copy origin abstracted))%type
   (gco_body _ _ _ _ origin).(ind_ctors) copy.(nncopy_constructors).
Theorem generic_head_instance_capture_correct copy (origin : generic_copy_origin Σ owner md copy)
 target u mask external protected abstracted :
 closedn (gco_block _ _ _ _ origin).(ind_npars) abstracted ->
 capture_prune (gco_context _ _ _ _ origin) (generic_head_capture_roots copy origin external) protected = Some mask ->
 nested_head_capture_certificate mask (gco_context _ _ _ _ origin)
   (generic_copy_head_bindings copy target u mask external) (generic_head_copy_instance copy origin abstracted).
Proof.
 intros scoped computed. pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid=> [/andP [dependencies roots] protection].
 unfold generic_head_capture_roots in roots. rw forallb_app in roots.
 move/andP: roots=> [arguments prefixes].
 apply nested_head_capture_supported; [exact dependencies| |].
 - eapply capture_generic_constructor_support;
     [exact (gco_prefix _ _ _ _ origin)|exact (gco_enough _ _ _ _ origin)|
      exact (gco_parameters _ _ _ _ origin)|exact (gco_parameters_scoped _ _ _ _ origin)|
      exact scoped|exact arguments].
 - change (forallb (on_free_vars (capture_selected mask))
     (nested_capture_arguments mask ++ nested_head_capture_roots external)).
   now rw forallb_app nested_capture_arguments_support prefixes.
Qed.
Theorem generic_head_capture_correct copy (origin : generic_copy_origin Σ owner md copy)
 target u mask external protected :
 capture_prune (gco_context _ _ _ _ origin) (generic_head_capture_roots copy origin external) protected = Some mask ->
 generic_head_capture_certificate copy origin target u mask external.
Proof.
 intro computed. unfold generic_head_capture_certificate.
 eapply All2_impl; [exact (gco_constructors _ _ _ _ origin)|].
 intros cd child [abstracted [[scoped abstraction] expansion]].
 exists abstracted. split; [now split|].
 exact (generic_head_instance_capture_correct copy origin target u mask external protected abstracted scoped computed).
Qed.
Record generic_head_capture_plan copy (origin : generic_copy_origin Σ owner md copy) target u external protected := {
 ghcp_mask : list bool;
 ghcp_computed : capture_prune (gco_context _ _ _ _ origin)
   (generic_head_capture_roots copy origin external) protected = Some ghcp_mask;
 ghcp_constructors : generic_head_capture_certificate copy origin target u ghcp_mask external;
 (** The model-facing plan uses type-let representatives. The literal plan
     above remains available for the existing raw emission equations. *)
 ghcp_representatives : capture_type_plan (gco_context _ _ _ _ origin)
   (generic_head_capture_roots copy origin external) protected
}.
Definition generic_head_capture_total copy (origin : generic_copy_origin Σ owner md copy) target u external protected :
 forallb (closedn #|gco_context _ _ _ _ origin|) (nested_head_capture_roots external) ->
 generic_head_capture_plan copy origin target u external protected.
Proof.
 intro prefix_scope.
 assert (roots_scope : forallb (closedn #|gco_context _ _ _ _ origin|) (generic_head_capture_roots copy origin external)).
 { unfold generic_head_capture_roots. rw forallb_app prefix_scope andb_true_r.
   apply All_box_forallb, All_firstn, forallb_All_box. exact (gco_arguments_scoped _ _ _ _ origin). }
 destruct (capture_prune (gco_context _ _ _ _ origin) (generic_head_capture_roots copy origin external) protected)
   as [mask|] eqn:computed.
 - refine {| ghcp_mask := mask; ghcp_computed := computed; ghcp_constructors := _;
     ghcp_representatives := capture_type_plan_total _ _ _
       (gco_context_scoped _ _ _ _ origin) roots_scope |}.
   exact (generic_head_capture_correct copy origin target u mask external protected computed).
 - destruct (capture_prune_total _ _ protected (gco_context_scoped _ _ _ _ origin) roots_scope) as [mask success].
   rw computed in success. discriminate.
Defined.
(** Constructor scope/restoration for the representative parameters is derived
    from the source abstraction scope and the computed plan. No generated
    constructor-support premise is requested from the model caller. *)
Theorem generic_representative_instance_capture_correct copy
 (origin : generic_copy_origin Σ owner md copy) target u external protected
 (plan : generic_head_capture_plan copy origin target u external protected) abstracted :
 closedn (gco_block _ _ _ _ origin).(ind_npars) abstracted ->
 let mask := ctp_mask _ _ _ (ghcp_representatives _ _ _ _ _ _ plan) in
 nested_head_capture_certificate mask (gco_context _ _ _ _ origin)
   (generic_copy_head_bindings copy target u mask (capture_type_head_bindings external))
   (nested_generic_constructor_instance copy.(nncopy_instance) (gco_uniform _ _ _ _ origin)
     (capture_type_roots copy.(nncopy_arguments))
     (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) abstracted).
Proof.
 intro scoped. cbn zeta.
 set (chosen := ghcp_representatives _ _ _ _ _ _ plan).
 set (mask := ctp_mask _ _ _ chosen).
 pose proof (ctp_computed _ _ _ chosen) as computed.
 change (capture_prune (gco_context _ _ _ _ origin)
   (capture_type_roots (generic_head_capture_roots copy origin external)) protected = Some mask) in computed.
 pose proof (capture_prune_valid _ _ _ _ computed) as valid.
 move/andP: valid=> [/andP [dependencies roots] protection].
 unfold capture_type_roots, generic_head_capture_roots in roots.
 rw map_app forallb_app in roots. move/andP: roots=> [arguments prefixes].
 apply nested_head_capture_supported; [exact dependencies| |].
 - apply capture_generic_constructor_support.
   + exact (gco_prefix _ _ _ _ origin).
   + unfold capture_type_roots. rw length_map. exact (gco_enough _ _ _ _ origin).
   + exact (gco_parameters _ _ _ _ origin).
   + exact (gco_parameters_scoped _ _ _ _ origin).
   + exact scoped.
   + unfold capture_type_roots. rw firstn_map. exact arguments.
 - change (forallb (on_free_vars (capture_selected mask))
     (nested_capture_arguments mask ++ nested_head_capture_roots (capture_type_head_bindings external))).
   rw forallb_app nested_capture_arguments_support capture_type_head_binding_roots.
   exact prefixes.
Qed.
Theorem generic_representative_constructors_capture_correct copy
 (origin : generic_copy_origin Σ owner md copy) target u external protected
 (plan : generic_head_capture_plan copy origin target u external protected) :
 let mask := ctp_mask _ _ _ (ghcp_representatives _ _ _ _ _ _ plan) in
 All2 (fun cd child => ∑ abstracted,
   generic_copy_abstraction Σ owner md copy origin cd abstracted *
   generic_copy_child_expansion Σ owner md copy origin child abstracted *
   nested_head_capture_certificate mask (gco_context _ _ _ _ origin)
     (generic_copy_head_bindings copy target u mask (capture_type_head_bindings external))
     (nested_generic_constructor_instance copy.(nncopy_instance) (gco_uniform _ _ _ _ origin)
       (capture_type_roots copy.(nncopy_arguments))
       (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) abstracted))%type
   (gco_body _ _ _ _ origin).(ind_ctors) copy.(nncopy_constructors).
Proof.
 cbn zeta. eapply All2_impl; [exact (gco_constructors _ _ _ _ origin)|].
 intros cd child [abstracted [[scoped abstraction] expansion]].
 exists abstracted. split; [now split|].
 exact (generic_representative_instance_capture_correct copy origin target u external protected
   plan abstracted scoped).
Qed.
End Copies.

Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
(** A scoped external-binding policy is supplied explicitly. Deriving it from
    ancestor capture plans is separate; self bindings are assigned here. *)
Definition generic_head_binding_policy := forall (id : nat) copy (origin : generic_copy_origin Σ owner md copy),
 ∑ bindings : nested_head_bindings,
   forallb (closedn #|gco_context _ _ _ _ origin|) (nested_head_capture_roots bindings).
Theorem generic_head_capture_block target u (protected : nat -> nat -> bool)
 (policy : generic_head_binding_policy) :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ bindings,
      generic_head_capture_plan Σ owner md entry.2 origin
        (mkInd target (#|md.(ind_bodies)| + entry.1)) u bindings (protected entry.1))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros scopes positive.
 destruct (generic_number_block Σ owner md positive) as [expanded [numbered [sources numbering]]].
 exists expanded, numbered. split; [now split|].
 pose proof (generic_numbered_block_origins Σ wfΣ owner md _ _ _ scopes sources numbering) as origins.
 eapply All_impl; [exact origins|]. intros entry origin.
 destruct (policy entry.1 entry.2 origin) as [bindings scoped].
 exists origin, bindings. now apply generic_head_capture_total.
Defined.
End Blocks.
