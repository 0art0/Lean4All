(* Distributed under the terms of the MIT license. *)
(** Capture instantiated constructor uses instead of all fixed parameters. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICOnFreeVars.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedGenericHeadCaptures NestedGenericPositivity NestedGenericCopyCaptures
 NestedExpansionNumbering NestedCapturePruning NestedCaptureReduction NestedGenericMaterialReduction NestedUnaryObservations NestedPositivityExpansion.
Import MetaRocq.SetModel.Nested.Pipeline.NestedCaptureReduction.NestedCaptureZeta MetaRocq.SetModel.Nested.Pipeline.NestedGenericCopyCaptures.NestedGenericCaptureInstance MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedCaptureRenaming.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTransport.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Lemma material_prune_roots_scoped Γ roots protected mask :
 capture_prune Γ roots protected = Some mask -> forallb (closedn #|Γ|) roots.
Proof.
 unfold capture_prune. destruct (capture_check Γ roots protected (repeat true #|Γ|)) eqn:valid;
   [|discriminate]. intro computed.
 move/andP: valid=> [/andP [_ supported] _].
 apply forallb_forall. intros t present.
 apply forallb_forall with (x:=t) in supported; [|exact present].
 rw closedP_on_free_vars. eapply on_free_vars_impl; [|exact supported].
 intros i selected. pose proof (capture_selected_bound _ _ selected) as bound.
 rw repeat_length in bound. apply Nat.ltb_lt in bound.
 unfold closedP. now rw bound.
Qed.
Section Material.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 copy (origin : generic_copy_origin Σ owner md copy).
Definition generic_material_instance abstracted :=
 nested_generic_constructor_instance copy.(nncopy_instance) (gco_uniform _ _ _ _ origin)
   copy.(nncopy_arguments) (gco_block _ _ _ _ origin)
   (gco_body _ _ _ _ origin) abstracted.
Definition generic_material_source cd t := ∑ abstracted,
 (generic_copy_abstraction Σ owner md copy origin cd abstracted *
  closedn (gco_block _ _ _ _ origin).(ind_npars) abstracted *
  (material_reduction Σ (gco_context _ _ _ _ origin)
    (generic_material_instance abstracted) t *
   generic_positive_container Σ owner md
    ((copy.(nncopy_marker),copy.(nncopy_instance)) :: gco_heads _ _ _ _ origin)
    (gco_context _ _ _ _ origin) copy.(nncopy_marker) copy.(nncopy_instance) t))%type.
(** Automatically inspect a source copy; [None] leaves other shapes for their
    general observation treatment and does not reject the checked source. *)
Definition generic_material_unary_view := unary_observation_extract (gco_body _ _ _ _ origin).
Definition generic_material_sort_view := first_sort_observation_extract (gco_body _ _ _ _ origin).
(** Only closed material leaves qualify for a nonrecursive observation rule.
    Source parameters can hide recursive fields before instantiation; inspecting
    the numbered expansion prevents treating such fields as nonrecursive data.
    Absence of a descriptor is a deferred encoding case, never rejection. *)
(** Residual source parameters are quantified by generic opening. They are
    not source constructor fields, and may themselves contain recursion. *)
Fixpoint generic_material_leaf_after parameters c : bool :=
 match parameters with
 | S remaining => match c with
   | nec_field _ _ _ _ rest => generic_material_leaf_after remaining rest
   | _ => false
   end
 | 0 => match c with
   | nec_field _ _ _ (nef_closed t) (nec_result _) =>
       no_ind_occ owner t && forallb
         (fun head => no_ind_occ head.1.(inductive_mind) t)
         ((copy.(nncopy_marker),copy.(nncopy_instance))::gco_heads _ _ _ _ origin)
   | _ => false
   end
 end.
Definition generic_material_leaf_observable : bool :=
 match copy.(nncopy_constructors) with
 | [child] => generic_material_leaf_after
    ((gco_block _ _ _ _ origin).(ind_npars) - gco_uniform _ _ _ _ origin)
    (nested_numbered_constructor_erase child)
 | _ => false
 end.
Definition generic_material_leaf_observation :=
 if generic_material_leaf_observable then generic_material_unary_view else None.


Record generic_material_sources := {
 gms_terms : list term;
 gms_sources : All2 generic_material_source (gco_body _ _ _ _ origin).(ind_ctors) gms_terms
}.
Definition generic_material_sources_build cds children
 (constructors : All2 (fun cd child => ∑ abstracted,
   (closedn (gco_block _ _ _ _ origin).(ind_npars) abstracted *
    generic_copy_abstraction Σ owner md copy origin cd abstracted *
    generic_copy_child_expansion Σ owner md copy origin child abstracted)%type) cds children) :
 ∑ terms, All2 generic_material_source cds terms.
Proof.
 induction constructors as [|cd child cds children [abstracted [[scoped abstraction] expansion]] rest IH].
 - exists []. constructor.
 - destruct IH as [terms correct]. exists (material_constructor_term owner (abstract_ind_instance md) copy.(nncopy_marker)
     copy.(nncopy_instance) (nested_numbered_constructor_erase child) :: terms).
   constructor; [|exact correct]. exists abstracted. split; [now split|].
   split.
   + eapply material_constructor_reduction; exact expansion.
   + eapply generic_material_constructor_positive; exact expansion.
Defined.
Definition generic_material_sources_total : generic_material_sources.
Proof.
 destruct (generic_material_sources_build _ _ (gco_constructors _ _ _ _ origin)) as [terms correct].
 exact {| gms_terms := terms; gms_sources := correct |}.
Defined.
Lemma generic_material_sources_scoped sources :
 forallb (closedn #|gco_context _ _ _ _ origin|) (gms_terms sources).
Proof.
 apply All_box_forallb. eapply All2_All_right; [exact (gms_sources sources)|].
 intros cd t [abstracted [[abstraction scoped] [reduced positive]]].
 apply box. eapply material_reduction_closed; [exact reduced|].
 apply nested_generic_constructor_scoped.
 - exact (gco_prefix _ _ _ _ origin).
 - exact (gco_enough _ _ _ _ origin).
 - exact (gco_parameters _ _ _ _ origin).
 - exact (gco_parameters_scoped _ _ _ _ origin).
 - exact scoped.
 - exact (gco_arguments_scoped _ _ _ _ origin).
Qed.
Lemma generic_material_sources_positive sources :
 All (generic_positive_container Σ owner md
   ((copy.(nncopy_marker),copy.(nncopy_instance)) :: gco_heads _ _ _ _ origin)
   (gco_context _ _ _ _ origin) copy.(nncopy_marker) copy.(nncopy_instance))
   (gms_terms sources).
Proof.
 eapply All2_All_right; [exact (gms_sources sources)|].
 intros cd t [abstracted [[abstraction scoped] [reduced positive]]]. exact positive.
Qed.
Definition generic_material_roots sources external :=
 gms_terms sources ++ capture_type_roots (nested_head_capture_roots external).
Record generic_material_capture_plan external protected := {
 gmcp_sources : generic_material_sources;
 gmcp_mask : list bool;
 gmcp_computed : capture_prune (gco_context _ _ _ _ origin)
   (generic_material_roots gmcp_sources external) protected = Some gmcp_mask
}.
Definition generic_material_capture_total external protected
 (external_scope : forallb (closedn #|gco_context _ _ _ _ origin|)
   (nested_head_capture_roots external)) : generic_material_capture_plan external protected.
Proof.
 pose (sources := generic_material_sources_total).
 assert (scope : forallb (closedn #|gco_context _ _ _ _ origin|)
   (generic_material_roots sources external)).
 { unfold generic_material_roots. rw forallb_app generic_material_sources_scoped.
   unfold capture_type_roots. rw forallb_map.
   eapply forallb_impl; [|exact external_scope].
   intros t _ ht. exact (capture_type_zeta_scoped _ _ ht). }
 destruct (capture_prune (gco_context _ _ _ _ origin)
   (generic_material_roots sources external) protected) as [mask|] eqn:computed.
 - exact {| gmcp_sources := sources; gmcp_mask := mask; gmcp_computed := computed |}.
 - destruct (capture_prune_total _ _ protected (gco_context_scoped _ _ _ _ origin) scope)
     as [mask success]. rw computed in success. discriminate.
Defined.
Definition generic_material_of_head_plan target u external protected
 (plan : generic_head_capture_plan Σ owner md copy origin target u external protected) :
 generic_material_capture_plan external protected.
Proof.
 apply generic_material_capture_total.
 pose proof (material_prune_roots_scoped _ _ _ _ (ghcp_computed Σ owner md copy origin target u external protected plan)) as scoped.
 unfold generic_head_capture_roots in scoped. rw forallb_app in scoped.
 exact (proj2 (proj1 (andb_true_iff _ _) scoped)).
Defined.
Theorem generic_material_constructors_capture target u external protected
 (plan : generic_material_capture_plan external protected) :
 All (fun t => nested_head_capture_certificate (gmcp_mask _ _ plan)
   (gco_context _ _ _ _ origin)
   (generic_copy_head_bindings copy target u (gmcp_mask _ _ plan) (capture_type_head_bindings external)) t)
   (gms_terms (gmcp_sources _ _ plan)).
Proof.
 pose proof (capture_prune_valid _ _ _ _ (gmcp_computed _ _ plan)) as valid.
 move/andP: valid=> [/andP [dependencies roots] _].
 unfold generic_material_roots in roots. rw forallb_app in roots.
 move/andP: roots=> [terms prefixes].
 eapply All_impl; [exact (forallb_All_box _ _ terms)|].
 intros t [supported]. apply nested_head_capture_supported; [exact dependencies|exact supported|].
 change (forallb (on_free_vars (capture_selected (gmcp_mask _ _ plan)))
   (nested_capture_arguments (gmcp_mask _ _ plan) ++ nested_head_capture_roots (capture_type_head_bindings external))).
 rw forallb_app nested_capture_arguments_support capture_type_head_binding_roots. exact prefixes.
Qed.
End Material.
