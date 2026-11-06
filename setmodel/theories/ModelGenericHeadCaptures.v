(* Distributed under the terms of the MIT license. *)
(** Semantic correspondence for translated generic copy constructors. The source
    side interprets symbolic arities as explicit aliases of target families. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelHeadTranslation
 NestedCapturePruning NestedExpansionNumbering NestedHeadCaptureSupport
 NestedGenericCopyCaptures NestedGenericHeadCaptures NestedGenericMaterialCaptures NestedGenericPositivity NestedGenericExpansion.
Module ModelGenericHeadCaptures (Import Z : IZFU).
Include ModelHeadTranslation.ModelHeadTranslation Z.
Import M.
Section Copies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Record generic_head_interpreted_constructor copy (origin : generic_copy_origin Σ owner md copy)
 target u mask external g v root cd child := {
 ghi_abstracted : term;
 ghi_abstraction : generic_copy_abstraction Σ owner md copy origin cd ghi_abstracted;
 ghi_expansion : generic_copy_child_expansion Σ owner md copy origin child ghi_abstracted;
 ghi_interpretation :
   interp (nested_head_aliases g root (nested_head_lookup
     (generic_copy_head_bindings copy target u mask external))) v root
     (generic_head_copy_instance Σ owner md copy origin ghi_abstracted) ≡
   interp g v (capture_environment mask root)
     (nested_captured_head_translation mask (generic_copy_head_bindings copy target u mask external)
       (generic_head_copy_instance Σ owner md copy origin ghi_abstracted))
}.
Theorem generic_head_capture_interpretation copy (origin : generic_copy_origin Σ owner md copy)
 target u mask external protected g v root :
 capture_prune (gco_context _ _ _ _ origin) (generic_head_capture_roots Σ owner md copy origin external) protected = Some mask ->
 All2 (generic_head_interpreted_constructor copy origin target u mask external g v root)
   (gco_body _ _ _ _ origin).(ind_ctors) copy.(nncopy_constructors).
Proof.
 intro computed.
 pose proof (generic_head_capture_correct Σ owner md copy origin target u mask external protected computed) as certificates.
 eapply All2_impl; [exact certificates|].
 intros cd child [abstracted [[abstraction expansion] certificate]].
 refine (@Build_generic_head_interpreted_constructor copy origin target u mask external g v root cd child
   abstracted abstraction expansion _).
 now apply (nested_head_alias_certificate_interpretation (gco_context _ _ _ _ origin)).
Qed.
(** Material plans discard fixed parameters that do not occur in the
    constructors. Their own computed support certificate supplies semantics. *)
Record generic_material_interpreted_constructor copy
 (origin : generic_copy_origin Σ owner md copy) target u external protected
 (plan : generic_material_capture_plan Σ owner md copy origin external protected) g v root t := {
 gmi_interpretation :
   interp (nested_head_aliases g root (nested_head_lookup
     (generic_copy_head_bindings copy target u (gmcp_mask _ _ _ _ _ _ _ plan)
       (capture_type_head_bindings external)))) v root t ≡
   interp g v (capture_environment (gmcp_mask _ _ _ _ _ _ _ plan) root)
     (nested_captured_head_translation (gmcp_mask _ _ _ _ _ _ _ plan)
       (generic_copy_head_bindings copy target u (gmcp_mask _ _ _ _ _ _ _ plan)
         (capture_type_head_bindings external)) t)
}.
Theorem generic_material_capture_interpretation copy (origin : generic_copy_origin Σ owner md copy)
 target u external protected (plan : generic_material_capture_plan Σ owner md copy origin external protected) g v root :
 All (generic_material_interpreted_constructor copy origin target u external protected plan g v root)
   (gms_terms _ _ _ _ _ (gmcp_sources _ _ _ _ _ _ _ plan)).
Proof.
 eapply All_impl; [exact (generic_material_constructors_capture Σ owner md copy origin
   target u external protected plan)|].
 intros t certificate. constructor.
 exact (nested_head_alias_certificate_interpretation (gco_context _ _ _ _ origin)
   _ _ _ _ _ _ certificate).
Qed.
End Copies.
Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Theorem generic_head_capture_block_interpreted target u (protected : nat -> nat -> bool)
 (policy : generic_head_binding_policy Σ owner md) g v (roots : nat -> nat -> ZFSet) :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ bindings mask,
      (capture_prune (gco_context _ _ _ _ origin)
         (generic_head_capture_roots Σ owner md entry.2 origin bindings) (protected entry.1) = Some mask) *
      All2 (generic_head_interpreted_constructor Σ owner md entry.2 origin
        (mkInd target (#|md.(ind_bodies)| + entry.1)) u mask bindings g v (roots entry.1))
        (gco_body _ _ _ _ origin).(ind_ctors) entry.2.(nncopy_constructors))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros scopes positive.
 destruct (generic_head_capture_block Σ wfΣ owner md target u protected policy scopes positive)
   as [expanded [numbered [[sources numbering] plans]]].
 exists expanded, numbered. split; [now split|].
 eapply All_impl; [exact plans|]. intros entry [origin [bindings [mask computed constructors]]].
 exists origin, bindings, mask. split; [exact computed|].
 now apply (generic_head_capture_interpretation Σ owner md entry.2 origin _ _ _ _ (protected entry.1)).
Qed.
End Blocks.
End ModelGenericHeadCaptures.
