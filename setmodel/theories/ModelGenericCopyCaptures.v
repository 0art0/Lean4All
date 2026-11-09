(* Distributed under the terms of the MIT license. *)
(** Generic constructor capture preserves interpretation of the entire residual
    telescope. Both sides use the same global semantic environment; translation
    of symbolic heads remains a separate obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelCapturePruning
 NestedCapturePruning NestedExpansionNumbering NestedGenericPositivity NestedGenericExpansion
 NestedGenericCaptureInstance NestedGenericCopyCaptures.
From Stdlib Require Import ssreflect ssrbool.
Module ModelGenericCopyCaptures (Import Z : IZFU).
Include ModelCapturePruning.ModelCapturePruning Z.
Import M.
Set Default Goal Selector "!".

Lemma generic_capture_instance_interpretation mask Γ u nrec args container body abstracted g v env :
 generic_capture_instance_certificate mask Γ u nrec args container body abstracted ->
 interp g v env (nested_generic_constructor_instance u nrec args container body abstracted) ≡
 interp g v (capture_environment mask env)
   (nested_generic_constructor_instance u nrec (map (capture_term mask) args) container body abstracted).
Proof.
 intros [[[context_scope term_scope] restored] commutes].
 refine (match commutes in _ = compressed return
   interp g v env (nested_generic_constructor_instance u nrec args container body abstracted) ≡
   interp g v (capture_environment mask env) compressed with eq_refl => _ end).
 refine (match restored in _ = original return
   interp g v env original ≡ interp g v (capture_environment mask env)
     (capture_term mask (nested_generic_constructor_instance u nrec args container body abstracted)) with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask)
   (capture_term mask (nested_generic_constructor_instance u nrec args container body abstracted)) env).
Qed.

Section Copies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Record generic_copy_interpreted_constructor copy
 (origin : generic_copy_origin Σ owner md copy) mask g v env cd child := {
 gci_abstracted : term;
 gci_abstraction : generic_copy_abstraction Σ owner md copy origin cd gci_abstracted;
 gci_expansion : generic_copy_child_expansion Σ owner md copy origin child gci_abstracted;
 gci_interpretation :
   interp g v env (nested_generic_constructor_instance copy.(nncopy_instance)
     (gco_uniform _ _ _ _ origin) copy.(nncopy_arguments)
     (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) gci_abstracted) ≡
   interp g v (capture_environment mask env)
     (nested_generic_constructor_instance copy.(nncopy_instance) (gco_uniform _ _ _ _ origin)
       (map (capture_term mask) copy.(nncopy_arguments))
       (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) gci_abstracted)
}.
Theorem generic_copy_capture_interpretation copy
 (origin : generic_copy_origin Σ owner md copy) protected mask g v env :
 capture_prune (gco_context _ _ _ _ origin) (firstn (gco_uniform _ _ _ _ origin) copy.(nncopy_arguments)) protected = Some mask ->
 All2 (generic_copy_interpreted_constructor copy origin mask g v env)
   (gco_body _ _ _ _ origin).(ind_ctors) copy.(nncopy_constructors).
Proof.
 intro computed. pose proof (generic_copy_capture_correct Σ owner md copy origin _ _ computed) as captures.
 eapply All2_impl; [exact captures|]. intros cd child [abstracted [[abstraction expansion] certificate]].
 refine (@Build_generic_copy_interpreted_constructor copy origin mask g v env cd child
   abstracted abstraction expansion _).
 eapply generic_capture_instance_interpretation. exact certificate.
Qed.
End Copies.

Section Block.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (owner : kername) (md : mutual_inductive_body).
Theorem generic_capture_block_interpreted (protected : nat -> nat -> bool) g v
 (envs : nat -> nat -> ZFSet) :
 All (fun source => closedn 0 source.2.(cstr_type)) (nested_block_constructor_sources md) ->
 generic_block_positive Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => generic_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => ∑ origin : generic_copy_origin Σ owner md entry.2, ∑ mask,
      (capture_prune (gco_context _ _ _ _ origin) (firstn (gco_uniform _ _ _ _ origin) entry.2.(nncopy_arguments)) (protected entry.1) = Some mask) *
      All2 (generic_copy_interpreted_constructor Σ owner md entry.2 origin mask g v (envs entry.1))
        (gco_body _ _ _ _ origin).(ind_ctors) entry.2.(nncopy_constructors))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros scopes positive.
 destruct (generic_capture_block Σ wfΣ owner md protected scopes positive)
   as [expanded [numbered [[sources numbering] captures]]].
 exists expanded, numbered. split; [now split|].
 eapply All_impl; [exact captures|]. intros entry [origin [mask [computed certificate]]].
 exists origin, mask. split; [exact computed|]. now eapply generic_copy_capture_interpretation.
Qed.
End Block.
End ModelGenericCopyCaptures.
