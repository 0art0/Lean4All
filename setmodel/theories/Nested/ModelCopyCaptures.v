(* Distributed under the terms of the MIT license. *)
(** Interpretation of each instantiated constructor is unchanged by its
    computed capture plan. Global-head translation and typing preservation are
    separate: both sides use the same global semantic environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelCapturePruning
 NestedCapturePruning NestedCaptureOpening NestedPositivityExpansion NestedExpansionNumbering NestedCopyCaptures.
From Stdlib Require Import ssreflect ssrbool.
Module ModelCopyCaptures (Import Z : IZFU).
Include ModelCapturePruning.ModelCapturePruning Z.
Import M.
Set Default Goal Selector "!".

Lemma capture_instance_interpretation mask Γ u parameters abstracted g v env :
 capture_instance_certificate mask Γ u parameters abstracted ->
 interp g v env (nested_constructor_instance u parameters abstracted) ≡
 interp g v (capture_environment mask env)
   (nested_constructor_instance u (map (capture_term mask) parameters) abstracted).
Proof.
 intros [[[context_scope term_scope] restored] commutes].
 refine (match commutes in _ = compressed return
   interp g v env (nested_constructor_instance u parameters abstracted) ≡
   interp g v (capture_environment mask env) compressed with eq_refl => _ end).
 refine (match restored in _ = original return
   interp g v env original ≡ interp g v (capture_environment mask env)
     (capture_term mask (nested_constructor_instance u parameters abstracted)) with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask)
   (capture_term mask (nested_constructor_instance u parameters abstracted)) env).
Qed.

Section Copies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body).
Record nested_copy_interpreted_constructor copy
 (origin : nested_copy_origin Σ owner md copy) mask g v env cd child := {
 nci_abstracted : term;
 nci_abstraction : nested_copy_abstraction Σ owner md copy origin cd nci_abstracted;
 nci_expansion : nested_copy_child_expansion Σ owner md copy origin child nci_abstracted;
 nci_interpretation :
   interp g v env (nested_constructor_instance copy.(nncopy_instance)
     (firstn (nco_block _ _ _ _ origin).(ind_npars) copy.(nncopy_arguments)) nci_abstracted) ≡
   interp g v (capture_environment mask env)
     (nested_constructor_instance copy.(nncopy_instance)
       (map (capture_term mask) (firstn (nco_block _ _ _ _ origin).(ind_npars) copy.(nncopy_arguments))) nci_abstracted)
}.
Theorem nested_copy_capture_interpretation copy
 (origin : nested_copy_origin Σ owner md copy) protected mask g v env :
 capture_prune (nco_context _ _ _ _ origin) copy.(nncopy_arguments) protected = Some mask ->
 All2 (nested_copy_interpreted_constructor copy origin mask g v env)
   (nco_body _ _ _ _ origin).(ind_ctors) copy.(nncopy_constructors).
Proof.
 intro computed. pose proof (nested_copy_capture_correct Σ owner md copy origin _ _ computed) as captures.
 eapply All2_impl; [exact captures|]. intros cd child [abstracted [[abstraction expansion] certificate]].
 refine (@Build_nested_copy_interpreted_constructor copy origin mask g v env cd child
   abstracted abstraction expansion _).
 exact (capture_instance_interpretation _ _ _ _ _ _ _ _ certificate).
Qed.
End Copies.

Section CheckedBlock.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (base : global_env) (wfbase : wf base) (owner : kername) (md : mutual_inductive_body).
Let Σ := (base,md.(ind_universes)).
Theorem nested_capture_checked_block_interpreted (protected : nat -> nat -> bool) g v
 (envs : nat -> nat -> ZFSet) :
 fresh_global owner base.(declarations) -> on_udecl base.(universes) md.(ind_universes) ->
 on_inductive (lift_typing typing) Σ owner md ->
 ∑ expanded numbered,
   (All2 (fun source c => nested_container_expansion Σ owner md [] []
      (mkInd owner source.1) (abstract_ind_instance md) source.2.(cstr_type) c)
      (nested_block_constructor_sources md) expanded *
    nested_constructors_numbering [] 0 expanded numbered *
    All (fun entry => ∑ origin : nested_copy_origin Σ owner md entry.2, ∑ mask,
      (capture_prune (nco_context _ _ _ _ origin) entry.2.(nncopy_arguments) (protected entry.1) = Some mask) *
      All2 (nested_copy_interpreted_constructor Σ owner md entry.2 origin mask g v (envs entry.1))
        (nco_body _ _ _ _ origin).(ind_ctors) entry.2.(nncopy_constructors))
      (nested_numbered_constructors_copies numbered))%type.
Proof.
 intros fresh universes checked.
 destruct (nested_capture_checked_block base wfbase owner md protected fresh universes checked)
   as [expanded [numbered [[sources numbering] captures]]].
 exists expanded, numbered. split; [now split|].
 eapply All_impl; [exact captures|]. intros entry [origin [mask [computed certificate]]].
 exists origin, mask. split; [exact computed|]. now eapply nested_copy_capture_interpretation.
Qed.
End CheckedBlock.
End ModelCopyCaptures.
