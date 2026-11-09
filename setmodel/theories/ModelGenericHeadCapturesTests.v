(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelGenericHeadCaptures
 NestedHeadCaptureSupport NestedGenericHeadCaptures NestedGenericHeadCapturesTests
 NestedCapturePruningTests NestedMutualSyntaxTests NestedMutualDeclarationsTests.
Module ModelGenericHeadCapturesTests (Import Z : IZFU).
Include ModelGenericHeadCaptures.ModelGenericHeadCaptures Z.
Import M.
Lemma ngh_hidden_head_interpretation g v root :
 interp (nested_head_aliases g root (nested_head_lookup
   (generic_copy_head_bindings ngh_copy ngh_target [] [false;true;false] ngh_external))) v root
   (generic_head_copy_instance ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_abstracted) ≡
 interp g v (capture_environment [false;true;false] root)
   (tProd nm_name Sort.type0 Sort.type0 (tInd ngh_parent_target [] [tRel 0]) (tInd ngh_target [] [tRel 1])).
Proof.
 refine (match ngh_compiled_constructor in _ = compiled return
   interp (nested_head_aliases g root (nested_head_lookup
     (generic_copy_head_bindings ngh_copy ngh_target [] [false;true;false] ngh_external))) v root
     (generic_head_copy_instance ngh_env nm_source nmd_rose ngh_copy ngh_origin ngh_abstracted) ≡
   interp g v (capture_environment [false;true;false] root) compiled with eq_refl => _ end).
 apply (nested_head_alias_certificate_interpretation cp_context).
 exact (generic_head_instance_capture_correct ngh_env nm_source nmd_rose ngh_copy ngh_origin
   ngh_target [] [false;true;false] ngh_external (fun _ => false) ngh_abstracted eq_refl ngh_hidden_capture_required).
Qed.
End ModelGenericHeadCapturesTests.
