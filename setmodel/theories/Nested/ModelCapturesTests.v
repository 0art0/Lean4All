(* Distributed under the terms of the MIT license. *)
(** A constructor-shaped fixture uses its captured type both as a field domain
    and as a result index. This tests capture interpretation, not source typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelCopyCaptures
 NestedCapturePruning NestedCapturePruningTests NestedCaptureOpening NestedCopyCapturesTests.
Definition ncc_indexed_constructor :=
 tProd cp_name Sort.type0 Sort.type0 (tRel 0) (tInd ncc_marker [] [tRel 1]).
Example ncc_constructor_capture :
 capture_instance_certificate [false;true;false] cp_context [] [tRel 1] ncc_indexed_constructor.
Proof. repeat split; reflexivity. Qed.

Module ModelCopyCapturesTests (Import Z : IZFU).
Module Import C := ModelCopyCaptures.ModelCopyCaptures Z.
Import M.
Example ncc_constructor_interpretation g v env :
 interp g v env (nested_constructor_instance [] [tRel 1] ncc_indexed_constructor) ≡
 interp g v (capture_environment [false;true;false] env)
   (nested_constructor_instance [] [tRel 0] ncc_indexed_constructor).
Proof.
 exact (capture_instance_interpretation _ _ _ _ _ g v env ncc_constructor_capture).
Qed.
End ModelCopyCapturesTests.

(* ---- run 211: merged from ModelGenericCopyCapturesTests.v ---- *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelGenericCopyCaptures
 NestedGenericPositivity NestedGenericCopyCapturesTests NestedUniformInstantiationTests.
Module ModelGenericCopyCapturesTests (Import Z : IZFU).
Include ModelGenericCopyCaptures.ModelGenericCopyCaptures Z.
Import M.
Example ngc_interpretation_without_suffix_capture g v env :
 interp g v env (nested_generic_constructor_instance [] 1 ngc_suffix_args
   ngc_container ngc_body nui_source) ≡
 interp g v (capture_environment [false;true;false] env)
   (nested_generic_constructor_instance [] 1 [tRel 0;tRel 0]
     ngc_container ngc_body nui_source).
Proof.
 eapply generic_capture_instance_interpretation. exact ngc_uncaptured_suffix_certificate.
Qed.
End ModelGenericCopyCapturesTests.

(* ---- run 211: merged from ModelGenericHeadCapturesTests.v ---- *)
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
