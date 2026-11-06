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
