(* Distributed under the terms of the MIT license. *)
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
