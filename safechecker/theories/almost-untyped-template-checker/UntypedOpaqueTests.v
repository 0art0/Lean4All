From MetaRocq.UntypedSafeChecker Require Import UntypedNativeBytes.
(* Distributed under the terms of the MIT license. *)
(** A marked WHNF request aborts even without a termination certificate for
    the machine or its body. Positive heights retain the original request. *)
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedOpaqueConversion
  UntypedConversionGraph UntypedRecursiveTests.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionRequestGuard.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
Set Default Goal Selector "!".

Example marked_whnf_is_aborted declarations
    (code : forall q, orec untyped_request untyped_response (untyped_response q))
    Γ kn u cb value :
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb) ->
  cb.(Ast.Env.cst_body) = Some value -> cb.(Ast.Env.cst_height) = 0 ->
  RequestGuard.run code (opaque_request_allowed declarations)
    (untyped_local (request_whnf Γ (Ast.tConst kn u))) ↦ None.
Proof.
  intros lookup body height.
  apply computational_pfix_graph_iff.
  unfold graph, RequestGuard.step, opaque_request_allowed, opaque_local_allowed.
  rewrite lookup, body, height. constructor.
Qed.

Example positive_height_whnf_is_unmodified declarations
    (code : forall q, orec untyped_request untyped_response (untyped_response q))
    Γ kn u cb value height :
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb) ->
  cb.(Ast.Env.cst_body) = Some value -> cb.(Ast.Env.cst_height) = S height ->
  RequestGuard.step code (opaque_request_allowed declarations)
    (untyped_local (request_whnf Γ (Ast.tConst kn u))) =
  RequestGuard.lift (code (untyped_local (request_whnf Γ (Ast.tConst kn u)))).
Proof.
  intros lookup body priority.
  unfold RequestGuard.step, opaque_request_allowed, opaque_local_allowed.
  now rewrite lookup, body, priority.
Qed.

(** Existing finite execution fixtures can use the new public entry while
    retaining their generic recursive-machine certificates. *)
Ltac test_opaque_delta_step :=
  lazymatch goal with
  | |- native_opaque_conversion _ _ _ _ _ ↦ _ =>
      unfold native_opaque_conversion, native_recursive_conversion;
      apply native_recursive_graph_value; recursive_graph
  | |- opaque_conversion _ _ _ _ _ ↦ _ =>
      unfold opaque_conversion, untyped_recursive_conversion_with;
      apply untyped_recursive_graph_value_with; recursive_graph
  end.
