(* Distributed under the terms of the MIT license. *)
(** A marked WHNF request aborts even without a termination certificate for
    the machine or its body. Positive heights retain the original request. *)
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedOpaqueConversion
  UntypedConversionGraph UntypedRecursiveTests UntypedNativeBytes.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionRequestGuard.
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts TemplateConversionDeltaFocus
  TemplateConversionDeltaFree TemplateConversionStructuralArguments TemplateConversionLazyDelta
  TemplateConversionLazyHead TemplateConversionLazyDeltaBackend.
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

(** Build finite execution witnesses for the native argument probes. *)
Lemma test_opaque_expose_sort ds uv (backend : template_split_driver ds uv) ctx s :
  @TemplateDeltaFree.expose ds uv backend ctx (tSort s) ↦ Some (tSort s).
Proof.
  unfold TemplateDeltaFree.expose, TemplateDeltaFree.run.
  apply (proj1 (@computational_pfix_graph_iff template_request template_response
    (@TemplateDeltaFree.step ds uv backend) (request_whnf ctx (tSort s))
    (Some (tSort s)))). constructor.
Qed.

Ltac test_opaque_partial :=
  lazymatch goal with |- ?p ↦ ?answer =>
    let reduced := eval cbn [template_backend_conversion_probe template_backend_driver
      template_completed_backend template_reference_backend
      opaque_argument_probe opaque_nested_probe opaque_structural_probe
      opaque_base_probe opaque_frontend_probe opaque_reference_probe opaque_positive_probe
      argument_share RequestGuard.run TemplateDeltaFree.expose TemplateDeltaFree.run TemplateStructuralArguments.run
      TemplateStructuralArguments.compare TemplateLazyDelta.positive_or_else
      TemplateLazyHead.arguments_only TemplateLazyHead.probe_reference
      TemplateLazyHead.probe_head TemplateLazyHead.probe_argument
      TemplateLazyDelta.arguments mkApps app fst snd] in p in
    change (reduced ↦ answer); test_opaque_computation
  end
with test_opaque_computation :=
  lazymatch goal with
  | |- p_ret ?v ↦ _ => exact (hasdef_ret _ v)
  | |- @p_bind _ _ ?p ?next ↦ _ =>
    eapply hasdef_bind; [test_opaque_partial | cbn beta iota zeta; test_opaque_partial]
  | |- (if ?b then ?yes else ?no) ↦ ?answer =>
    let decision := eval vm_compute in b in
    change ((if decision then yes else no) ↦ answer);
    cbn beta iota zeta; test_opaque_partial
  | |- @UntypedRecursivePolicy.probe_with ?ds ?uv ?be ?comp ?ctx ?t ?u ↦ ?answer =>
      let left := eval vm_compute in (Untyped.template_relevance ds ctx t) in
      let right := eval vm_compute in (Untyped.template_relevance ds ctx u) in
      let disjoint := eval vm_compute in (template_native_disjoint t u) in
      let selected := eval vm_compute in
        (@template_backend_execute_selected ds uv be (split_local (request_whnf ctx t)) ||
         @template_backend_execute_selected ds uv be (split_local (request_whnf ctx u))) in
      change ((if disjoint then p_ret None else
        match left, right with
        | Some Relevant, Some Relevant =>
          if selected then TemplateLazyHead.arguments_only ds uv comp ctx t u
          else @TemplateLazyHead.run ds uv be comp ctx t u
        | _, _ => p_ret None end) ↦ answer);
      cbn beta iota zeta; test_opaque_partial
  | |- TemplateLazyHead.arguments_only _ _ _ _ _ _ ↦ _ =>
      unfold TemplateLazyHead.arguments_only; test_opaque_computation
  | |- TemplateLazyDeltaBackend.argument_state ?ctx _ _ ↦ _ =>
      exact (hasdef_ret _ (Some (ctx, ctx)))
  | |- TemplateStructuralArguments.compare ?ds ?uv ?ref ?t ?ctx ?u ↦ ?answer =>
      let t' := eval vm_compute in t in
      let u' := eval vm_compute in u in
      change (TemplateStructuralArguments.compare ds uv ref t' ctx u' ↦ answer);
      progress cbn [TemplateStructuralArguments.compare]; test_opaque_partial
  | |- TemplateLazyDelta.compare ?ref ?same ?head ?arg ?t ?state ?u ↦ ?answer =>
      let t' := eval vm_compute in t in
      let u' := eval vm_compute in u in
      change (TemplateLazyDelta.compare ref same head arg t' state u' ↦ answer);
      progress cbn [TemplateLazyDelta.compare]; test_opaque_partial
  | |- TemplateLazyDelta.positive_or_else _ _ ↦ _ =>
      unfold TemplateLazyDelta.positive_or_else; test_opaque_computation
  | |- TemplateLazyHead.probe_head _ _ _ _ ↦ _ =>
      unfold TemplateLazyHead.probe_head; cbn beta iota zeta delta [fst]; test_opaque_computation
  | |- TemplateLazyHead.probe_argument _ _ _ ↦ _ =>
      unfold TemplateLazyHead.probe_argument; test_opaque_computation
  | |- TemplateLazyHead.probe_reference _ _ _ _ ↦ _ =>
      unfold TemplateLazyHead.probe_reference; cbn beta iota zeta delta [fst snd]; test_opaque_partial
  | |- TemplateLazyDeltaBackend.head_state ?ds ?ctx ?f ?g ↦ ?answer =>
      let h := eval vm_compute in (TemplateLazyDeltaBackend.head_relevance ds f) in
      change ((match h with Some Irrelevant => p_ret None | _ => p_ret (Some ctx) end) ↦ answer);
      cbn beta iota zeta; test_opaque_computation
  | |- @TemplateDeltaFree.expose ?ds ?uv ?be ?ctx ?t ↦ ?answer =>
      let exposed := eval cbv beta iota zeta delta [TemplateDeltaFocus.plug] in t in
      lazymatch exposed with
      | tSort ?s => exact (test_opaque_expose_sort ds uv be ctx s)
      | _ => unfold TemplateDeltaFree.expose, TemplateDeltaFree.run; test_opaque_computation
      end
  | |- opaque_nested_probe _ _ _ _ _ ↦ _ =>
      unfold opaque_nested_probe, opaque_positive_probe; test_opaque_computation
  | |- opaque_base_probe _ _ _ _ _ ↦ _ =>
      unfold opaque_base_probe, opaque_positive_probe; test_opaque_computation
  | |- opaque_reference_probe _ _ _ _ _ ↦ _ =>
      unfold opaque_reference_probe, opaque_positive_probe; test_opaque_computation
  | |- RequestGuard.run _ _ _ ↦ _ =>
      unfold RequestGuard.run; test_opaque_computation
  | |- TemplateLazyHead.run _ _ _ _ _ _ ↦ _ => unfold TemplateLazyHead.run; test_opaque_partial
  | |- @computational_pfix ?Q ?R ?body ?query ↦ ?answer =>
      apply (proj1 (@computational_pfix_graph_iff Q R body query answer));
      unfold graph; test_opaque_graph
  | |- ?p ↦ ?answer => let head := eval hnf in p in
      progress change (head ↦ answer); test_opaque_computation
  end
with test_opaque_graph :=
  lazymatch goal with
  | |- @orec_graph ?Q ?R ?body ?query ?tree ?answer =>
    let head := eval hnf in tree in
    change (@orec_graph Q R body query head answer);
    lazymatch head with
    | @o_ret _ _ _ ?v => exact (@ret_graph Q R body query v)
    | @o_rec _ _ _ ?q ?k =>
      eapply (@rec_graph Q R body query q k); [test_opaque_graph | cbn beta iota zeta; test_opaque_graph]
    | @o_grd _ _ _ ?P ?next =>
      lazymatch P with
      | defined ?p =>
        let completed := constr:(ltac:(eexists; test_opaque_partial) : {v : _ & p ↦ v}) in
        let result := eval cbv beta iota zeta delta [projT1] in (projT1 completed) in
        let result_evidence := eval cbv beta iota zeta delta [projT2] in (projT2 completed) in
        let evidence := fresh "evidence" in
        let ready := fresh "ready" in
        let observed := fresh "observed" in
        assert (evidence : p ↦ result) by exact result_evidence;
        pose proof (proj1 evidence) as ready;
        pose proof (proj2 evidence ready) as observed;
        refine (@grd_graph Q R body query P next answer ready _);
        cbn beta iota zeta;
        try rewrite observed;
        clear evidence observed;
        cbn beta iota zeta; test_opaque_graph
      end
    | _ => fail 0 "Expected a recursive operation"
    end
  end.

Ltac test_production_conversion :=
  unfold native_opaque_conversion, native_recursive_conversion, native_recursive_run;
  test_opaque_partial.
