(* Distributed under the terms of the MIT license. *)
(** Structural argument speculation crosses arbitrary lambda/application
    nesting. Reductions at leaves retain an independent certified comparator. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionLazyHead
 TemplateConversionLazyHeadTestFixtures TemplateConversionTestFixtures
 TemplateDirectConversionModel TemplateConversionTwoContexts TemplateStaged
 TemplateConversionStructuralArguments TemplateConversionLazyHeadGraph
 TemplateConversionDeltaFocusStrictNext TemplateConversionDeltaFree
 TemplateConversionPartial TemplateConversionLazyDelta.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
 UntypedRecursiveTests UntypedNestedArgumentFixtures UntypedOpaqueTests.
From Partial Require Import Util Partial PFix.
Import ListNotations.
Local Open Scope string_scope.
Module N := NestedArgumentFixture.
Ltac nested_base :=
 unfold untyped_recursive_base_conversion, untyped_recursive_conversion_with;
 apply untyped_recursive_graph_value_with; recursive_graph.
Ltac nested_public := apply untyped_recursive_graph_value; recursive_graph.

(** An eager fallback cannot read either function body in this fixture. *)
Example frontend_argument_loop_cannot_certify_lambda_argument :
 TemplateLazyHead.run N.routing_environment template_exact_universes
  (untyped_frontend_conversion N.routing_environment template_exact_universes) []
  (N.outer N.value) (N.outer N.alias) ↦ None.
Proof. paired_loop_exec recursive_leaf. Qed.

Example previous_recursive_policy_cannot_certify_lambda_argument :
 untyped_recursive_base_conversion N.routing_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ None.
Proof. nested_base. Qed.

Example recursive_argument_loop_accepts_without_either_function_body :
 TemplateLazyHead.run N.routing_environment template_exact_universes
  (untyped_recursive_base_conversion N.routing_environment template_exact_universes) []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. paired_loop_exec recursive_leaf. Qed.

Example public_lambda_inside_argument_uses_recursive_argument_policy :
 untyped_conversion N.routing_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. nested_public. Qed.

Example dependent_lambda_inside_argument :
 untyped_conversion N.routing_environment template_exact_universes []
  (N.dependent N.dependent_value) (N.dependent N.dependent_alias) ↦ Some true.
Proof. nested_public. Qed.

Example matching_universe_instances_preserve_recursive_argument_probe :
 TemplateLazyHead.run N.polymorphic_environment template_exact_universes
  (untyped_recursive_base_conversion N.polymorphic_environment template_exact_universes) []
  (N.universe_outer N.instance0 N.value) (N.universe_outer N.instance0 N.alias) ↦ Some true.
Proof. paired_loop_exec recursive_leaf. Qed.

Example different_instances_require_head_fallback :
 TemplateLazyHead.arguments_only N.polymorphic_environment template_exact_universes
  (untyped_recursive_base_conversion N.polymorphic_environment template_exact_universes) []
  (N.universe_outer N.instance0 N.value) (N.universe_outer N.instance1 N.alias) ↦ None.
Proof. paired_loop_probe recursive_leaf. Qed.

(** The valid environment has ordinary typed constant bodies, checked in the
    separate source-test module. Both public and retained reference agree. *)
Example valid_lambda_argument_public :
 untyped_conversion N.valid_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. nested_public. Qed.
Example valid_lambda_argument_reference :
 untyped_reference_conversion N.valid_environment template_exact_universes []
  (N.outer N.value) (N.outer N.alias) ↦ Some true.
Proof. apply untyped_graph_value; solve_partial_graph. Qed.
Example valid_dependent_lambda_argument_public :
 untyped_conversion N.valid_environment template_exact_universes []
  (N.dependent N.dependent_value) (N.dependent N.dependent_alias) ↦ Some true.
Proof. nested_public. Qed.
Example negative_arguments_preserve_public_rejection :
 untyped_conversion N.negative_environment template_exact_universes []
  (N.outer N.value) (N.outer N.different_value) ↦ Some false.
Proof. nested_public. Qed.
Example negative_arguments_preserve_reference_rejection :
 untyped_reference_conversion N.negative_environment template_exact_universes []
  (N.outer N.value) (N.outer N.different_value) ↦ Some false.
Proof. apply untyped_graph_value; solve_partial_graph. Qed.

(** The former two-boundary limit is now traversed structurally. *)
Example two_argument_boundaries_use_structural_recursion :
 untyped_conversion N.routing_environment template_exact_universes []
  (N.deeper N.value) (N.deeper N.alias) ↦ Some true.
Proof. nested_public. Qed.

(** The family is deliberately ill-formed as an environment-routing fixture:
    missing enclosing function bodies make eager fallback observable. The
    theorem quantifies over all depths rather than testing a larger fixed
    collection of oracle layers. *)
Fixpoint structural_nesting depth argument :=
 match depth with
 | 0 => N.inner argument
 | S depth => tApp N.h [tLambda N.na N.value (structural_nesting depth argument)]
 end.

Lemma routing_sort_expose Γ :
 TemplateDeltaFree.expose N.routing_environment template_exact_universes Γ N.value ↦ Some N.value.
Proof.
 unfold TemplateDeltaFree.expose, TemplateDeltaFree.run.
 apply (proj1 (@computational_pfix_graph_iff template_request template_response
   (TemplateDeltaFree.step N.routing_environment template_exact_universes)
   (request_whnf Γ N.value) (Some N.value))). constructor.
Qed.

Lemma routing_loop_alias argument Γ :
 TemplateLazyHead.run N.routing_environment template_exact_universes argument Γ
   N.value N.alias ↦ Some true.
Proof.
 unfold TemplateLazyHead.run.
 apply (proj1 (@computational_pfix_graph_iff TemplateLazyHead.query TemplateLazyHead.response
   (TemplateLazyHead.step N.routing_environment template_exact_universes argument)
   (Γ,(N.value,N.alias)) (Some true))).
 eapply TemplateLazyHeadGraph.step_enter with
   (l := N.value) (r := N.alias) (accepted := None).
 - exact (routing_sort_expose Γ).
 - apply TemplateDeltaFree.constants_remain_opaque.
 - vm_compute. reflexivity.
 - change (p_ret (None : option bool) ↦ None). apply hasdef_ret.
 - assert (next : TemplateDeltaStrictNext.next_after_probe N.routing_environment
     template_exact_universes (N.value,N.alias) = Some (N.value,Universes.subst_instance [] N.value))
      by (vm_compute; reflexivity).
   rewrite next.
   eapply TemplateLazyHeadGraph.step_shortcut with
     (l:=N.value) (r:=Universes.subst_instance [] N.value).
   + apply routing_sort_expose.
   + unfold TemplateDeltaFree.expose, TemplateDeltaFree.run.
     apply (proj1 (@computational_pfix_graph_iff template_request template_response
       (TemplateDeltaFree.step N.routing_environment template_exact_universes)
       (request_whnf Γ (Universes.subst_instance [] N.value))
       (Some (Universes.subst_instance [] N.value)))). constructor.
   + vm_compute. reflexivity.
Qed.

Lemma routing_base_alias Γ :
 untyped_recursive_base_conversion N.routing_environment template_exact_universes Γ
   N.value N.alias ↦ Some true.
Proof.
 unfold untyped_recursive_base_conversion, untyped_recursive_conversion_with.
 apply untyped_recursive_graph_value_with.
 eapply recursive_enter_with with (observed := Some true).
 - vm_compute. reflexivity.
 - apply hasdef_ret.
 - change (TemplateLazyHead.run N.routing_environment template_exact_universes
     (untyped_frontend_conversion N.routing_environment template_exact_universes) Γ
       N.value N.alias ↦ Some true).
   apply routing_loop_alias.
 - reflexivity.
Qed.

Lemma structural_nesting_with_reference reference
 (leaf : forall Γ, reference Γ N.value N.alias ↦ Some true) depth Γ :
 TemplateStructuralArguments.run N.routing_environment template_exact_universes reference Γ
  (structural_nesting depth N.value) (structural_nesting depth N.alias) ↦ Some true.
Proof.
 unfold TemplateStructuralArguments.run.
 revert Γ. induction depth as [|depth ih]; intro Γ.
 - cbn [structural_nesting TemplateStructuralArguments.compare].
   paired_loop_probe ltac:(apply leaf).
 - cbn [structural_nesting TemplateStructuralArguments.compare].
   paired_loop_probe ltac:(first [apply ih|apply leaf]).
Qed.

Lemma structural_argument_policy_at_every_depth depth Γ :
 untyped_structural_argument_conversion N.routing_environment template_exact_universes Γ
  (structural_nesting depth N.value) (structural_nesting depth N.alias) ↦ Some true.
Proof.
 unfold untyped_structural_argument_conversion.
 apply structural_nesting_with_reference. exact routing_base_alias.
Qed.

Lemma structural_binder_at_every_depth depth Γ :
 untyped_structural_argument_conversion N.routing_environment template_exact_universes Γ
  (tLambda N.na N.value (structural_nesting depth N.value))
  (tLambda N.na N.value (structural_nesting depth N.alias)) ↦ Some true.
Proof.
 change (TemplateLazyDelta.positive_or_else
  (untyped_structural_argument_conversion N.routing_environment template_exact_universes
    (Ast.Env.vass N.na N.value :: Γ)
    (structural_nesting depth N.value) (structural_nesting depth N.alias))
  (fun _ => untyped_recursive_base_conversion N.routing_environment template_exact_universes Γ
    (tLambda N.na N.value (structural_nesting depth N.value))
    (tLambda N.na N.value (structural_nesting depth N.alias))) ↦ Some true).
 apply TemplateLazyDelta.positive_or_else_accept.
 apply structural_argument_policy_at_every_depth.
Qed.

Lemma structural_nesting_probe reference depth Γ
 (child : reference Γ
   (tLambda N.na N.value (structural_nesting depth N.value))
   (tLambda N.na N.value (structural_nesting depth N.alias)) ↦ Some true) :
 TemplateLazyHead.arguments_only N.routing_environment template_exact_universes reference Γ
  (structural_nesting (S depth) N.value) (structural_nesting (S depth) N.alias) ↦ Some true.
Proof.
 cbn [structural_nesting].
 unfold TemplateLazyHead.arguments_only.
 lazymatch goal with
 | |- (if ?test then _ else _) ↦ _ =>
   replace test with false by
     (symmetry; vm_compute; repeat match goal with
      | |- (if ?decision then _ else _) = _ => destruct decision
      end; reflexivity)
 end.
 cbn beta iota zeta.
 paired_loop_probe ltac:(exact child).
Qed.

Ltac nested_structural_public inner_depth :=
 apply untyped_recursive_graph_value;
 eapply recursive_enter with (observed := Some true);
 [ vm_compute; reflexivity | apply hasdef_ret | lazymatch goal with
   | |- @UntypedRecursive.probe ?ds ?uv ?backend ?ctx ?t ?u ↦ ?answer =>
     let left_relevance := eval vm_compute in (Untyped.template_relevance ds ctx t) in
     let right_relevance := eval vm_compute in (Untyped.template_relevance ds ctx u) in
     unfold UntypedRecursive.probe, UntypedRecursive.probe_with,
       UntypedRecursivePolicy.probe_with;
     change ((match left_relevance, right_relevance with
       | Some Relevant, Some Relevant => @TemplateLazyHead.run ds uv backend
         (@untyped_structural_argument_conversion ds uv backend) ctx t u
       | _, _ => p_ret None end) ↦ answer);
     cbn beta iota zeta;
     unfold TemplateLazyHead.run;
     lazymatch goal with
     | |- @computational_pfix ?Q ?R ?body ?q ↦ ?result =>
       apply (proj1 (@computational_pfix_graph_iff Q R body q result))
     end;
     paired_loop_exposure ds uv backend ctx t ltac:(fun left_head left_run =>
     paired_loop_exposure ds uv backend ctx u ltac:(fun right_head right_run =>
       eapply TemplateLazyHeadGraph.step_enter with
         (l := left_head) (r := right_head) (accepted := Some true);
       [exact left_run|exact right_run|vm_compute; reflexivity
       |apply (structural_nesting_probe _ inner_depth);
          apply structural_binder_at_every_depth
       |reflexivity]))
   end
 |reflexivity].

Example public_eight_argument_boundaries :
 untyped_conversion N.routing_environment template_exact_universes []
  (structural_nesting 8 N.value) (structural_nesting 8 N.alias) ↦ Some true.
Proof. nested_structural_public 7. Qed.

Example public_sixteen_argument_boundaries :
 untyped_conversion N.routing_environment template_exact_universes []
  (structural_nesting 16 N.value) (structural_nesting 16 N.alias) ↦ Some true.
Proof. nested_structural_public 15. Qed.

Example nested_dependent_binders_preserve_structural_context :
 untyped_conversion N.routing_environment template_exact_universes []
  (tApp N.h [tLambda N.na N.universe
    (tLambda N.na (tRel 0) (structural_nesting 4 N.dependent_value))])
  (tApp N.h [tLambda N.na N.universe
    (tLambda N.na (tRel 0) (structural_nesting 4 N.dependent_alias))]) ↦ Some true.
Proof. nested_public. Qed.

(** Speculative rejection cannot reject a constant function's applications:
    the retained comparator unfolds the function and discards its argument. *)
Example structural_failed_arguments_use_certified_fallback :
 untyped_conversion N.valid_environment template_exact_universes []
  (N.outer N.value) (N.outer N.different_value) ↦ Some true.
Proof. nested_public. Qed.

(** A reduction at a structural leaf returns to the independent comparator.
    In the routing fixture its eager fallback cannot read the missing bodies.
    The corresponding valid terms are still accepted below. *)
Definition reduced_nested_argument argument :=
 tApp N.h [tLambda N.na N.value
   (tLetIn N.na N.value N.universe (N.deeper argument))].

Example reduction_inside_argument_retains_independent_oracle_boundary :
 untyped_conversion N.routing_environment template_exact_universes []
  (reduced_nested_argument N.value) (reduced_nested_argument N.alias) ↦ None.
Proof. nested_public. Qed.

Example reduction_inside_valid_argument_public :
 untyped_conversion N.valid_environment template_exact_universes []
  (reduced_nested_argument N.value) (reduced_nested_argument N.alias) ↦ Some true.
Proof. nested_public. Qed.

Example reduction_inside_valid_argument_reference :
 untyped_reference_conversion N.valid_environment template_exact_universes []
  (reduced_nested_argument N.value) (reduced_nested_argument N.alias) ↦ Some true.
Proof. apply untyped_graph_value; solve_partial_graph. Qed.

Example generic_policy_accepts_structural_argument_oracle :
 untyped_recursive_conversion_with N.routing_environment template_exact_universes
  (untyped_conversion N.routing_environment template_exact_universes) []
  (N.deeper N.value) (N.deeper N.alias) ↦ Some true.
Proof. unfold untyped_recursive_conversion_with.
 apply untyped_recursive_graph_value_with; recursive_graph. Qed.
Example deeper_valid_terms_still_agree :
 untyped_conversion N.valid_environment template_exact_universes []
  (N.deeper N.value) (N.deeper N.alias) ↦ Some true.
Proof. nested_public. Qed.

Example completed_template_entry_uses_structural_argument_policy :
 infer_template_backend_conversion N.routing_environment template_exact_universes []
  (structural_nesting 4 N.value) (structural_nesting 4 N.alias) ↦ Some true.
Proof.
 cbn [infer_template_backend_conversion template_backend_prefer_split
      template_backend_driver template_completed_backend template_reference_backend].
 test_production_conversion.
Qed.

Definition nested_pending_signature : template_mutual_signature :=
 {| signature_finite := Finite; signature_npars := 0; signature_npars_rec := 0;
    signature_params := []; signature_bodies :=
     [{| signature_name := "nested_pending"; signature_indices := [];
         signature_sort := Sort.type0; signature_type := tSort Sort.type0;
         signature_relevance := Relevant |}];
    signature_universes := Monomorphic_ctx; signature_variance := None |}.
Definition nested_pending_declarations :=
 staged_push (MPfile [],"nested_pending") (template_pending nested_pending_signature) (stage_completed N.routing_environment).
Definition nested_pending_environment := staged_completed_view nested_pending_declarations.
Section Pending.
Local Instance nested_pending_backend :
 template_split_backend nested_pending_environment template_exact_universes :=
 staged_split_backend nested_pending_declarations template_exact_universes.
Example pending_template_entry_uses_structural_argument_policy :
 infer_template_backend_conversion nested_pending_environment template_exact_universes []
  (structural_nesting 2 N.value) (structural_nesting 2 N.alias) ↦ Some true.
Proof.
 cbn [infer_template_backend_conversion template_backend_prefer_split
      template_backend_driver nested_pending_backend staged_split_backend template_reference_backend].
 test_production_conversion.
Qed.
End Pending.
