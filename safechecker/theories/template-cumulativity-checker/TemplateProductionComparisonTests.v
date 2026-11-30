(** Execution certificates for the production cumulative and uniformity
    adapters; reference-reader regressions alone do not exercise these paths. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionCumul TemplateDirectConversionModel
 TemplateUniformityPrimitives.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
 UntypedLazyDeltaTests UntypedRecursiveTests UntypedNativeBytes UntypedOpaqueTests.
From Partial Require Import Util Partial PFix.
Import ListNotations.

Example production_cumulative_identical_types :
 direct_backend_cumul recursive_declarations template_exact_universes []
 (Ast.tSort Sort.type0) (Ast.tSort Sort.type0) ↦ Some (Some cumul_conv).
Proof. apply hasdef_ret. Qed.

Definition production_product body := Ast.tProd ld_name (Ast.tSort Sort.type0) body.
Definition production_left := production_product (Ast.tApp ld_f [Ast.tSort Sort.type0]).
Definition production_right := production_product
  (Ast.tApp ld_f [Ast.tApp (Ast.tLambda ld_name (Ast.tSort Sort.type0) (Ast.tRel 0))
    [Ast.tSort Sort.type0]]).

Lemma production_product_converts :
 infer_template_backend_conversion recursive_declarations template_exact_universes []
 production_left production_right ↦ Some true.
Proof.
 change (native_opaque_conversion recursive_declarations template_exact_universes []
   production_left production_right ↦ Some true).
 cbv [production_left production_right production_product recursive_declarations].
 test_opaque_delta_step.
Qed.

Example production_cumulative_probes_before_heads :
 direct_backend_cumul recursive_declarations template_exact_universes []
 production_left production_right ↦ Some (Some cumul_conv).
Proof.
 unfold direct_backend_cumul.
 assert (different : eqb_template_term production_left production_right = false)
   by (vm_compute; reflexivity).
 rewrite different. unfold template_cumul_policy_with.
 lazymatch goal with |- computational_pfix ?body ?query ↦ ?result =>
   apply (proj1 (computational_pfix_graph_iff body query result)) end.
 apply orec_returns_graph.
 eapply template_cumul_policy_accept with (answer := true).
 - exact production_product_converts.
 - reflexivity.
Qed.

Example production_uniformity_uses_recursive_comparison :
 nested_typed_uniform_with
   (nested_completed_reader recursive_declarations template_exact_universes) []
   [production_left] [production_right] ↦ Some true.
Proof.
 cbn [nested_typed_uniform_with].
 eapply hasdef_bind; [exact production_product_converts|].
 cbn [nested_typed_uniform_with]. apply hasdef_ret.
Qed.

(** An unavailable speculative answer resumes the existing cumulative cases. *)
Definition unknown_cumulative_runner (q : template_split_request) :
 partial (template_split_response q) :=
 match q as request return partial (template_split_response request) with
 | split_local (request_whnf Γ t) => p_ret (Some t)
 | split_local (request_sort Γ t) => p_ret None
 | split_local (request_infer Γ t) => p_ret None
 | split_local (request_compare Γ A s t u) => p_ret None
 | split_local (request_neutral Γ t u) => p_ret None
 | split_compare Γ A s Δ B r t u => p_ret None
 | split_neutral Γ Δ t u => p_ret None
 end.

Example unknown_cumulative_probe_falls_back :
 template_cumul_policy_with template_exact_universes unknown_cumulative_runner true []
 (Ast.tSort Sort.type0) (Ast.tSort Sort.type0) ↦ Some (Some cumul_conv).
Proof.
 unfold template_cumul_policy_with.
 lazymatch goal with |- computational_pfix ?body ?query ↦ ?result =>
   apply (proj1 (computational_pfix_graph_iff body query result)) end.
 apply orec_returns_graph.
 eapply template_cumul_policy_unknown.
 - apply hasdef_ret.
 - lazymatch goal with
   | |- orec_returns ?body ?tree ?answer =>
     let reduced := eval vm_compute in tree in
     change (orec_returns body reduced answer)
   end.
   repeat constructor.
Qed.
