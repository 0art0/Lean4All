(* Distributed under the terms of the MIT license. *)
(** Exercise the total Boolean API with explicit structural certificates for
    both acceptance and rejection. These metadata fixtures assert positivity
    behavior, not well-formedness of a complete global environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNestedPositivityTests PCUICNestedPositivityIndexedTests.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectPositivity
 TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityTotal
 TemplateNestedPositivityAPI TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import Program.Equality.

Definition nt_api_ctor fields : constructor_body :=
 {| cstr_name := "ctor"; cstr_args := fields; cstr_indices := [];
    cstr_type := it_mkProd_or_LetIn fields Sort.type0 nested_test_self;
    cstr_arity := context_assumptions fields |}.

Definition nt_api_positive : Ast.Env.mutual_inductive_body := ltac:(
 let raw := eval vm_compute in (trans_minductive_body (nested_test_kn "rose")
   (nested_test_block [] (nested_test_body []
     [nt_api_ctor [vass nested_test_name Sort.type0 nested_test_self]]))) in
 lazymatch raw with Some ?md=>exact md end).
Definition nt_api_negative : Ast.Env.mutual_inductive_body := ltac:(
 let raw := eval vm_compute in (trans_minductive_body (nested_test_kn "rose")
   (nested_test_block [] (nested_test_body []
     [nt_api_ctor [vass nested_test_name Sort.type0
       (nested_test_product nested_test_self indexed_unit)]]))) in
 lazymatch raw with Some ?md=>exact md end).

Lemma nt_api_empty_sources kn : nested_sources_accessible [] kn.
Proof. intros depth ind u args md body found opened. discriminate found. Qed.

Ltac nt_api_accessible :=
 repeat match goal with |- Acc _ _ =>
 constructor; intros child descent; dependent destruction descent;
 cbn[AstUtils.decompose_app nested_template_reduct nested_template_reduction_guard
   direct_positivity_reduct template_inductive template_lookup] in *;
 try discriminate
 end.

Lemma nt_api_positive_certificate :
 nested_block_termination_certificate [] (nested_test_kn "rose") nt_api_positive.
Proof.
 constructor; apply sq; [apply nt_api_empty_sources|].
 unfold nested_block_accessible. cbn. constructor; [|constructor].
 constructor; [nt_api_accessible|constructor].
Qed.
Lemma nt_api_negative_certificate :
 nested_block_termination_certificate [] (nested_test_kn "rose") nt_api_negative.
Proof.
 constructor; apply sq; [apply nt_api_empty_sources|].
 unfold nested_block_accessible. cbn. constructor; [|constructor].
 constructor; [nt_api_accessible|constructor].
Qed.

Definition nt_api_positive_result := check_template_nested_positive_block []
 (nested_test_kn "rose") nt_api_positive nt_api_positive_certificate.
Definition nt_api_negative_result := check_template_nested_positive_block []
 (nested_test_kn "rose") nt_api_negative nt_api_negative_certificate.

Example nt_api_accepts : nt_api_positive_result=true.
Proof.
 unfold nt_api_positive_result,check_template_nested_positive_block.
 apply(proj1(hasdef_equiv _ _ _)). unfold template_nested_positive_block.
 cbn[nested_template_check_bodies nested_template_check_constructors].
 eapply hasdef_bind.
 - eapply hasdef_bind.
   + unfold template_nested_positive_constructor.
     apply template_nested_positivity_graph_value. solve_partial_graph.
   + apply hasdef_ret.
 - apply hasdef_ret.
Qed.
Example nt_api_rejects : nt_api_negative_result=false.
Proof.
 unfold nt_api_negative_result,check_template_nested_positive_block.
 apply(proj1(hasdef_equiv _ _ _)). unfold template_nested_positive_block.
 cbn[nested_template_check_bodies nested_template_check_constructors].
 eapply hasdef_bind.
 - eapply hasdef_bind.
   + unfold template_nested_positive_constructor.
     apply template_nested_positivity_graph_value. solve_partial_graph.
   + apply hasdef_ret.
 - apply hasdef_ret.
Qed.
Definition nt_certified_api_examples :=
 [(nt_api_positive_result,true);(nt_api_negative_result,false)].
