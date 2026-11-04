(* Distributed under the terms of the MIT license. *)
(** Reuse the original positivity fixtures and actual typing constructors as
    native regressions. The Boolean block-API examples additionally have
    kernel-checked domain certificates and result proofs. Native execution of
    the remaining inputs is not a proof of universal inspection termination. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNestedPositivityTests PCUICNestedPositivityIndexedTests.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNestedPositivity
 TemplateNestedPositivityTests TemplateNestedPositivityAPITests TemplateNestedPositivityNativeData
 PCUICNativeTypingReification TemplateNestedPositivityExhaustive TemplateNestedPositivityExhaustiveAPI
 TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.
Definition ne_input:= (Ast.Env.global_declarations*(kername*(Instance.t*(list nat*nested_template_request))))%type.
Definition ne_pack declarations kn instance arities request:ne_input:=(declarations,(kn,(instance,(arities,request)))).
Definition ne_argument declarations kn instance arities depth t:=
 ne_pack declarations kn instance arities(nt_argument [] None [] depth t).
Definition ne_request declarations depth t:=ne_argument declarations(nested_test_kn "rose")[][0]depth t.
Definition ne_compute(input:ne_input):partial bool:=
 let '(declarations,(kn,(instance,(arities,request)))):=input in
 match request with
 | nt_argument heads bound rec depth t=>template_nested_exhaustive declarations kn instance arities(nt_argument heads bound rec depth t)
 | nt_constructor heads bound rec depth head u reduce t=>template_nested_exhaustive declarations kn instance arities(nt_constructor heads bound rec depth head u reduce t)
 | _=>p_ret false end.
Definition ne_run input (terminates:defined(ne_compute input)):bool:=value(ne_compute input)terminates.
Definition ne_cases:list(ne_input*bool):=[
 (ne_request nt_declarations 0 (nt_list nt_self), true);
 (ne_request nt_declarations 0 (nt_list (nt_list nt_self)), true);
 (ne_request nt_declarations 0 (Ast.tProd nested_test_name nt_self (Ast.tSort Sort.type0)), false);
 (ne_request nt_declarations 0
 (Ast.mkApps (Ast.tInd (nested_test_ind "phantom") [])
   [Ast.tProd nested_test_name nt_self (Ast.tSort Sort.type0)]), true);
 (ne_request
 [nt_declaration "discard" nt_discarded_domain] 0
 (trans(tInd(nested_test_ind "discard") [] [nested_test_self])), true);
 (ne_request
 [nt_declaration "discard" nt_beta_discarded_domain] 0
 (trans(tInd(nested_test_ind "discard") [] [nested_test_self])), true);
 (ne_request
 [nt_declaration "discard" nt_delta_discarded_domain;nt_discard_parameter] 0
 (trans(tInd(nested_test_ind "discard") [] [nested_test_self])), true);
 (ne_request nt_declarations 0
 (trans (tInd (nested_test_ind "AllUnit") [] [indexed_recursive_predicate; indexed_nil])), true);
 (ne_request [nt_declaration "eq" nt_eq_block] 2
 (Ast.mkApps (Ast.tInd (nested_test_ind "eq") []) [nt_self; Ast.tRel 1; Ast.tRel 0]), false);
 (ne_request [nt_declaration "contra" nt_contravariant] 0
  (Ast.mkApps (Ast.tInd (nested_test_ind "contra") []) [nt_self]), false);
 (ne_request [nt_declaration "hidden" nt_hidden_nonuniform] 0
  (trans (tInd (nested_test_ind "hidden") [] [indexed_unit; nested_test_self])), false);
 (ne_request [nt_declaration "list" nt_beta_parameter] 0 (nt_list nt_self), true);
 (ne_request
 [nt_declaration "prefix" nt_zeta_nonrecursive_parameter] 0
 (trans (tInd (nested_test_ind "prefix") [] [nested_test_self; indexed_unit])), true);
 (ne_request
 (nt_declaration "tree" nt_higher_order :: nt_declarations) 0
 (Ast.mkApps (Ast.tInd (nested_test_ind "tree") []) [nt_self]), true);
 (ne_request [nt_declaration "list" nt_mutual_container] 0
 (nt_list nt_self), false);
 (ne_argument []
 (nested_test_kn "rose") [] [0;0] 0 (Ast.tInd (mkInd (nested_test_kn "rose") 1) []), true);
 (ne_request
 (nt_declaration "rose_nested" nested_test_phantom_block :: nt_declarations) 0
 (nt_list nt_self), true);
 (ne_request nt_declarations 0 (nt_projection_input [nt_self]), true);
 (ne_request nt_declarations 0 (nt_projection_input [Ast.tSort Sort.type0; nt_self]), false);
 (ne_request nt_declarations 0 (nt_case_input 1 [Ast.tSort Sort.type0]), true);
 (ne_request nt_declarations 0 (nt_case_input 2 [Ast.tSort Sort.type0;Ast.tSort Sort.type0]), false);
 (ne_request nt_declarations 0
 (nt_case_instance_input [Universe.make LevelExpr.set] 1 [Ast.tSort Sort.type0]), false);
 (ne_request nt_declarations 0 (nt_fix_input [Ast.tSort Sort.type0]), true);
 (ne_request nt_declarations 0 (nt_fix_input [Ast.tSort Sort.type0;Ast.tSort Sort.type0]), false)].
Definition ne_native_cases:=map(fun t=>ne_pack nt_native_prefix native_owner.(inductive_mind)
 (nested_template_instance nt_native_block)nt_native_arities(nt_constructor [] None [] 0 native_owner
 (nested_template_instance nt_native_block)false t))nt_native_types.
Definition ne_positive:=check_template_nested_exhaustive_block [] (nested_test_kn "rose")nt_api_positive nt_api_positive_certificate.
Definition ne_negative:=check_template_nested_exhaustive_block [] (nested_test_kn "rose")nt_api_negative nt_api_negative_certificate.
Example ne_api_accepts : ne_positive=true.
Proof.
 unfold ne_positive,check_template_nested_exhaustive_block.
 apply(proj1(hasdef_equiv _ _ _)). unfold template_nested_exhaustive_block.
 cbn[nested_exhaustive_check_bodies nested_exhaustive_check_constructors].
 eapply hasdef_bind.
 - eapply hasdef_bind.
   + unfold template_nested_exhaustive_constructor.
     apply template_nested_exhaustive_graph_value. solve_partial_graph.
   + apply hasdef_ret.
 - apply hasdef_ret.
Qed.
Example ne_api_rejects : ne_negative=false.
Proof.
 unfold ne_negative,check_template_nested_exhaustive_block.
 apply(proj1(hasdef_equiv _ _ _)). unfold template_nested_exhaustive_block.
 cbn[nested_exhaustive_check_bodies nested_exhaustive_check_constructors].
 eapply hasdef_bind.
 - eapply hasdef_bind.
   + unfold template_nested_exhaustive_constructor.
     apply template_nested_exhaustive_graph_value. solve_partial_graph.
   + apply hasdef_ret.
 - apply hasdef_ret.
Qed.
Definition ne_certified_examples:=[(ne_positive,true);(ne_negative,false)].
