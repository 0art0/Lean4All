(* Distributed under the terms of the MIT license. *)
(** The syntactic computability descriptor applies to an actual abstracted
    constructor declaration. Repeated wrapping has an accessibility proof,
    independently of a runtime test or a supplied accessibility certificate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectBlockConstructors TemplateConstructorReadback
 TemplateNestedPositivity TemplateNestedPositivityTypedInspectionTotal
 TemplateNestedPositivitySingleFieldComputability TemplateNestedPositivityParameterHeads.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition single_field_test_name:=mkBindAnn nAnon Relevant.
Definition single_field_test_params:=[Ast.Env.vass single_field_test_name(Ast.tSort Sort.type0)].
Definition single_field_test_box:kername:=(MPfile [],"computable_box").
Definition single_field_test_tree:kername:=(MPfile [],"computable_tree").
Definition single_field_test_constructor:=
 direct_abstract_constructor single_field_test_box 1 1 []
   {|Ast.Env.cstr_name:="wrap";
     Ast.Env.cstr_args:=[Ast.Env.vass single_field_test_name(Ast.tRel 0)];
     Ast.Env.cstr_indices:=[];
     Ast.Env.cstr_type:=template_constructor_type single_field_test_box 0 [] single_field_test_params
       [Ast.Env.vass single_field_test_name(Ast.tRel 0)][];
     Ast.Env.cstr_arity:=1|}.
Definition single_field_test_body:Ast.Env.one_inductive_body:=
 {|Ast.Env.ind_name:="box";Ast.Env.ind_indices:=[];Ast.Env.ind_sort:=Sort.type0;
   Ast.Env.ind_type:=template_products single_field_test_params(Ast.tSort Sort.type0);
   Ast.Env.ind_kelim:=IntoAny;Ast.Env.ind_ctors:=[single_field_test_constructor];
   Ast.Env.ind_projs:=[];Ast.Env.ind_relevance:=Relevant|}.
Definition single_field_test_block:Ast.Env.mutual_inductive_body:=
 {|Ast.Env.ind_finite:=Finite;Ast.Env.ind_npars:=1; Ast.Env.ind_npars_rec := 1;Ast.Env.ind_params:=single_field_test_params;
   Ast.Env.ind_bodies:=[single_field_test_body];Ast.Env.ind_universes:=Monomorphic_ctx;
   Ast.Env.ind_variance:=None|}.
Definition single_field_test_declarations:=
 [(single_field_test_box,Ast.Env.InductiveDecl single_field_test_block)].

Example single_field_test_descriptor:
 nested_single_field_container single_field_test_declarations(mkInd single_field_test_box 0).
Proof.
 exists single_field_test_block,single_field_test_body. split;[vm_compute;reflexivity|].
 split;[reflexivity|]. intros source member. cbn in member. destruct member as[<-|[]].
 exists single_field_test_name,(mkInd single_field_test_box 0),[],[Ast.tRel 1]. reflexivity.
Qed.

(** A uniform theorem for every finite repetition, not a bounded checker run. *)
Example single_field_test_repeated_accessible constraints containers
 (boxes:Forall(fun h:nested_template_head=>h=(mkInd single_field_test_box 0,[]))containers):
 Acc(nested_typed_inspection_descent single_field_test_declarations constraints single_field_test_tree)
   (nt_argument[(mkInd single_field_test_tree 0,[])] None [] 0
     (trans(nested_single_field_wrappers containers(PCUICAst.tInd(mkInd single_field_test_tree 0)[][])))).
Proof.
 apply nested_typed_single_field_recursive_wrappers_accessible.
 - induction boxes as[|h rest same boxes ih];constructor;[subst h;exact single_field_test_descriptor|exact ih].
 - vm_compute. reflexivity.
Qed.

Example single_field_test_constructor_accessible constraints containers
 (boxes:Forall(fun h:nested_template_head=>h=(mkInd single_field_test_box 0,[]))containers):
 Acc(nested_typed_inspection_descent single_field_test_declarations constraints single_field_test_tree)
   (nt_constructor[(mkInd single_field_test_tree 0,[])] None [] 0(mkInd single_field_test_tree 0)[]true
     (Ast.tProd single_field_test_name
       (trans(nested_single_field_wrappers containers(PCUICAst.tInd(mkInd single_field_test_tree 0)[][])))
       (Ast.tInd(mkInd single_field_test_tree 0)[]))).
Proof.
 apply nested_typed_constructor_product_accessible.
 - now apply single_field_test_repeated_accessible.
 - exact(nested_typed_constructor_inductive_accessible _ _ _ _ _ _ _ _ _ _
     (mkInd single_field_test_tree 0)[][]).
Qed.
