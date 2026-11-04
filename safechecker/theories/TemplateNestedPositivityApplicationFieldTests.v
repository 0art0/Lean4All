(* Distributed under the terms of the MIT license. *)
(** A real abstracted [ApplyBox (F : Type -> Type) (A : Type)] declaration
    has field [F A]. The symbolic regression permits arbitrarily many opening
    layers and arbitrarily many boxes introduced by each supplied lambda.
    These are accessibility results, not acceptance or well-formedness claims
    about the standalone raw fixture environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectBlockConstructors TemplateConstructorReadback
 TemplateNestedPositivity TemplateNestedPositivityTypedInspectionTotal
 TemplateNestedPositivityParameterHeads TemplateNestedPositivitySingleFieldComputability
 TemplateNestedPositivitySingleFieldTests TemplateNestedPositivityApplicationFieldComputability
 TemplateConversionFoundations TemplateNestedPositivityParameterReduction.
From Stdlib Require Import ssreflect ssrbool Relations.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition application_field_test_name:kername:=(MPfile [],"computable_apply_box").
Definition application_field_test_params:=
 [Ast.Env.vass single_field_test_name(Ast.tSort Sort.type0);
  Ast.Env.vass single_field_test_name
    (Ast.tProd single_field_test_name(Ast.tSort Sort.type0)(Ast.tSort Sort.type0))].
Definition application_field_test_args:=
 [Ast.Env.vass single_field_test_name(Ast.mkApps(Ast.tRel 1)[Ast.tRel 0])].
Definition application_field_test_constructor:=
 direct_abstract_constructor application_field_test_name 1 2 []
   {|Ast.Env.cstr_name:="apply_wrap";
     Ast.Env.cstr_args:=application_field_test_args;
     Ast.Env.cstr_indices:=[];
     Ast.Env.cstr_type:=template_constructor_type application_field_test_name 0 [] application_field_test_params
       application_field_test_args[];
     Ast.Env.cstr_arity:=1|}.
Definition application_field_test_body:Ast.Env.one_inductive_body:=
 {|Ast.Env.ind_name:="apply_box";Ast.Env.ind_indices:=[];Ast.Env.ind_sort:=Sort.type0;
   Ast.Env.ind_type:=template_products application_field_test_params(Ast.tSort Sort.type0);
   Ast.Env.ind_kelim:=IntoAny;Ast.Env.ind_ctors:=[application_field_test_constructor];
   Ast.Env.ind_projs:=[];Ast.Env.ind_relevance:=Relevant|}.
Definition application_field_test_block:Ast.Env.mutual_inductive_body:=
 {|Ast.Env.ind_finite:=Finite;Ast.Env.ind_npars:=2; Ast.Env.ind_npars_rec := 2;Ast.Env.ind_params:=application_field_test_params;
   Ast.Env.ind_bodies:=[application_field_test_body];Ast.Env.ind_universes:=Monomorphic_ctx;
   Ast.Env.ind_variance:=None|}.
Definition application_field_test_declarations:=
 (application_field_test_name,Ast.Env.InductiveDecl application_field_test_block)::single_field_test_declarations.

Example application_field_test_descriptor:
 nested_application_field_container application_field_test_declarations(mkInd application_field_test_name 0).
Proof.
 exists application_field_test_block,application_field_test_body. split;[vm_compute;reflexivity|].
 split;[reflexivity|]. intros source member. cbn in member. destruct member as[<-|[]].
 exists single_field_test_name,(mkInd application_field_test_name 0),[],[Ast.tRel 2;Ast.tRel 1]. reflexivity.
Qed.

Example application_field_test_box_descriptor:
 nested_single_field_container application_field_test_declarations(mkInd single_field_test_box 0).
Proof.
 exists single_field_test_block,single_field_test_body. split;[vm_compute;reflexivity|].
 split;[reflexivity|]. intros source member. cbn in member. destruct member as[<-|[]].
 exists single_field_test_name,(mkInd single_field_test_box 0),[],[Ast.tRel 1]. reflexivity.
Qed.

Definition application_field_test_layers(wrappers:list(list nested_template_head)):
 list(nested_template_head * list nested_template_head):=
 map(fun containers=>((mkInd application_field_test_name 0,[]),containers))wrappers.

Example application_field_test_repeated_accessible constraints wrappers
 (boxes:Forall(Forall(fun h:nested_template_head=>h=(mkInd single_field_test_box 0,[])))wrappers):
 Acc(nested_typed_inspection_descent application_field_test_declarations constraints single_field_test_tree)
   (nt_argument[(mkInd single_field_test_tree 0,[])] None [] 0
     (trans(nested_application_field_wrappers(application_field_test_layers wrappers)
       single_field_test_name Sort.type1 Sort.type1(PCUICAst.tSort Sort.type0)(PCUICAst.tSort Sort.type0)
       (PCUICAst.tInd(mkInd single_field_test_tree 0)[][])))).
Proof.
 apply nested_typed_application_field_recursive_wrappers_accessible.
 - induction boxes as[|containers rest boxes rest_boxes ih];[constructor|].
   constructor;[|exact ih]. split;[exact application_field_test_descriptor|].
   induction boxes as[|h tail same boxes ih'];constructor;
     [subst h;exact application_field_test_box_descriptor|exact ih'].
 - vm_compute. reflexivity.
Qed.

Example application_field_test_constructor_accessible constraints wrappers
 (boxes:Forall(Forall(fun h:nested_template_head=>h=(mkInd single_field_test_box 0,[])))wrappers):
 Acc(nested_typed_inspection_descent application_field_test_declarations constraints single_field_test_tree)
   (nt_constructor[(mkInd single_field_test_tree 0,[])] None [] 0(mkInd single_field_test_tree 0)[]true
     (Ast.tProd single_field_test_name
       (trans(nested_application_field_wrappers(application_field_test_layers wrappers)
         single_field_test_name Sort.type1 Sort.type1(PCUICAst.tSort Sort.type0)(PCUICAst.tSort Sort.type0)
         (PCUICAst.tInd(mkInd single_field_test_tree 0)[][])))
       (Ast.tInd(mkInd single_field_test_tree 0)[]))).
Proof.
 apply nested_typed_constructor_product_accessible.
 - now apply application_field_test_repeated_accessible.
 - exact(nested_typed_constructor_inductive_accessible _ _ _ _ _ _ _ _ _ _
     (mkInd single_field_test_tree 0)[][]).
Qed.

(** The supplied parameter is now a local definition evaluating to a lambda,
    not a lambda syntactically. Its application occurs after the container
    introduces a fresh marker, and may expose arbitrarily many Box openings. *)
Definition application_field_test_lambda wrappers:=
 PCUICAst.tLambda single_field_test_name Sort.type1 Sort.type1
   (PCUICAst.tSort Sort.type0)(PCUICAst.tSort Sort.type0)
   (nested_single_field_wrappers wrappers(PCUICAst.tRel 0)).
Definition application_field_test_function_type:=
 PCUICAst.tProd single_field_test_name Sort.type1 Sort.type1
   (PCUICAst.tSort Sort.type0)(PCUICAst.tSort Sort.type0).
Definition application_field_test_local_function wrappers:=
 PCUICAst.tLetIn single_field_test_name Sort.type1(application_field_test_lambda wrappers)
   application_field_test_function_type(PCUICAst.tRel 0)application_field_test_function_type.

Example application_field_test_local_function_step wrappers:
 nested_parameter_head_step application_field_test_declarations
   (trans(application_field_test_local_function wrappers))(trans(application_field_test_lambda wrappers)).
Proof.
 pose proof(nested_parameter_head_step_let application_field_test_declarations single_field_test_name
   (trans(application_field_test_lambda wrappers))(trans application_field_test_function_type)(Ast.tRel 0))as step.
 change(nested_parameter_head_step application_field_test_declarations
   (trans(application_field_test_local_function wrappers))
   (Ast.lift 0 0(trans(application_field_test_lambda wrappers))))in step.
 rw -trans_lift lift0_id in step. exact step.
Qed.

Example application_field_test_local_function_accessible constraints wrappers
 (boxes:Forall(fun h:nested_template_head=>h=(mkInd single_field_test_box 0,[]))wrappers):
 Acc(nested_typed_inspection_descent application_field_test_declarations constraints single_field_test_tree)
   (nt_argument[(mkInd single_field_test_tree 0,[])] None [] 0
     (Ast.mkApps(Ast.tInd(mkInd application_field_test_name 0)[])
       [trans(application_field_test_local_function wrappers);Ast.tInd(mkInd single_field_test_tree 0)[]])).
Proof.
 change(Acc(nested_typed_inspection_descent application_field_test_declarations constraints single_field_test_tree)
   (nt_argument[(mkInd single_field_test_tree 0,[])] None [] 0
     (Ast.mkApps(Ast.tInd(mkInd application_field_test_name 0)[])
       [trans(application_field_test_local_function wrappers);trans(PCUICAst.tInd(mkInd single_field_test_tree 0)[][])]))).
 eapply nested_reduced_application_field_accessible.
 - exact application_field_test_descriptor.
 - apply rt_step,application_field_test_local_function_step.
 - apply nested_wrapping_lambda_computable.
   induction boxes as[|h tail same boxes ih];constructor;
     [subst h;exact application_field_test_box_descriptor|exact ih].
 - intro. apply nested_typed_argument_active_accessible. vm_compute. reflexivity.
Qed.
