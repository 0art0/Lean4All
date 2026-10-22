From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectProjectionFields
  TemplateDirectCheckHeadTests TemplateDirectConstructorTests TemplateDirectBlockConstructorTests.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope bs_scope.

Definition field_test_type_name := {| binder_name := nNamed "field_type"; binder_relevance := Relevant |}.
Definition field_test_value_name := {| binder_name := nNamed "field_value"; binder_relevance := Relevant |}.
Definition field_test_alias_name := {| binder_name := nNamed "alias"; binder_relevance := Relevant |}.
Definition field_test_type := Ast.tSort Sort.type0.
Definition field_test_args :=
  [Ast.Env.vass field_test_value_name (Ast.tRel 0); Ast.Env.vass field_test_type_name field_test_type].
Definition field_test_ctor args :=
  {| Ast.Env.cstr_name := "make_fields"; Ast.Env.cstr_args := args;
     Ast.Env.cstr_indices := []; Ast.Env.cstr_type := field_test_type; Ast.Env.cstr_arity := 2 |}.
Definition field_test_projection name ty :=
  {| Ast.Env.proj_name := name; Ast.Env.proj_relevance := Relevant; Ast.Env.proj_type := ty |}.
Definition field_test_first := field_test_projection "field_type" field_test_type.
Definition field_test_second npars := field_test_projection "field_value"
  (Ast.tProj (mkProjection heads_box npars 0) (Ast.tRel 0)).
Definition field_test_run params args npars projections :=
  direct_projections heads_box.(inductive_mind) 0 npars params [] (Some IntoAny) BiFinite
    [field_test_ctor args] projections.

Example projection_fields_dependent :
  field_test_run [] field_test_args 0 [field_test_first; field_test_second 0] = true.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_empty :
  direct_projections heads_box.(inductive_mind) 0 0 [] [] None BiFinite [] [] = true.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_wrong_name :
  field_test_run [] field_test_args 0
    [field_test_projection "wrong" field_test_type; field_test_second 0] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_wrong_relevance :
  field_test_run [] field_test_args 0
    [{| Ast.Env.proj_name := "field_type"; Ast.Env.proj_relevance := Irrelevant;
        Ast.Env.proj_type := field_test_type |}; field_test_second 0] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_wrong_type :
  field_test_run [] field_test_args 0 [field_test_first; field_test_projection "field_value" field_test_type] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_missing_field :
  field_test_run [] field_test_args 0 [field_test_first] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_extra_field :
  field_test_run [] field_test_args 0 [field_test_first; field_test_second 0; field_test_second 0] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_missing_constructor :
  direct_projections heads_box.(inductive_mind) 0 0 [] [] (Some IntoAny) BiFinite [] [field_test_first] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_multiple_constructors :
  direct_projections heads_box.(inductive_mind) 0 0 [] [] (Some IntoAny) BiFinite
    [field_test_ctor field_test_args; field_test_ctor field_test_args]
    [field_test_first; field_test_second 0] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_indexed_record :
  direct_projections heads_box.(inductive_mind) 0 0 [] constructor_test_params (Some IntoAny) BiFinite
    [field_test_ctor field_test_args] [field_test_first; field_test_second 0] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_restricted_elimination :
  direct_projections heads_box.(inductive_mind) 0 0 [] [] (Some IntoProp) BiFinite
    [field_test_ctor field_test_args] [field_test_first; field_test_second 0] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_recursive_record :
  direct_projections heads_box.(inductive_mind) 0 0 [] [] (Some IntoAny) Finite
    [field_test_ctor field_test_args] [field_test_first; field_test_second 0] = false.
Proof. vm_compute. reflexivity. Qed.
Definition field_test_let_args :=
  [Ast.Env.vass field_test_value_name (Ast.tRel 0);
   Ast.Env.vdef field_test_alias_name (Ast.tRel 0) field_test_type;
   Ast.Env.vass field_test_type_name field_test_type].
Example projection_fields_argument_let :
  field_test_run [] field_test_let_args 0 [field_test_first; field_test_second 0] = true.
Proof. vm_compute. reflexivity. Qed.
Definition field_test_let_params :=
  [Ast.Env.vdef field_test_alias_name (Ast.tRel 0) field_test_type;
   Ast.Env.vass field_test_type_name field_test_type].
Example projection_fields_parameter_let :
  field_test_run field_test_let_params [Ast.Env.vass field_test_value_name (Ast.tRel 0)] 1
    [field_test_projection "field_value" (Ast.tRel 1)] = true.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_parameterized_dependency :
  field_test_run constructor_test_params field_test_args 1 [field_test_first; field_test_second 1] = true.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_wrong_parameter_count_in_projection :
  field_test_run constructor_test_params field_test_args 1 [field_test_first; field_test_second 0] = false.
Proof. vm_compute. reflexivity. Qed.

Definition field_test_encoded args :=
  {| TemplateDirectConstructorCheck.direct_constructor_checked :=
       TemplateDirectBlockConstructors.direct_abstract_constructor heads_box.(inductive_mind) 1 0 [] (field_test_ctor args);
     TemplateDirectConstructorCheck.direct_constructor_sorts := [Sort.type0; Sort.super Sort.type0] |}.
Example projection_fields_encoded :
  direct_block_projections heads_box.(inductive_mind) 1 0 [] 0 [] [] (Some IntoAny) BiFinite
    [field_test_encoded field_test_args] [field_test_first; field_test_second 0] = true.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_encoded_later_failure :
  direct_block_projections heads_box.(inductive_mind) 1 0 [] 0 [] [] (Some IntoAny) BiFinite
    [field_test_encoded field_test_args] [field_test_first; field_test_projection "field_value" (Ast.tRel 0)] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_anonymous_field :
  field_test_run [] [Ast.Env.vass heads_name field_test_type] 0 [field_test_first] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_wrong_record :
  field_test_run [] field_test_args 0 [field_test_first;
    field_test_projection "field_value" (Ast.tProj (mkProjection heads_unit 0 0) (Ast.tRel 0))] = false.
Proof. vm_compute. reflexivity. Qed.
Example projection_fields_unchecked_cast :
  field_test_run [] field_test_args 0 [field_test_first;
    field_test_projection "field_value" (Ast.tCast (Ast.tProj (mkProjection heads_box 0 0) (Ast.tRel 0))
      Cast (Ast.tSort Sort.sSProp))] = false.
Proof. vm_compute. reflexivity. Qed.
