(* Distributed under the terms of the MIT license. *)
(** Computation tests of the Template-only prototype. These definitions use
    raw Template syntax and require no PCUIC sources or typing witnesses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope string_scope.
Module R := Ast.
Module RE := Ast.Env.
Module RB := TemplateBasicAst.
Definition direct_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition direct_other_name : aname := {| binder_name := nNamed "x"; binder_relevance := Relevant |}.
Definition direct_bool := mkInd (MPfile [],"DirectBool") 0.
Definition direct_wrapper := mkInd (MPfile [],"DirectWrapper") 0.
Definition direct_record := mkInd (MPfile [],"DirectRecord") 0.
Definition direct_coind := mkInd (MPfile [],"DirectCoind") 0.
Definition direct_stream := mkInd (MPfile [],"DirectStream") 0.
Definition direct_proof := mkInd (MPfile [],"DirectProof") 0.
Definition direct_B := R.tInd direct_bool [].
Definition direct_W := R.tInd direct_wrapper [].
Definition direct_R := R.tInd direct_record [].
Definition direct_C := R.tInd direct_coind [].
Definition direct_S := R.tInd direct_stream [].
Definition direct_false := R.tConstruct direct_bool 0 [].
Definition direct_true := R.tConstruct direct_bool 1 [].
Definition direct_P := R.mkApps (R.tInd direct_proof []) [direct_true].
Definition direct_arrow A B := R.tProd direct_name A B.
Definition direct_id := R.tLambda direct_name direct_B (R.tRel 0).
Definition direct_box x := R.mkApps (R.tConstruct direct_record 0 []) [x].
Definition direct_projection := mkProjection direct_record 0 0.
Fixpoint direct_constructor_arguments arity ty : RE.context :=
 match arity,ty with
 | S n,R.tProd na A B => direct_constructor_arguments n B ++ [RE.vass na A]
 | _,_ => [] end.
Definition direct_ctor name ty arity : RE.constructor_body :=
 {| RE.cstr_name := name; RE.cstr_args := direct_constructor_arguments arity ty; RE.cstr_indices := [];
    RE.cstr_type := ty; RE.cstr_arity := arity |}.
Definition direct_projection_body name ty : RE.projection_body :=
 {| RE.proj_name := name; RE.proj_relevance := Relevant; RE.proj_type := ty |}.
Definition direct_ind_body name s relevance ctors projs : RE.one_inductive_body :=
 {| RE.ind_name := name; RE.ind_indices := []; RE.ind_sort := s;
    RE.ind_type := R.tSort s; RE.ind_kelim := IntoAny;
    RE.ind_ctors := ctors; RE.ind_projs := projs; RE.ind_relevance := relevance |}.
Definition direct_block finite body : RE.mutual_inductive_body :=
 {| RE.ind_finite := finite; RE.ind_npars := 0; RE.ind_params := [];
    RE.ind_bodies := [body]; RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.
Definition direct_axiom_kn := (MPfile [],"DirectAxiom").
Definition direct_alias_kn := (MPfile [],"DirectAlias").
Definition direct_global_constant body : RE.constant_body :=
 {| RE.cst_type := direct_B; RE.cst_body := body;
    RE.cst_universes := Monomorphic_ctx; RE.cst_relevance := Relevant |}.
Definition direct_env : RE.global_declarations :=
 [(direct_bool.(inductive_mind), RE.InductiveDecl (direct_block Finite
    (direct_ind_body "Bool" Sort.type0 Relevant
      [direct_ctor "false" (R.tRel 0) 0; direct_ctor "true" (R.tRel 0) 0] [])));
  (direct_record.(inductive_mind), RE.InductiveDecl (direct_block BiFinite
    (direct_ind_body "Box" Sort.type0 Relevant
      [direct_ctor "box" (direct_arrow direct_B (R.tRel 1)) 1]
      [direct_projection_body "field" direct_B])));
  (direct_wrapper.(inductive_mind), RE.InductiveDecl (direct_block Finite
    (direct_ind_body "Wrapper" Sort.type0 Relevant
      [direct_ctor "wrap" (direct_arrow direct_B (R.tRel 1)) 1] [])));
  (direct_coind.(inductive_mind), RE.InductiveDecl (direct_block CoFinite
    (direct_ind_body "Coind" Sort.type0 Relevant
      [direct_ctor "next" (direct_arrow direct_B (R.tRel 1)) 1] [])));
  (direct_stream.(inductive_mind), RE.InductiveDecl (direct_block CoFinite
    (direct_ind_body "Stream" Sort.type0 Relevant
      [direct_ctor "cons" (direct_arrow direct_B (direct_arrow (R.tRel 1) (R.tRel 2))) 2]
      [direct_projection_body "head" direct_B; direct_projection_body "tail" direct_S])));
  (direct_proof.(inductive_mind), RE.InductiveDecl (direct_block Finite
    {| RE.ind_name := "Proof"; RE.ind_indices := [RE.vass direct_name direct_B];
       RE.ind_sort := Sort.sSProp; RE.ind_type := direct_arrow direct_B (R.tSort Sort.sSProp);
       RE.ind_kelim := IntoAny; RE.ind_relevance := Irrelevant;
       RE.ind_ctors := [{| RE.cstr_name := "proof"; RE.cstr_args := []; RE.cstr_indices := [direct_true];
         RE.cstr_type := R.mkApps (R.tRel 0) [direct_true]; RE.cstr_arity := 0 |}]; RE.ind_projs := [] |}));
  (direct_axiom_kn,RE.ConstantDecl (direct_global_constant None));
  (direct_alias_kn,RE.ConstantDecl (direct_global_constant (Some direct_true)))].
Definition direct_compare := isconv_template_direct direct_env template_exact_universes.
Definition direct_head := template_whnf direct_env template_exact_universes.
Definition direct_type := template_infer direct_env template_exact_universes.
Definition direct_value_context := [RE.vass direct_name direct_B].
Definition direct_function_context := [RE.vass direct_name (direct_arrow direct_B direct_B)].
Definition direct_case_info : case_info :=
 {| ci_ind := direct_bool; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_predicate : R.predicate R.term :=
 {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name]; R.preturn := direct_B; R.pinvert := None |}.
Definition direct_branch body : R.branch R.term := {| R.bcontext := []; R.bbody := body |}.
Definition direct_case c last := R.tCase direct_case_info direct_predicate c
 [direct_branch direct_false; direct_branch last].
Definition direct_fix body : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_arrow direct_B direct_B;
     RB.dbody := R.tLambda direct_name direct_B body; RB.rarg := 0 |}].
Definition direct_cofix body : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_C;
     RB.dbody := R.mkApps (R.tConstruct direct_coind 0 []) [body]; RB.rarg := 0 |}].
Definition direct_stream_block head : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_S;
     RB.dbody := R.mkApps (R.tConstruct direct_stream 0 []) [head;R.tRel 0]; RB.rarg := 0 |}].

Example direct_reflexivity_without_budget : direct_compare 0 [] direct_B Sort.type0 direct_true direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_distinct_constructors : direct_compare 32 [] direct_B Sort.type0 direct_true direct_false = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_constructor_against_variable :
 direct_compare 32 direct_value_context direct_B Sort.type0 direct_true (R.tRel 0) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_beta : direct_compare 32 [] direct_B Sort.type0 (R.mkApps direct_id [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_nested_applications :
 direct_compare 64 [] direct_B Sort.type0
   (R.tApp (R.tApp (R.tLambda direct_name direct_B direct_id) [direct_false]) [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_zeta : direct_compare 32 [] direct_B Sort.type0
 (R.tLetIn direct_name direct_true direct_B (R.tRel 0)) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_delta : direct_compare 32 [] direct_B Sort.type0 (R.tConst direct_alias_kn []) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_cast : direct_compare 32 [] direct_B Sort.type0 (R.tCast direct_true Cast direct_B) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_local_definition : direct_compare 32 [RE.vdef direct_name direct_true direct_B]
 direct_B Sort.type0 (R.tRel 0) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_opaque_constant_refutation : direct_compare 32 direct_value_context direct_B Sort.type0
 (R.tConst direct_axiom_kn []) (R.tRel 0) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_function_eta : direct_compare 64 direct_function_context (direct_arrow direct_B direct_B) Sort.type0
 (R.tRel 0) (R.tLambda direct_other_name direct_B (R.mkApps (R.tRel 1) [R.tRel 0])) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_function_body_refutation : direct_compare 64 [] (direct_arrow direct_B direct_B) Sort.type0
 (R.tLambda direct_name direct_B direct_true) (R.tLambda direct_name direct_B direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_product_binder_names : direct_compare 32 [] (R.tSort Sort.type0) Sort.type1
 (R.tProd direct_name direct_B direct_B) (R.tProd direct_other_name direct_B direct_B) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_application_argument_refutation : direct_compare 64 direct_function_context direct_B Sort.type0
 (R.mkApps (R.tRel 0) [direct_true]) (R.mkApps (R.tRel 0) [direct_false]) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_application_argument_beta : direct_compare 64 direct_function_context direct_B Sort.type0
 (R.mkApps (R.tRel 0) [R.mkApps direct_id [direct_true]]) (R.mkApps (R.tRel 0) [direct_true]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_record_eta : direct_compare 64 [RE.vass direct_name direct_R] direct_R Sort.type0
 (R.tRel 0) (direct_box (R.tProj direct_projection (R.tRel 0))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_record_fields_refute : direct_compare 64 [] direct_R Sort.type0 (direct_box direct_true) (direct_box direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_projection_iota : direct_compare 32 [] direct_B Sort.type0
 (R.tProj direct_projection (direct_box direct_true)) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_case_iota : direct_compare 32 [] direct_B Sort.type0 (direct_case direct_true direct_true) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_neutral_case_branches : direct_compare 64 direct_value_context direct_B Sort.type0
 (direct_case (R.tRel 0) direct_true) (direct_case (R.tRel 0) direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_neutral_case_congruence : direct_compare 64 direct_value_context direct_B Sort.type0
 (direct_case (R.tRel 0) (R.mkApps direct_id [direct_true])) (direct_case (R.tRel 0) direct_true) = Some true.
Proof. vm_compute. reflexivity. Qed.
(** A match that stores its indices is compared at declared types: each
    branch body at its branch's motive application, read off the
    declaration rather than inferred from the body. *)
Definition direct_indexed_case c last := R.tCase direct_case_info
 {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name]; R.preturn := direct_B; R.pinvert := Some [] |}
 c [direct_branch direct_false; direct_branch last].
Definition direct_beta_alias :=
 R.mkApps (R.tLambda direct_name (R.tVar "unknown") (R.tConst direct_alias_kn [])) [direct_true].
Example direct_neutral_case_at_declared_types : direct_compare 64 direct_value_context direct_B Sort.type0
 (direct_indexed_case (R.tRel 0) direct_beta_alias) (direct_indexed_case (R.tRel 0) direct_true) = Some true.
Proof. vm_compute. reflexivity. Qed.
(** Record eta walks the constructor's telescope: the fields are compared
    at their declared types, read off the constructor, not inferred. *)
Example direct_record_fields_at_declared_types : direct_compare 64 [RE.vass direct_name direct_R] direct_R Sort.type0
 (R.tRel 0) (direct_box (R.tProj direct_projection (R.tRel 0))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_record_field_beta : direct_compare 64 [] direct_R Sort.type0
 (direct_box direct_beta_alias) (direct_box direct_true) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_fix_iota : direct_compare 64 [] direct_B Sort.type0
 (R.mkApps (R.tFix (direct_fix (R.tRel 0)) 0) [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_blocked_fix_body_refutation : direct_compare 96 direct_value_context direct_B Sort.type0
 (R.mkApps (R.tFix (direct_fix direct_true) 0) [R.tRel 0])
 (R.mkApps (R.tFix (direct_fix direct_false) 0) [R.tRel 0]) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_cofix_body_refutation : direct_compare 64 [] direct_C Sort.type0
 (R.tCoFix (direct_cofix direct_true) 0) (R.tCoFix (direct_cofix direct_false) 0) = Some false.
Proof. vm_compute. reflexivity. Qed.
(** Recursive bodies are compared at their declared type, so a body whose
    type cannot be inferred is still compared by reduction. *)
Definition direct_uninferable_cofix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_C;
     RB.dbody := R.mkApps (R.tLambda direct_name (R.tVar "unknown")
       (R.mkApps (R.tConstruct direct_coind 0 []) [direct_true])) [direct_true]; RB.rarg := 0 |}].
Example direct_cofix_body_at_declared_type : direct_compare 64 [] direct_C Sort.type0
 (R.tCoFix direct_uninferable_cofix 0) (R.tCoFix (direct_cofix direct_true) 0) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_cofix_projection : direct_compare 64 [] direct_B Sort.type0
 (R.tProj (mkProjection direct_stream 0 0) (R.tCoFix (direct_stream_block direct_true) 0)) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_sprop_irrelevance : direct_compare 0 [] direct_P Sort.sSProp (R.tRel 0) (R.tRel 1) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_sort_distinction : direct_compare 32 [] (R.tSort Sort.type0) Sort.type1
 (R.tSort Sort.sSProp) (R.tSort Sort.sProp) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_unresolved_universes : direct_compare 32 [] (R.tSort Sort.type1) (Sort.super Sort.type1)
 (R.tSort Sort.type0) (R.tSort Sort.type1) = None.
Proof. vm_compute. reflexivity. Qed.
Example direct_budget_exhaustion : direct_compare 0 [] direct_B Sort.type0 direct_true direct_false = None.
Proof. vm_compute. reflexivity. Qed.
Example direct_type_reader : direct_type 32 [] (R.mkApps direct_id [direct_true]) = Some direct_B.
Proof. vm_compute. reflexivity. Qed.
Example direct_constructor_type_reader : direct_type 32 [] (direct_box direct_true) = Some direct_R.
Proof. vm_compute. reflexivity. Qed.

(** The argument's relevance is read from the binder of the function's type,
    which typing makes irrelevant for a proof. *)
Example direct_proof_arguments_are_irrelevant :
 let Γ := [RE.vass direct_name direct_P; RE.vass direct_name direct_P;
           RE.vass direct_name (R.tProd {| binder_name := nAnon; binder_relevance := Irrelevant |}
             direct_P direct_B)] in
 direct_compare 64 Γ direct_B Sort.type0
   (R.mkApps (R.tRel 2) [R.tRel 0]) (R.mkApps (R.tRel 2) [R.tRel 1]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_prop_is_proof_relevant :
 direct_compare 32 [RE.vass direct_name (R.tRel 1);RE.vass direct_name (R.tRel 0);
     RE.vass direct_name (R.tSort Sort.sProp)]
   (R.tRel 2) Sort.sProp (R.tRel 0) (R.tRel 1) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_unresolved_instance_is_not_rejected :
 direct_compare 32 [] direct_B Sort.type0 (R.tConst direct_axiom_kn [])
   (R.tConst direct_axiom_kn [Universe.make LevelExpr.set]) = None.
Proof. vm_compute. reflexivity. Qed.
Example direct_missing_global_is_not_rejected :
 direct_compare 32 [] direct_B Sort.type0
   (R.tConst (MPfile [],"Missing") []) direct_true = None.
Proof. vm_compute. reflexivity. Qed.
Definition direct_proof_case_info : case_info :=
 {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_proof_predicate : R.predicate R.term :=
 {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name]; R.preturn := direct_B;
    R.pinvert := Some [direct_true] |}.
Example direct_singleton_guard_reduces_opaque_proof :
 direct_compare 64 [RE.vass direct_name direct_P] direct_B Sort.type0
   (R.tCase direct_proof_case_info direct_proof_predicate (R.tRel 0) [direct_branch direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
(** The guard instantiates the motive at the indices the match stores, as
    Rocq's [CaseInvert] does, so it reads nothing about the scrutinee: an
    unbound one is no obstacle, and a match that stores no indices is left
    undecided rather than guessed. *)
Example direct_singleton_guard_ignores_scrutinee :
 direct_compare 64 [] direct_B Sort.type0
   (R.tCase direct_proof_case_info direct_proof_predicate (R.tVar "unbound")
     [direct_branch direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.

(** The guard compares the motive applications unreduced, as the source
    rule states them, so its comparison takes the beta steps itself. *)
Example direct_singleton_guard_needs_no_sort_read :
 direct_head 5 []
   (R.tCase direct_proof_case_info direct_proof_predicate (R.tVar "unbound")
     [direct_branch direct_true]) = Some direct_true.
Proof. vm_compute. reflexivity. Qed.

Example direct_singleton_step_ignores_sort_callback :
 template_case_step direct_env template_exact_universes (direct_head 16)
   (fun _ _ => None)
   (template_compare_with 16 (template_compare_worker direct_env template_exact_universes 16))
   [] direct_proof_case_info direct_proof_predicate (R.tVar "unbound")
   [direct_branch direct_true] = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
Example direct_singleton_guard_needs_stored_indices :
 direct_compare 64 [RE.vass direct_name direct_P] direct_B Sort.type0
   (R.tCase direct_proof_case_info
     {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name];
        R.preturn := direct_B; R.pinvert := None |}
     (R.tRel 0) [direct_branch direct_true]) direct_true = None.
Proof. vm_compute. reflexivity. Qed.
(** Inferring the type of a match that stores its indices does not read the
    scrutinee either; without them it reads the scrutinee's type. The type is
    the motive applied to the indices and the scrutinee, unreduced, as the
    source rule states it. *)
Example direct_case_type_ignores_scrutinee :
 direct_type 8 [] (R.tCase direct_proof_case_info direct_proof_predicate (R.tVar "unbound")
   [direct_branch direct_true]) =
 Some (R.mkApps (R.tLambda direct_name direct_B
     (R.tLambda direct_name (R.mkApps (R.tInd direct_proof []) [R.tRel 0]) direct_B))
   [direct_true; R.tVar "unbound"]).
Proof. vm_compute. reflexivity. Qed.
Example direct_case_type_without_indices_reads_scrutinee :
 direct_type 8 [] (R.tCase direct_proof_case_info
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name];
      R.preturn := direct_B; R.pinvert := None |}
   (R.tVar "unbound") [direct_branch direct_true]) = None.
Proof. vm_compute. reflexivity. Qed.
Example direct_function_type_reader :
 direct_type 32 direct_function_context (R.tLambda direct_name direct_B
   (R.mkApps (R.tRel 1) [R.tRel 0])) = Some (direct_arrow direct_B direct_B).
Proof. vm_compute. reflexivity. Qed.
Definition direct_dependent_function_type :=
 R.tProd direct_name (R.tSort Sort.type0) (R.tProd direct_name (R.tRel 0) (R.tRel 1)).
Example direct_dependent_function_eta :
 direct_compare 128 [RE.vass direct_name direct_dependent_function_type]
 direct_dependent_function_type Sort.type1 (R.tRel 0)
 (R.tLambda direct_name (R.tSort Sort.type0)
   (R.tLambda direct_name (R.tRel 0) (R.mkApps (R.tRel 2) [R.tRel 1;R.tRel 0]))) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example direct_inferred_conversion :
 infer_template_conversion direct_env template_exact_universes 64 []
   (R.mkApps direct_id [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_inferred_type_failure :
 infer_template_conversion direct_env template_exact_universes 32 []
   (R.tEvar 0 []) direct_true = None.
Proof. vm_compute. reflexivity. Qed.
Definition direct_parameterized_record := mkInd (MPfile [],"DirectParameterizedRecord") 0.
Definition direct_parameterized_type A := R.mkApps (R.tInd direct_parameterized_record []) [A].
Definition direct_parameterized_body : RE.one_inductive_body :=
 {| RE.ind_name := "ParameterizedRecord"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
    RE.ind_type := direct_arrow (R.tSort Sort.type0) (R.tSort Sort.type0);
    RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
    RE.ind_ctors :=
     [{| RE.cstr_name := "parameterized_box";
         RE.cstr_args := [RE.vass direct_name (R.tRel 0)]; RE.cstr_indices := [];
         RE.cstr_type := direct_arrow (R.tSort Sort.type0)
           (direct_arrow (R.tRel 0) (R.mkApps (R.tRel 2) [R.tRel 1])); RE.cstr_arity := 1 |}];
    RE.ind_projs := [direct_projection_body "parameterized_field" (R.tRel 1)] |}.
Definition direct_parameterized_env : RE.global_declarations :=
 (direct_parameterized_record.(inductive_mind), RE.InductiveDecl
   {| RE.ind_finite := BiFinite; RE.ind_npars := 1;
      RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
      RE.ind_bodies := [direct_parameterized_body]; RE.ind_universes := Monomorphic_ctx;
      RE.ind_variance := None |}) :: direct_env.
Definition direct_parameterized_projection := mkProjection direct_parameterized_record 1 0.
Definition direct_parameterized_box A x := R.mkApps (R.tConstruct direct_parameterized_record 0 []) [A;x].
Example direct_parameterized_record_eta :
 isconv_template_direct direct_parameterized_env template_exact_universes 96
 [RE.vass direct_name (direct_parameterized_type direct_B)]
 (direct_parameterized_type direct_B) Sort.type0
 (R.tRel 0) (direct_parameterized_box direct_B (R.tProj direct_parameterized_projection (R.tRel 0))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_parameterized_record_field_refutation :
 isconv_template_direct direct_parameterized_env template_exact_universes 96 []
 (direct_parameterized_type direct_B) Sort.type0
 (direct_parameterized_box direct_B direct_true) (direct_parameterized_box direct_B direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_parameterized_constructor_inference :
 template_infer direct_parameterized_env template_exact_universes 64 []
   (direct_parameterized_box direct_B direct_true) = Some (direct_parameterized_type direct_B).
Proof. vm_compute. reflexivity. Qed.
Definition direct_field_case_info : case_info :=
 {| ci_ind := direct_wrapper; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_field_branch body : R.branch R.term := {| R.bcontext := [direct_name]; R.bbody := body |}.
Example direct_case_branch_binder_congruence :
 direct_compare 96 [RE.vass direct_name direct_W] direct_B Sort.type0
 (R.tCase direct_field_case_info direct_predicate (R.tRel 0) [direct_field_branch (R.tRel 0)])
 (R.tCase direct_field_case_info direct_predicate (R.tRel 0)
   [direct_field_branch (R.mkApps direct_id [R.tRel 0])]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_case_branch_binder_refutation :
 direct_compare 96 [RE.vass direct_name direct_W] direct_B Sort.type0
 (R.tCase direct_field_case_info direct_predicate (R.tRel 0) [direct_field_branch (R.tRel 0)])
 (R.tCase direct_field_case_info direct_predicate (R.tRel 0) [direct_field_branch direct_true]) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_universe_constraints_are_decided :
 template_sort_compare (template_constraint_universes UnivConstraintSet.empty)
   Sort.type0 Sort.type1 = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_universe_instance_constraints_are_decided :
 template_instance_compare (template_constraint_universes UnivConstraintSet.empty)
   [Universe.make LevelExpr.set] [Universe.make LevelExpr.type1] = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition direct_parameterized_constructor_type :=
 direct_arrow (R.tSort Sort.type0) (direct_arrow (R.tRel 0) (direct_parameterized_type (R.tRel 1))).
Example direct_partial_constructor_eta :
 isconv_template_direct direct_parameterized_env template_exact_universes 128 []
 direct_parameterized_constructor_type Sort.type1 (R.tConstruct direct_parameterized_record 0 [])
 (R.tLambda direct_name (R.tSort Sort.type0)
   (R.tLambda direct_name (R.tRel 0) (direct_parameterized_box (R.tRel 1) (R.tRel 0)))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_partial_inductive_eta :
 isconv_template_direct direct_parameterized_env template_exact_universes 96 []
 (direct_arrow (R.tSort Sort.type0) (R.tSort Sort.type0)) Sort.type1
 (R.tInd direct_parameterized_record [])
 (R.tLambda direct_name (R.tSort Sort.type0) (direct_parameterized_type (R.tRel 0))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Definition direct_parameterized_variant := mkInd (MPfile [],"DirectParameterizedVariant") 0.
Definition direct_parameterized_variant_type A := R.mkApps (R.tInd direct_parameterized_variant []) [A].
Definition direct_parameterized_variant_box A x := R.mkApps (R.tConstruct direct_parameterized_variant 0 []) [A;x].
Definition direct_parameterized_case_env : RE.global_declarations :=
 (direct_parameterized_variant.(inductive_mind), RE.InductiveDecl
   {| RE.ind_finite := Finite; RE.ind_npars := 1;
      RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
      RE.ind_bodies :=
       [{| RE.ind_name := "Variant"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
           RE.ind_type := direct_parameterized_body.(RE.ind_type); RE.ind_kelim := IntoAny;
           RE.ind_relevance := Relevant; RE.ind_ctors := direct_parameterized_body.(RE.ind_ctors);
           RE.ind_projs := [] |}];
      RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
Definition direct_parameterized_case_info : case_info :=
 {| ci_ind := direct_parameterized_variant; ci_npar := 1; ci_relevance := Relevant |}.
Definition direct_parameterized_predicate : R.predicate R.term :=
 {| R.puinst := []; R.pparams := [direct_B]; R.pcontext := [direct_name]; R.preturn := direct_B; R.pinvert := None |}.
Example direct_parameterized_iota :
 isconv_template_direct direct_parameterized_case_env template_exact_universes 96 [] direct_B Sort.type0
 (R.tCase direct_parameterized_case_info direct_parameterized_predicate
   (direct_parameterized_variant_box direct_B direct_true) [direct_field_branch (R.tRel 0)]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_parameterized_case_branch_congruence :
 isconv_template_direct direct_parameterized_case_env template_exact_universes 128
 [RE.vass direct_name (direct_parameterized_variant_type direct_B)] direct_B Sort.type0
 (R.tCase direct_parameterized_case_info direct_parameterized_predicate (R.tRel 0)
   [direct_field_branch (R.tRel 0)])
 (R.tCase direct_parameterized_case_info direct_parameterized_predicate (R.tRel 0)
   [direct_field_branch (R.mkApps direct_id [R.tRel 0])]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Definition direct_second_argument_fix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name;
     RB.dtype := direct_arrow direct_B (direct_arrow direct_B direct_B);
     RB.dbody := R.tLambda direct_name direct_B (R.tLambda direct_name direct_B (R.tRel 0)); RB.rarg := 1 |}].
Example direct_nested_partial_fix_unlocks_reduction :
 direct_compare 128 [] direct_B Sort.type0
 (R.tApp (R.tApp (R.tFix direct_second_argument_fix 0) [direct_false]) [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Definition direct_named_fix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_other_name; RB.dtype := direct_arrow direct_B direct_B;
     RB.dbody := R.tLambda direct_other_name direct_B (R.tRel 0); RB.rarg := 0 |}].
Example direct_fix_body_alpha_congruence :
 direct_compare 128 direct_value_context direct_B Sort.type0
 (R.mkApps (R.tFix (direct_fix (R.tRel 0)) 0) [R.tRel 0])
 (R.mkApps (R.tFix direct_named_fix 0) [R.tRel 0]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Definition direct_mutual_cofix last : RB.mfixpoint R.term :=
 (direct_cofix direct_true) ++ (direct_cofix last).
Example direct_later_cofix_body_refutation :
 direct_compare 128 [] direct_C Sort.type0
 (R.tCoFix (direct_mutual_cofix direct_false) 0)
 (R.tCoFix (direct_mutual_cofix direct_true) 0) = Some false.
Proof. vm_compute. reflexivity. Qed.
Definition direct_omega_lambda := R.tLambda direct_name direct_B (R.mkApps (R.tRel 0) [R.tRel 0]).
Example direct_nonterminating_raw_input_is_inconclusive :
 direct_compare 32 [] direct_B Sort.type0
 (R.mkApps direct_omega_lambda [direct_omega_lambda]) direct_true = None.
Proof. vm_compute. reflexivity. Qed.

(** Let-bindings in parameters and constructor telescopes are retained by
    Template declarations, although they are not explicit constructor arguments. *)
Definition direct_let_ind := mkInd (MPfile [],"DirectLetFields") 0.
Definition direct_let_parameters : RE.context :=
 [RE.vdef direct_name (R.tRel 0) (R.tSort Sort.type0);
  RE.vass direct_name (R.tSort Sort.type0)].
Definition direct_let_fields : RE.context :=
 [RE.vdef direct_name (R.tRel 0) (R.tRel 1); RE.vass direct_name (R.tRel 0)].
Definition direct_let_constructor : RE.constructor_body :=
 {| RE.cstr_name := "let_fields"; RE.cstr_args := direct_let_fields; RE.cstr_indices := [];
    RE.cstr_type := R.tProd direct_name (R.tSort Sort.type0)
      (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0)
        (R.tProd direct_name (R.tRel 0)
          (R.tLetIn direct_name (R.tRel 0) (R.tRel 1) (R.mkApps (R.tRel 4) [R.tRel 3]))));
    RE.cstr_arity := 1 |}.
Definition direct_let_env : RE.global_declarations :=
 (direct_let_ind.(inductive_mind),RE.InductiveDecl
  {| RE.ind_finite := Finite; RE.ind_npars := 1; RE.ind_params := direct_let_parameters;
     RE.ind_bodies :=
      [{| RE.ind_name := "LetFields"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
          RE.ind_type := R.tProd direct_name (R.tSort Sort.type0)
            (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0) (R.tSort Sort.type0));
          RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
          RE.ind_ctors := [direct_let_constructor]; RE.ind_projs := [] |}];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
Definition direct_let_case x body :=
 R.tCase {| ci_ind := direct_let_ind; ci_npar := 1; ci_relevance := Relevant |}
   direct_parameterized_predicate x
   [{| R.bcontext := [direct_name;direct_name]; R.bbody := body |}].
Example direct_parameter_let_is_materialized :
 template_parameter_values
   {| RE.ind_finite := Finite; RE.ind_npars := 1; RE.ind_params := direct_let_parameters;
      RE.ind_bodies := []; RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}
   [] [direct_B] = Some [direct_B;direct_B].
Proof. vm_compute. reflexivity. Qed.
Example direct_iota_materializes_constructor_lets :
 template_whnf direct_let_env template_exact_universes 64 []
   (direct_let_case (R.mkApps (R.tConstruct direct_let_ind 0 []) [direct_B;direct_true]) (R.tRel 0))
   = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
Example direct_branch_comparison_under_constructor_lets :
 isconv_template_direct direct_let_env template_exact_universes 128
   [RE.vass direct_name (R.mkApps (R.tInd direct_let_ind []) [direct_B])]
   direct_B Sort.type0 (direct_let_case (R.tRel 0) (R.tRel 0))
   (direct_let_case (R.tRel 0) (R.tRel 1)) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_branch_refutation_under_constructor_lets :
 isconv_template_direct direct_let_env template_exact_universes 128
   [RE.vass direct_name (R.mkApps (R.tInd direct_let_ind []) [direct_B])]
   direct_B Sort.type0 (direct_let_case (R.tRel 0) (R.tRel 0))
   (direct_let_case (R.tRel 0) direct_true) = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition direct_index_let_ind := mkInd (MPfile [],"DirectIndexLet") 0.
Definition direct_index_let_env : RE.global_declarations :=
 (direct_index_let_ind.(inductive_mind),RE.InductiveDecl (direct_block Finite
  {| RE.ind_name := "IndexLet"; RE.ind_indices := direct_let_parameters; RE.ind_sort := Sort.type1;
     RE.ind_type := R.tProd direct_name (R.tSort Sort.type0)
       (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0) (R.tSort Sort.type1));
     RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
     RE.ind_ctors := [{| RE.cstr_name := "index_let"; RE.cstr_args := []; RE.cstr_indices := [direct_B];
       RE.cstr_type := R.mkApps (R.tRel 0) [direct_B]; RE.cstr_arity := 0 |}]; RE.ind_projs := [] |})) :: direct_env.
(** A match's type is the motive applied to its indices, unreduced; these
    tests read its head to check that the indices were the right ones. *)
Definition direct_inferred_head Σ Γ t :=
 match template_infer Σ template_exact_universes 64 Γ t with
 | Some T => template_whnf Σ template_exact_universes 64 Γ T
 | None => None
 end.
Definition direct_index_let_case c body :=
 R.tCase {| ci_ind := direct_index_let_ind; ci_npar := 0; ci_relevance := Relevant |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name;direct_name];
      R.preturn := R.tRel 1; R.pinvert := None |} c [direct_branch body].
Definition direct_index_let_context :=
 [RE.vass direct_name (R.mkApps (R.tInd direct_index_let_ind []) [direct_B])].
Example direct_case_inference_materializes_index_lets :
 direct_inferred_head direct_index_let_env direct_index_let_context
   (direct_index_let_case (R.tRel 0) direct_true) = Some direct_B.
Proof. vm_compute. reflexivity. Qed.
(** Without stored indices, a scrutinee whose head reduces to a constructor
    shows them: here its declared type is unbound, so it cannot be typed. *)
Example direct_case_inference_reads_constructor_indices :
 direct_inferred_head direct_index_let_env
   [RE.vdef direct_name (R.tConstruct direct_index_let_ind 0 []) (R.tVar "unbound")]
   (direct_index_let_case (R.tRel 0) direct_true) = Some direct_B.
Proof. vm_compute. reflexivity. Qed.
(** The indices are read through the parameter and the fields: [tag A a]
    has index [a]. *)
Definition direct_tag_ind := mkInd (MPfile [],"DirectTag") 0.
Definition direct_tag_env : RE.global_declarations :=
 (direct_tag_ind.(inductive_mind),RE.InductiveDecl
  {| RE.ind_finite := Finite; RE.ind_npars := 1;
     RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
     RE.ind_bodies := [{| RE.ind_name := "Tag"; RE.ind_indices := [RE.vass direct_name (R.tRel 0)];
       RE.ind_sort := Sort.type0;
       RE.ind_type := R.tProd direct_name (R.tSort Sort.type0)
         (R.tProd direct_name (R.tRel 0) (R.tSort Sort.type0));
       RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
       RE.ind_ctors := [{| RE.cstr_name := "tag"; RE.cstr_args := [RE.vass direct_name (R.tRel 0)];
         RE.cstr_indices := [R.tRel 0];
         RE.cstr_type := R.tProd direct_name (R.tSort Sort.type0)
           (R.tProd direct_name (R.tRel 0) (R.mkApps (R.tRel 2) [R.tRel 1; R.tRel 0]));
         RE.cstr_arity := 1 |}]; RE.ind_projs := [] |}];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
Example direct_case_inference_reads_field_indices :
 direct_inferred_head direct_tag_env
   [RE.vdef direct_name (R.mkApps (R.tConstruct direct_tag_ind 0 []) [direct_B; direct_true])
     (R.tVar "unbound")]
   (R.tCase {| ci_ind := direct_tag_ind; ci_npar := 1; ci_relevance := Relevant |}
     {| R.puinst := []; R.pparams := [direct_B]; R.pcontext := [direct_name;direct_name];
        R.preturn := R.tRel 1; R.pinvert := None |} (R.tRel 0)
     [{| R.bcontext := [direct_name]; R.bbody := R.tRel 0 |}]) = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
Example direct_index_let_iota :
 isconv_template_direct direct_index_let_env template_exact_universes 64 [] direct_B Sort.type0
   (direct_index_let_case (R.tConstruct direct_index_let_ind 0 []) direct_true) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_index_let_branch_refutation :
 isconv_template_direct direct_index_let_env template_exact_universes 128 direct_index_let_context direct_B Sort.type0
   (direct_index_let_case (R.tRel 0) direct_true) (direct_index_let_case (R.tRel 0) direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.

(** The second record field depends on the first through a local definition. *)
Definition direct_dependent_record := mkInd (MPfile [],"DirectDependentRecord") 0.
Definition direct_D := R.tInd direct_dependent_record [].
Definition direct_dependent_projection k := mkProjection direct_dependent_record 0 k.
Definition direct_dependent_record_env : RE.global_declarations :=
 (direct_dependent_record.(inductive_mind),RE.InductiveDecl (direct_block BiFinite
  (direct_ind_body "DependentRecord" Sort.type1 Relevant
   [{| RE.cstr_name := "dependent_record";
       RE.cstr_args := [RE.vass direct_name (R.tRel 0);
         RE.vdef direct_name (R.tRel 0) (R.tSort Sort.type0);
         RE.vass direct_name (R.tSort Sort.type0)];
       RE.cstr_indices := [];
       RE.cstr_type := R.tProd direct_name (R.tSort Sort.type0)
         (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0)
           (R.tProd direct_name (R.tRel 0) (R.tRel 3))); RE.cstr_arity := 2 |}]
   [direct_projection_body "type" (R.tSort Sort.type0);
    direct_projection_body "value" (R.tProj (direct_dependent_projection 0) (R.tRel 0))]))) :: direct_env.
Example direct_dependent_record_projection_inference :
 template_infer direct_dependent_record_env template_exact_universes 64 [RE.vass direct_name direct_D]
   (R.tProj (direct_dependent_projection 1) (R.tRel 0)) =
 Some (R.tProj (direct_dependent_projection 0) (R.tRel 0)).
Proof. vm_compute. reflexivity. Qed.
Example direct_dependent_record_eta_through_let :
 isconv_template_direct direct_dependent_record_env template_exact_universes 128
   [RE.vass direct_name direct_D] direct_D Sort.type1 (R.tRel 0)
   (R.mkApps (R.tConstruct direct_dependent_record 0 [])
     [R.tProj (direct_dependent_projection 0) (R.tRel 0);
      R.tProj (direct_dependent_projection 1) (R.tRel 0)]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_dependent_record_field_refutation :
 isconv_template_direct direct_dependent_record_env template_exact_universes 128 [] direct_D Sort.type1
   (R.mkApps (R.tConstruct direct_dependent_record 0 []) [direct_B;direct_true])
   (R.mkApps (R.tConstruct direct_dependent_record 0 []) [direct_B;direct_false]) = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition direct_irrelevant_name : aname :=
 {| binder_name := nAnon; binder_relevance := Irrelevant |}.

(** Index-determined data permits large elimination, but the proof-field
    reconstruction rule must not synthesize irrelevant data projections. *)
Definition direct_indexed_data_ind := mkInd (MPfile [],"DirectIndexedData") 0.
Definition direct_indexed_data_env : RE.global_declarations :=
 (direct_indexed_data_ind.(inductive_mind), RE.InductiveDecl (direct_block Finite
   {| RE.ind_name := "IndexedData"; RE.ind_indices := [RE.vass direct_name direct_B];
      RE.ind_sort := Sort.sSProp; RE.ind_type := direct_arrow direct_B (R.tSort Sort.sSProp);
      RE.ind_kelim := IntoAny; RE.ind_relevance := Irrelevant;
      RE.ind_ctors := [{| RE.cstr_name := "indexed_data";
        RE.cstr_args := [RE.vass direct_name direct_B]; RE.cstr_indices := [R.tRel 0];
        RE.cstr_type := direct_arrow direct_B (R.mkApps (R.tRel 1) [R.tRel 0]);
        RE.cstr_arity := 1 |}]; RE.ind_projs := [] |})) :: direct_env.
Definition direct_indexed_data_case c :=
 R.tCase {| ci_ind := direct_indexed_data_ind; ci_npar := 0; ci_relevance := Relevant |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_irrelevant_name; direct_name];
      R.preturn := direct_B; R.pinvert := Some [direct_true] |}
   c [{| R.bcontext := [direct_name]; R.bbody := direct_true |}].

Example direct_indexed_data_does_not_use_proof_field_reconstruction :
 template_whnf direct_indexed_data_env template_exact_universes 64
   [RE.vass direct_irrelevant_name (R.mkApps (R.tInd direct_indexed_data_ind []) [direct_true])]
   (direct_indexed_data_case (R.tRel 0)) =
 Some (direct_indexed_data_case (R.tRel 0)).
Proof. vm_compute. reflexivity. Qed.

Definition direct_singleton_field_ind := mkInd (MPfile [],"DirectSingletonField") 0.
Definition direct_singleton_field_type := R.tInd direct_singleton_field_ind [].
Definition direct_singleton_field_info : case_info :=
 {| ci_ind := direct_singleton_field_ind; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_singleton_field_names := [direct_irrelevant_name;direct_irrelevant_name].
Definition direct_singleton_field_env : RE.global_declarations :=
 (direct_singleton_field_ind.(inductive_mind),RE.InductiveDecl (direct_block Finite
  (direct_ind_body "SingletonField" Sort.sSProp Irrelevant
   [{| RE.cstr_name := "singleton_field";
       RE.cstr_args := [RE.vdef direct_irrelevant_name (R.tRel 0) direct_P;
         RE.vass direct_irrelevant_name direct_P]; RE.cstr_indices := [];
       RE.cstr_type := R.tProd direct_irrelevant_name direct_P
         (R.tLetIn direct_irrelevant_name (R.tRel 0) direct_P (R.tRel 2)); RE.cstr_arity := 1 |}]
   []))) :: direct_env.
Definition direct_singleton_field_case relevance result body :=
 R.tCase {| ci_ind := direct_singleton_field_ind; ci_npar := 0; ci_relevance := relevance |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_irrelevant_name]; R.preturn := result;
      R.pinvert := Some [] |}
   (R.tRel 0) [{| R.bcontext := direct_singleton_field_names; R.bbody := body |}].
Example direct_singleton_field_projections_and_lets :
 template_whnf direct_singleton_field_env template_exact_universes 96
   [RE.vass direct_irrelevant_name direct_singleton_field_type]
   (direct_singleton_field_case Relevant direct_B
     (R.mkApps (R.tLambda direct_irrelevant_name direct_P direct_true) [R.tRel 0])) = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
Example direct_singleton_field_projection_stays_neutral :
 template_whnf direct_singleton_field_env template_exact_universes 96
   [RE.vass direct_irrelevant_name direct_singleton_field_type]
   (direct_singleton_field_case Irrelevant direct_P (R.tRel 1)) =
 Some (direct_singleton_field_case Irrelevant direct_P (R.tRel 1)).
Proof. vm_compute. reflexivity. Qed.

Definition direct_renamed_singleton_projection :=
 R.tCase {| ci_ind := direct_singleton_field_ind; ci_npar := 0; ci_relevance := Irrelevant |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_irrelevant_name]; R.preturn := direct_P;
      R.pinvert := Some [] |}
   (R.tRel 0)
   [{| R.bcontext := [{| binder_name := nNamed "alias"; binder_relevance := Irrelevant |};
       {| binder_name := nNamed "field"; binder_relevance := Irrelevant |}]; R.bbody := R.tRel 1 |}].

Example direct_singleton_projection_uses_canonical_constructor_names :
 template_whnf direct_singleton_field_env template_exact_universes 96
   [RE.vass direct_irrelevant_name direct_singleton_field_type]
   direct_renamed_singleton_projection =
 Some (direct_singleton_field_case Irrelevant direct_P (R.tRel 1)).
Proof. vm_compute. reflexivity. Qed.

(** A blocked recursive application can itself be the comparison type.
    Exposing its fixpoint head must still permit comparison of inhabitants. *)
Definition direct_type_fix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_arrow direct_B (R.tSort Sort.type0);
     RB.dbody := R.tLambda direct_name direct_B direct_B; RB.rarg := 0 |}].
Definition direct_blocked_type k := R.mkApps (R.tFix direct_type_fix 0) [R.tRel k].
Definition direct_blocked_type_context : RE.context :=
 [RE.vass direct_name (direct_blocked_type 1);
  RE.vass direct_name (direct_blocked_type 0); RE.vass direct_name direct_B].
Example direct_stuck_fix_type_refutation :
 direct_compare 32 direct_blocked_type_context (direct_blocked_type 2) Sort.type0
   (R.tRel 0) (R.tRel 1) = Some false.
Proof. vm_compute. reflexivity. Qed.
Definition direct_blocked_type_alias_context : RE.context :=
 [RE.vdef direct_name (R.tRel 0) (direct_blocked_type 1);
  RE.vass direct_name (direct_blocked_type 0); RE.vass direct_name direct_B].
Example direct_stuck_fix_type_acceptance :
 direct_compare 32 direct_blocked_type_alias_context (direct_blocked_type 2) Sort.type0
   (R.tRel 0) (R.tRel 1) = Some true.
Proof. vm_compute. reflexivity. Qed.

(** Sort reading must expose the trailing let retained by a saturated
    inductive arity before deciding a recursive argument's relevance. *)
Example direct_index_let_sort_reader :
 template_sort direct_index_let_env template_exact_universes 8 []
   (R.mkApps (R.tInd direct_index_let_ind []) [direct_B]) = Some (Sort.super Sort.type0).
Proof. vm_compute. reflexivity. Qed.

Definition direct_index_let_type_fix : RB.mfixpoint R.term :=
 let domain := R.mkApps (R.tInd direct_index_let_ind []) [direct_B] in
 [{| RB.dname := direct_name; RB.dtype := direct_arrow domain (R.tSort Sort.type0);
     RB.dbody := R.tLambda direct_name domain direct_B; RB.rarg := 0 |}].
Example direct_blocked_fix_reads_index_let_sort :
 let t := R.mkApps (R.tFix direct_index_let_type_fix 0) [R.tRel 0] in
 template_whnf direct_index_let_env template_exact_universes 8 direct_index_let_context t = Some t.
Proof. vm_compute. reflexivity. Qed.

Definition direct_let_constructor_fix : RB.mfixpoint R.term :=
 let domain := R.mkApps (R.tInd direct_let_ind []) [direct_B] in
 [{| RB.dname := direct_name; RB.dtype := direct_arrow domain direct_B;
     RB.dbody := R.tLambda direct_name domain direct_true; RB.rarg := 0 |}].
Example direct_fix_reads_constructor_type_with_trailing_let :
 template_whnf direct_let_env template_exact_universes 12 []
   (R.mkApps (R.tFix direct_let_constructor_fix 0)
     [R.mkApps (R.tConstruct direct_let_ind 0 []) [direct_B;direct_true]]) = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
