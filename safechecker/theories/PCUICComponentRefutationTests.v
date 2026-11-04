(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSize.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Set Default Goal Selector "!".
Local Open Scope string_scope.

Definition component_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition component_bool : inductive := {| inductive_mind := (MPfile [], "ComponentBool"); inductive_ind := 0 |}.
Definition component_indexed : inductive := {| inductive_mind := (MPfile [], "ComponentIndexed"); inductive_ind := 0 |}.
Definition component_B := tInd component_bool [] [].
Definition component_I b := tInd component_indexed [] [b].
Definition component_false := tConstruct component_bool 0 [] [].
Definition component_true := tConstruct component_bool 1 [] [].
Definition component_bool_ctor name : constructor_body :=
  {| cstr_name := name; cstr_args := []; cstr_indices := []; cstr_type := component_B; cstr_arity := 0 |}.
Definition component_block body : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := []; ind_bodies := [body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
(** A parameter changes the instantiated field context of each branch. *)
Definition component_param : inductive :=
  {| inductive_mind := (MPfile [], "ComponentParam"); inductive_ind := 0 |}.
Definition component_P A := tInd component_param [] [A].
Definition component_param_ctor name : constructor_body :=
  {| cstr_name := name; cstr_args := [vass component_name Sort.type0 (tRel 0)];
     cstr_indices := []; cstr_arity := 1;
     cstr_type := tProd component_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tProd component_name Sort.type0 Sort.type1 (tRel 0) (component_P (tRel 1))) |}.
Definition component_param_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass component_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [{| ind_name := "ComponentParam"; ind_indices := []; ind_sort := Sort.type1;
       ind_type := tProd component_name Sort.type1 (Sort.super Sort.type1)
         (tSort Sort.type0) (tSort Sort.type1);
       ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
       ind_ctors := [component_param_ctor "left"; component_param_ctor "right"];
       ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition component_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(component_param.(inductive_mind), InductiveDecl component_param_block);
        (component_indexed.(inductive_mind), InductiveDecl (component_block
         {| ind_name := "ComponentIndexed"; ind_indices := [vass component_name Sort.type0 component_B];
            ind_sort := Sort.type0;
            ind_type := tProd component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0);
            ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
            ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}));
        (component_bool.(inductive_mind), InductiveDecl (component_block
         {| ind_name := "ComponentBool"; ind_indices := []; ind_sort := Sort.type0;
            ind_type := tSort Sort.type0; ind_type_sort := Sort.type1;
            ind_kelim := Some IntoAny;
            ind_ctors := [component_bool_ctor "false"; component_bool_ctor "true"];
            ind_projs := []; ind_relevance := Relevant |}))];
     retroknowledge := Retroknowledge.empty |}.
Definition component_info : case_info :=
  {| ci_ind := component_bool; ci_npar := 0; ci_relevance := Relevant |}.
Definition component_predicate r s : predicate term :=
  {| pparams := []; pindices := []; puinst := [];
     pcontext := [vass component_name Sort.type0 component_B]; preturn := r; psort := s |}.
Definition component_branch b : branch term := {| bcontext := []; bbody := b |}.
Definition component_case r s c f t := tCase component_info (component_predicate r s) c
  [component_branch f; component_branch t].
Definition component_function_type := tProd component_name Sort.type0 Sort.type0 component_B component_B.
Definition component_identity := tLambda component_name Sort.type0 Sort.type0 component_B component_B (tRel 0).

(** Two motives agree when instantiated at the actual scrutinee, while their
    open returns are different: [I self] versus [I c]. *)
Definition component_dependent_function := tProd component_name Sort.type0 Sort.type0 component_B (component_I (tRel 0)).
Definition component_return_context :=
  [vass component_name Sort.type0 component_B; vass component_name Sort.type0 component_dependent_function].
Definition component_dependent_apply b :=
  tApp component_name Sort.type0 Sort.type0 component_B (component_I (tRel 0)) (tRel 1) b.
Definition component_return_left := component_case (component_I (tRel 0)) Sort.type0 (tRel 0)
  (component_dependent_apply component_false) (component_dependent_apply component_true).
Definition component_return_right := component_case (component_I (tRel 1)) Sort.type0 (tRel 0)
  (component_dependent_apply (tRel 0)) (component_dependent_apply (tRel 0)).
Definition component_value_context := [vass component_name Sort.type0 component_B].
Definition component_value_case c last :=
  component_case component_B Sort.type0 c component_false last.

Definition component_zeta_B := tLetIn component_name Sort.type1 component_B
  (tSort Sort.type0) (tRel 0) (tSort Sort.type0).
Definition component_param_context := [vass component_name Sort.type1 (component_P component_B)].
Definition component_param_case A last :=
  tCase {| ci_ind := component_param; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [A]; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_name Sort.type1 (component_P (tRel 0))]; preturn := component_B |}
    (tRel 0)
    [{| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := component_false |};
     {| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := last |}].
Definition component_product_codomain :=
  tProd component_name Sort.type0 Sort.type0 component_B component_function_type.

Definition component_param_iota :=
  tCase {| ci_ind := component_param; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [component_B]; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_name Sort.type1 (component_P (tRel 0))]; preturn := component_B |}
    (tConstruct component_param 0 [] [component_B; component_true])
    [{| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := tRel 0 |};
     {| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := tRel 0 |}].

(** Recursive blocks use Bool fields so failed body comparisons have a concrete
    observable difference. All declarations have the same stored sort. *)
Definition component_coind : inductive :=
  {| inductive_mind := (MPfile [], "ComponentCoind"); inductive_ind := 0 |}.
Definition component_C := tInd component_coind [] [].
Definition component_coind_block : mutual_inductive_body :=
  {| ind_finite := CoFinite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [{| ind_name := "ComponentCoind"; ind_indices := []; ind_sort := Sort.type0;
       ind_type := tSort Sort.type0; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
       ind_ctors := [{| cstr_name := "next"; cstr_args := [vass component_name Sort.type0 component_B];
         cstr_indices := []; cstr_type := tProd component_name Sort.type0 Sort.type0 component_B component_C;
         cstr_arity := 1 |}]; ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition component_recursive_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := (component_coind.(inductive_mind), InductiveDecl component_coind_block) ::
       component_env.(declarations); retroknowledge := Retroknowledge.empty |}.
Definition component_next b := tConstruct component_coind 0 [] [b].
Definition component_recursive_def ty body : def sort term :=
  {| dname := component_name; dtype := ty; dsort := Sort.type0; rarg := 0; dbody := body |}.
Definition component_fix_def b := component_recursive_def component_function_type
  (tLambda component_name Sort.type0 Sort.type0 component_B component_B b).
Definition component_fix_block b := [component_fix_def b].
Definition component_mutual_fix_block b := [component_fix_def component_false; component_fix_def b].
Definition component_cofix_def b := component_recursive_def component_C (component_next b).
Definition component_mutual_cofix_block b := [component_cofix_def component_false; component_cofix_def b].
Definition component_fix_apply ds a := tApp component_name Sort.type0 Sort.type0
  component_B component_B (tFix ds 0) a.
Definition component_fix_changed_type :=
  [component_fix_def component_false;
   component_recursive_def component_product_codomain
     (tLambda component_name Sort.type0 Sort.type0 component_B component_function_type component_identity)].
Definition component_cofix_changed_type :=
  [component_cofix_def component_false;
   component_recursive_def (tProd component_name Sort.type0 Sort.type0 component_B component_C)
     (tLambda component_name Sort.type0 Sort.type0 component_B component_C (component_next component_false))].

Definition component_cofix_function_type := tProd component_name Sort.type0 Sort.type0 component_B component_C.
Definition component_cofix_function_block b :=
  [component_recursive_def component_cofix_function_type
    (tLambda component_name Sort.type0 Sort.type0 component_B component_C (component_next b))].
Definition component_cofix_apply b := tApp component_name Sort.type0 Sort.type0 component_B component_C
  (tCoFix (component_cofix_function_block b) 0) component_false.
Definition component_fix_two_type := tProd component_name Sort.type0 Sort.type0 component_B component_function_type.
Definition component_fix_two_block b :=
  [component_recursive_def component_fix_two_type
    (tLambda component_name Sort.type0 Sort.type0 component_B component_function_type
      (tLambda component_name Sort.type0 Sort.type0 component_B component_B b))].
Definition component_fix_two_apply b arg := tApp component_name Sort.type0 Sort.type0 component_B component_B
  (tApp component_name Sort.type0 Sort.type0 component_B component_function_type
    (tFix (component_fix_two_block b) 0) (tRel 0)) arg.

Definition component_zeta_false := tLetIn component_name Sort.type0 component_false component_B
  (tRel 0) component_B.

Definition component_fix_later_block :=
  [{| dname := component_name; dtype := component_fix_two_type; dsort := Sort.type0; rarg := 1;
      dbody := tLambda component_name Sort.type0 Sort.type0 component_B component_function_type
        (tLambda component_name Sort.type0 Sort.type0 component_B component_B (tRel 0)) |}].
Definition component_fix_binary_apply ds first last :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B
    (tApp component_name Sort.type0 Sort.type0 component_B component_function_type (tFix ds 0) first) last.
Definition component_fix_argument_beta :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B component_identity component_true.

(** A coinductive record is observed through projections. Its tail keeps the
    recursion guarded while its head makes unfolding computationally visible. *)
Definition component_observed : inductive :=
  {| inductive_mind := (MPfile [], "ComponentObserved"); inductive_ind := 0 |}.
Definition component_O := tInd component_observed [] [].
Definition component_observed_block : mutual_inductive_body :=
  {| ind_finite := CoFinite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [{| ind_name := "ComponentObserved"; ind_indices := []; ind_sort := Sort.type0;
       ind_type := tSort Sort.type0; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
       ind_ctors := [{| cstr_name := "next";
         cstr_args := [vass component_name Sort.type0 component_O; vass component_name Sort.type0 component_B];
         cstr_indices := []; cstr_arity := 2;
         cstr_type := tProd component_name Sort.type0 Sort.type0 component_B
           (tProd component_name Sort.type0 Sort.type0 component_O component_O) |}];
       ind_projs := [{| proj_name := "head"; proj_relevance := Relevant;
                       proj_type := component_B; proj_sort := Sort.type0 |};
                     {| proj_name := "tail"; proj_relevance := Relevant;
                       proj_type := component_O; proj_sort := Sort.type0 |}];
       ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition component_observed_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := (component_observed.(inductive_mind), InductiveDecl component_observed_block) ::
       component_env.(declarations); retroknowledge := Retroknowledge.empty |}.
Definition component_observed_cofix b :=
  [component_recursive_def component_O (tConstruct component_observed 0 [] [b; tRel 0])].
Definition component_observe c := tProj (mkProjection component_observed 0 0) [] [] Sort.type0 c.

(** Singleton SProp elimination can observe a stuck proof when the branch
    result type agrees with the motive at that proof. *)
Definition component_irrelevant_name : aname := {| binder_name := nAnon; binder_relevance := Irrelevant |}.
Definition component_sunit : inductive :=
  {| inductive_mind := (MPfile [], "ComponentSUnit"); inductive_ind := 0 |}.
Definition component_U := tInd component_sunit [] [].
Definition component_unit := tConstruct component_sunit 0 [] [].
Definition component_byproof : inductive :=
  {| inductive_mind := (MPfile [], "ComponentByProof"); inductive_ind := 0 |}.
Definition component_ByProof c := tInd component_byproof [] [c].
Definition component_singleton_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(component_byproof.(inductive_mind), InductiveDecl (component_block
          {| ind_name := "ComponentByProof"; ind_indices := [vass component_irrelevant_name sSProp component_U];
             ind_sort := Sort.type0;
             ind_type := tProd component_irrelevant_name sSProp Sort.type1 component_U (tSort Sort.type0);
             ind_type_sort := Sort.type1; ind_kelim := Some IntoAny; ind_ctors := [];
             ind_projs := []; ind_relevance := Relevant |}));
        (component_sunit.(inductive_mind), InductiveDecl (component_block
          {| ind_name := "ComponentSUnit"; ind_indices := []; ind_sort := sSProp;
             ind_type := tSort sSProp; ind_type_sort := Sort.super sSProp; ind_kelim := Some IntoAny;
             ind_ctors := [{| cstr_name := "unit"; cstr_args := []; cstr_indices := [];
               cstr_type := component_U; cstr_arity := 0 |}]; ind_projs := []; ind_relevance := Irrelevant |}))]
       ++ component_env.(declarations); retroknowledge := Retroknowledge.empty |}.
Definition component_singleton_case result body :=
  tCase {| ci_ind := component_sunit; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_irrelevant_name sSProp component_U]; preturn := result |}
    (tRel 0) [component_branch body].
Definition component_singleton_context := [vass component_irrelevant_name sSProp component_U].
Definition component_singleton_dependent_context :=
  [vass component_irrelevant_name sSProp component_U;
   vass component_name Sort.type0 (component_ByProof component_unit)].

Definition component_singleton_function_application :=
  tApp component_name Sort.type0 Sort.type0 component_B component_B
    (component_singleton_case component_function_type component_identity) component_true.
Definition component_singleton_type_case :=
  tCase {| ci_ind := component_sunit; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type1;
       pcontext := [vass component_irrelevant_name sSProp component_U]; preturn := tSort Sort.type0 |}
    (tRel 0) [component_branch component_function_type].
Definition component_zeta_identity :=
  tLambda component_name Sort.type0 Sort.type0 component_B component_B
    (tLetIn component_name Sort.type0 (tRel 0) component_B (tRel 0) component_B).

Definition component_eqfalse : inductive :=
  {| inductive_mind := (MPfile [], "ComponentEqFalse"); inductive_ind := 0 |}.
Definition component_EqFalse b := tInd component_eqfalse [] [b].
Definition component_singleton_extra_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(component_eqfalse.(inductive_mind), InductiveDecl (component_block
         {| ind_name := "ComponentEqFalse"; ind_indices := [vass component_name Sort.type0 component_B];
            ind_sort := sSProp;
            ind_type := tProd component_name Sort.type0 (Sort.super sSProp) component_B (tSort sSProp);
            ind_type_sort := Sort.sort_of_product Sort.type0 (Sort.super sSProp);
            ind_kelim := Some IntoAny;
            ind_ctors := [{| cstr_name := "refl"; cstr_args := []; cstr_indices := [component_false];
              cstr_type := component_EqFalse component_false; cstr_arity := 0 |}];
            ind_projs := []; ind_relevance := Irrelevant |}));
        (component_observed.(inductive_mind), InductiveDecl component_observed_block)]
       ++ component_singleton_env.(declarations); retroknowledge := Retroknowledge.empty |}.
Definition component_failed_guard_context :=
  [vass component_irrelevant_name sSProp (component_EqFalse component_true);
   vass component_name Sort.type0 (component_I component_false)].
Definition component_failed_guard_case :=
  tCase {| ci_ind := component_eqfalse; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := [component_true]; puinst := []; psort := Sort.type0;
       pcontext := [vass component_irrelevant_name sSProp (component_EqFalse (tRel 0));
                    vass component_name Sort.type0 component_B];
       preturn := component_I (tRel 1) |}
    (tRel 0) [component_branch (tRel 1)].

Definition component_stuck_case body :=
  tCase {| ci_ind := component_eqfalse; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := [component_true]; puinst := []; psort := Sort.type0;
       pcontext := [vass component_irrelevant_name sSProp (component_EqFalse (tRel 0));
                    vass component_name Sort.type0 component_B];
       preturn := component_I (tRel 1) |}
    (tRel 0) [component_branch body].
Definition component_stuck_case_zeta :=
  component_stuck_case (tLetIn component_name Sort.type0 (tRel 1) (component_I component_false)
    (tRel 0) (component_I component_false)).
Definition component_failed_guard_two_values :=
  [vass component_irrelevant_name sSProp (component_EqFalse component_true);
   vass component_name Sort.type0 (component_I component_false);
   vass component_name Sort.type0 (component_I component_false)].
