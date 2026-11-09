(* Distributed under the terms of the MIT license. *)
(** Normalizer-free comparisons, including recursive blocks and dependent walks. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

Definition family_attempt_answer {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ t u A s}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥) :=
  option_map conversion_answer
    (try_isconv_term_view_congruence wfΣ hInj hHeads hNorm hComparison Γ t u A s ht hu hs).


(** The production comparator has no executable normalizer argument. Its
    totality proof remains unevaluated in these computation tests. *)
Definition family_complete_answer {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ t u A s}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥) :=
  Some (conversion_answer (certified_view_comparison wfΣ hInj hHeads hNorm hComparison Γ t u A s ht hu hs)).

Definition attempt_distinct_instance_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a; view_level_b], UnivConstraintSet.empty);
     declarations := view_const_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.

Definition attempt_fix_other_rarg : mfixpoint :=
  map (fun d => {| dname := d.(dname); dtype := d.(dtype); dbody := d.(dbody);
    dsort := d.(dsort); rarg := 1 |}) (component_fix_two_block component_false).

(** Universe-equal annotations must not force deep normalization. *)
Definition attempt_metadata_sort := sType view_univ_a.
Definition attempt_metadata_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a],
       constraints_of_list [(view_univ_a, ConstraintType.Eq, Universe.make LevelExpr.set)]);
     declarations := component_recursive_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.
Definition attempt_change_sort (s : sort) (d : def sort term) : def sort term :=
  {| dname := d.(dname); dtype := d.(dtype); dsort := s;
     rarg := d.(rarg); dbody := d.(dbody) |}.

(** Both the type and its stored sort in the instantiated parameter
    telescope change syntax when the instance changes. *)
Definition attempt_poly_instance : Instance.t :=
  [Universe.make (LevelExpr.make (Level.lvar 0))].
Definition attempt_poly_sort := sType (Universe.make (LevelExpr.make (Level.lvar 0))).
Definition attempt_poly_ind : inductive :=
  {| inductive_mind := (MPfile [], "AttemptPoly"); inductive_ind := 0 |}.
Definition attempt_poly_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass component_name (Sort.super attempt_poly_sort) (tSort attempt_poly_sort)];
     ind_bodies := [{| ind_name := "AttemptPoly"; ind_indices := []; ind_sort := attempt_poly_sort;
       ind_type := tProd component_name (Sort.super attempt_poly_sort) (Sort.super attempt_poly_sort)
         (tSort attempt_poly_sort) (tSort attempt_poly_sort);
       ind_type_sort := Sort.super attempt_poly_sort; ind_kelim := Some IntoAny;
       ind_ctors := [{| cstr_name := "pack";
         cstr_args := [vass component_name attempt_poly_sort (tRel 0)];
         cstr_indices := [];
         cstr_type := tProd component_name (Sort.super attempt_poly_sort) attempt_poly_sort
           (tSort attempt_poly_sort)
           (tProd component_name attempt_poly_sort attempt_poly_sort (tRel 0)
             (tInd attempt_poly_ind attempt_poly_instance [tRel 1]));
         cstr_arity := 1 |}];
       ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Polymorphic_ctx ([nNamed "u"], UnivConstraintSet.empty);
     ind_variance := None |}.
Definition attempt_poly_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a; view_level_b],
       constraints_of_list [(view_univ_a, ConstraintType.Eq, view_univ_b)]);
     declarations := [(attempt_poly_ind.(inductive_mind), InductiveDecl attempt_poly_block)];
     retroknowledge := Retroknowledge.empty |}.
Definition attempt_poly_context :=
  [vass component_name (Sort.super (sType view_univ_a)) (tSort (sType view_univ_a))].
Definition attempt_poly_value_context :=
  vass component_name (sType view_univ_a) (tRel 0) :: attempt_poly_context.

Definition attempt_branch_name : aname := {| binder_name := nNamed "renamed"; binder_relevance := Relevant |}.
Definition attempt_alpha_param_case A last :=
  tCase {| ci_ind := component_param; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [A]; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_name Sort.type1 (component_P (tRel 0))]; preturn := component_B |}
    (tRel 0)
    [{| bcontext := [vass attempt_branch_name Sort.type0 (tRel 0)]; bbody := component_false |};
     {| bcontext := [vass attempt_branch_name Sort.type0 (tRel 0)]; bbody := last |}].

(** The predicates have different syntax, so solving one singleton guard
    does not populate the other guard's cache entry. *)
Definition attempt_guard_alias := tLetIn component_name Sort.type1
  (component_ByProof (tRel 0)) (tSort Sort.type0) (tRel 0) (tSort Sort.type0).
Fixpoint attempt_guard_chain (alias : bool) (depth : nat) (body : term) : term :=
  match depth with
  | 0 => body
  | S n => component_singleton_case
      (if alias then attempt_guard_alias else component_ByProof (tRel 0))
      (attempt_guard_chain alias n body)
  end.

Definition attempt_guard_family_type := tProd component_name Sort.type0 Sort.type1
  (component_ByProof component_unit) (tSort Sort.type0).
Definition attempt_guard_family_context := component_singleton_dependent_context ++
  [vass component_name Sort.type1 attempt_guard_family_type].
Definition attempt_guard_family_application alias :=
  tApp component_name Sort.type0 Sort.type1
    (component_ByProof (tRel 0)) (tSort Sort.type0) (tRel 2)
    (attempt_guard_chain alias 2 (tRel 1)).
Definition attempt_guard_product alias :=
  tProd component_name Sort.type0 Sort.type0 component_B
    (lift0 1 (attempt_guard_family_application alias)).

Definition attempt_guard_function_type :=
  tProd component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0).
Definition attempt_guard_function alias :=
  tLambda component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0)
    (lift0 1 (attempt_guard_family_application alias)).

Definition attempt_guard_constructor alias depth body :=
  tConstruct component_param 0 []
    [component_ByProof (tRel 0); attempt_guard_chain alias depth body].

Definition attempt_case_metadata inst ps t :=
  match t with
  | tCase ci p c brs => tCase ci
      {| pparams := p.(pparams); pindices := p.(pindices); puinst := inst; psort := ps;
         pcontext := p.(pcontext); preturn := p.(preturn) |} c brs
  | _ => t
  end.

Definition attempt_poly_case_context :=
  vass component_name (sType view_univ_a) (tInd attempt_poly_ind [view_univ_a] [tRel 0]) ::
  attempt_poly_context.
Definition attempt_poly_case inst ps :=
  tCase {| ci_ind := attempt_poly_ind; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [tRel 1]; pindices := []; puinst := inst; psort := ps;
       pcontext := [vass component_name attempt_poly_sort
         (tInd attempt_poly_ind attempt_poly_instance [tRel 0])]; preturn := tRel 2 |}
    (tRel 0)
    [{| bcontext := [vass component_name attempt_poly_sort (tRel 0)]; bbody := tRel 0 |}].

Definition attempt_poly_case_zeta_branch inst ps :=
  match attempt_poly_case inst ps with
  | tCase ci p c brs => tCase ci p c
      (map (fun br => {| bcontext := br.(bcontext);
        bbody := tLetIn component_name ps br.(bbody) (tRel 2) (tRel 0) (tRel 3) |}) brs)
  | t => t
  end.

Definition attempt_guard_record_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := view_record_env.(declarations) ++ component_singleton_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.
Definition attempt_guard_record alias :=
  tConstruct view_record_ind 0 [] [attempt_guard_family_application alias].

Definition attempt_guard_case_context := attempt_guard_family_context ++
  [vass component_name Sort.type0 component_B].
Definition attempt_guard_case first second :=
  tCase {| ci_ind := component_bool; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type1;
       pcontext := [vass component_name Sort.type0 component_B]; preturn := tSort Sort.type0 |}
    (tRel 3) [component_branch first; component_branch second].
Definition attempt_guard_other_argument :=
  tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
    (tRel 2) (attempt_guard_chain true 3 (tRel 4)).
Definition attempt_guard_param_case_context := attempt_guard_family_context ++
  [vass component_name Sort.type1 (component_P component_B)].
Definition attempt_guard_param_case A alias :=
  tCase {| ci_ind := component_param; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [A]; pindices := []; puinst := []; psort := Sort.type1;
       pcontext := [vass component_name Sort.type1 (component_P (tRel 0))]; preturn := tSort Sort.type0 |}
    (tRel 3)
    [{| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := tSort sSProp |};
     {| bcontext := [vass view_other_name Sort.type0 (tRel 0)];
         bbody := lift0 1 (attempt_guard_family_application alias) |}].

Definition attempt_guard_case_metadata_env : global_env_ext := empty_ext
  {| universes := attempt_metadata_env.(universes);
     declarations := component_singleton_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.

Definition attempt_guard_projection_context :=
  vass component_name Sort.type1
    (tInd view_par_ind [] [attempt_guard_family_application false]) :: attempt_guard_family_context.
Definition attempt_guard_parameter_projection alias :=
  view_par_proj [lift0 1 (attempt_guard_family_application alias)] (tRel 0).
Definition attempt_guard_observed_type := tInd view_par_ind [] [component_B].
Definition attempt_guard_observer_type := tProd component_name Sort.type0 Sort.type1
  (component_ByProof component_unit) attempt_guard_observed_type.
Definition attempt_guard_observer_context := component_singleton_dependent_context ++
  [vass component_name Sort.type1 attempt_guard_observer_type;
   vass component_name Sort.type0 (component_ByProof component_unit)].
Definition attempt_guard_observed_projection alias body :=
  view_par_proj [component_B]
    (tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) attempt_guard_observed_type
      (tRel 2) (attempt_guard_chain alias 2 body)).

Definition attempt_guard_bool_function_type := tProd component_name Sort.type0 Sort.type0
  (component_ByProof component_unit) component_B.
Definition attempt_guard_nested_case_context := component_singleton_dependent_context ++
  [vass component_name Sort.type0 attempt_guard_bool_function_type;
   vass component_name Sort.type0 component_B].
Definition attempt_guard_bool_application alias :=
  tApp component_name Sort.type0 Sort.type0 (component_ByProof (tRel 0)) component_B (tRel 2)
    (attempt_guard_chain alias 2 (tRel 1)).
Definition attempt_guard_case_bool alias :=
  tCase {| ci_ind := component_bool; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_name Sort.type0 component_B]; preturn := component_B |}
    (tRel 3) [component_branch (attempt_guard_bool_application alias); component_branch component_false].

Definition attempt_guard_nested_case alias :=
  tCase {| ci_ind := component_bool; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type1;
       pcontext := [vass component_name Sort.type0 component_B]; preturn := tSort Sort.type0 |}
    (attempt_guard_case_bool alias)
    [component_branch component_B; component_branch (tSort sSProp)].

Definition attempt_guard_fix_inner := tProd component_name Sort.type0 Sort.type1
  (component_ByProof component_unit) (tSort Sort.type0).
Definition attempt_guard_fix_type := tProd component_name Sort.type0 Sort.type1 component_B attempt_guard_fix_inner.
Definition attempt_guard_fix_block := [{| dname := component_name; dtype := attempt_guard_fix_type; dsort := Sort.type1;
  rarg := 0; dbody := tLambda component_name Sort.type0 Sort.type1 component_B attempt_guard_fix_inner
    (tLambda component_name Sort.type0 Sort.type1 (component_ByProof component_unit) (tSort Sort.type0) component_B) |}].
Definition attempt_guard_fix_context := component_singleton_dependent_context ++ [vass component_name Sort.type0 component_B].
Definition attempt_guard_fix_application alias :=
  tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
    (tApp component_name Sort.type0 Sort.type1 component_B attempt_guard_fix_inner (tFix attempt_guard_fix_block 0) (tRel 2))
    (attempt_guard_chain alias 2 (tRel 1)).

Definition attempt_guard_fix_body_type := tProd component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0).
Definition attempt_guard_fix_body_block alias := [{| dname := component_name;
  dtype := attempt_guard_fix_body_type; dsort := Sort.type1; rarg := 0;
  dbody := tLambda component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0)
    (lift0 2 (attempt_guard_family_application alias)) |}].
Definition attempt_guard_fix_body alias := tApp component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0)
  (tFix (attempt_guard_fix_body_block alias) 0) (tRel 3).

Definition attempt_guard_cofix_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := (component_coind.(inductive_mind), InductiveDecl component_coind_block) ::
       component_singleton_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.
Definition attempt_guard_cofix_function_type := tProd component_name Sort.type0 Sort.type0
  (component_ByProof component_unit) component_C.
Definition attempt_guard_cofix_function_block := [{| dname := component_name;
  dtype := attempt_guard_cofix_function_type; dsort := Sort.type0; rarg := 0;
  dbody := tLambda component_name Sort.type0 Sort.type0 (component_ByProof component_unit) component_C
    (component_next component_false) |}].
Definition attempt_guard_cofix_application alias body :=
  tApp component_name Sort.type0 Sort.type0 (component_ByProof (tRel 0)) component_C
    (tCoFix attempt_guard_cofix_function_block 0) (attempt_guard_chain alias 2 body).
Definition attempt_guard_cofix_body_block alias := [{| dname := component_name;
  dtype := component_C; dsort := Sort.type0; rarg := 0;
  dbody := component_next (lift0 1 (attempt_guard_bool_application alias)) |}].

Definition attempt_guard_function_domain (A : term) :=
  tProd component_name Sort.type0 Sort.type1 A (tSort Sort.type0).
Definition attempt_guard_function_observer_type :=
  tProd component_name Sort.type1 Sort.type1
    (attempt_guard_function_domain (component_ByProof component_unit)) (tSort Sort.type0).
Definition attempt_guard_function_observer_context := attempt_guard_family_context ++
  [vass component_name Sort.type1 attempt_guard_function_observer_type].
Definition attempt_guard_function_argument A alias :=
  tLambda component_name Sort.type0 Sort.type1 A (tSort Sort.type0)
    (lift0 1 (attempt_guard_family_application alias)).
Definition attempt_guard_observe_function A alias :=
  tApp component_name Sort.type1 Sort.type1 (attempt_guard_function_domain A) (tSort Sort.type0)
    (tRel 3) (attempt_guard_function_argument A alias).

Definition attempt_guard_parameterized_record A := tInd view_par_ind [] [A].
Definition attempt_guard_record_function_type := tProd component_name Sort.type0 Sort.type1
  (component_ByProof component_unit)
  (attempt_guard_parameterized_record (component_ByProof component_unit)).
Definition attempt_guard_record_observer_type := tProd component_name Sort.type1 Sort.type1
  (attempt_guard_parameterized_record (component_ByProof component_unit)) (tSort Sort.type0).
Definition attempt_guard_record_observer_context := component_singleton_dependent_context ++
  [vass component_name Sort.type1 attempt_guard_record_function_type;
   vass component_name Sort.type1 attempt_guard_record_observer_type].
Definition attempt_guard_record_application (dependent : bool) alias :=
  tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0))
    (attempt_guard_parameterized_record (component_ByProof (if dependent then tRel 1 else component_unit)))
    (tRel 2) (attempt_guard_chain alias 2 (tRel 1)).
Definition attempt_guard_observe_record (dependent : bool) alias :=
  tApp component_name Sort.type1 Sort.type1
    (attempt_guard_parameterized_record (component_ByProof (if dependent then tRel 0 else component_unit)))
    (tSort Sort.type0) (tRel 3) (attempt_guard_record_application dependent alias).

(** A block mismatch must remain decidable after paired comparisons of its
    dependent application annotations. *)
Definition attempt_guard_recursive_result_context :=
  vass component_name Sort.type0 (attempt_guard_family_application false) ::
  (attempt_guard_family_context ++
    [vass component_name Sort.type0 component_B; vass component_name Sort.type0 component_B]).
Definition attempt_guard_recursive_result alias := lift0 1 (attempt_guard_family_application alias).
Definition attempt_guard_recursive_result_type alias :=
  tProd component_name Sort.type0 Sort.type0 component_B
    (tProd component_name Sort.type0 Sort.type0 component_B
      (lift0 2 (attempt_guard_recursive_result alias))).
Definition attempt_guard_recursive_result_block alias recursive_argument :=
  [{| dname := component_name; dtype := attempt_guard_recursive_result_type alias;
      dsort := Sort.type0; rarg := recursive_argument;
      dbody := lift0 1
        (tLambda component_name Sort.type0 Sort.type0 component_B
          (tProd component_name Sort.type0 Sort.type0 component_B
            (lift0 2 (attempt_guard_recursive_result alias)))
          (tLambda component_name Sort.type0 Sort.type0 component_B
            (lift0 2 (attempt_guard_recursive_result alias)) (tRel 2))) |}].
Definition attempt_guard_recursive_result_application alias recursive_argument :=
  tApp component_name Sort.type0 Sort.type0 component_B
    (lift0 1 (attempt_guard_recursive_result alias))
    (tApp component_name Sort.type0 Sort.type0 component_B
      (tProd component_name Sort.type0 Sort.type0 component_B
        (lift0 2 (attempt_guard_recursive_result alias)))
      (tFix (attempt_guard_recursive_result_block alias recursive_argument) 0) (tRel 4)) (tRel 5).

(** A right guard is cached in its original context. Transporting its neutral
    evidence must not run that guard again in the common context. *)
Local Open Scope string_scope.

End GuardParameters.
