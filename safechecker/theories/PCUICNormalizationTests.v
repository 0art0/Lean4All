(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICNormalization TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope string_scope.

Definition norm_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition norm_bool : inductive := {| inductive_mind := (MPfile [], "NormBool"); inductive_ind := 0 |}.
Definition norm_pair : inductive := {| inductive_mind := (MPfile [], "NormPair"); inductive_ind := 0 |}.
Definition norm_stream : inductive := {| inductive_mind := (MPfile [], "NormStream"); inductive_ind := 0 |}.
Definition norm_B := tInd norm_bool [] [].
Definition norm_P := tInd norm_pair [] [].
Definition norm_S := tInd norm_stream [] [].
Definition norm_false := tConstruct norm_bool 0 [] [].
Definition norm_true := tConstruct norm_bool 1 [] [].

Definition norm_bool_constructor name : constructor_body :=
  {| cstr_name := name; cstr_args := []; cstr_indices := []; cstr_type := norm_B; cstr_arity := 0 |}.
Definition norm_pair_constructor : constructor_body :=
  {| cstr_name := "pair"; cstr_args := [vass norm_name Sort.type0 norm_B];
     cstr_indices := []; cstr_type := tProd norm_name Sort.type0 Sort.type0 norm_B norm_P; cstr_arity := 1 |}.
Definition norm_stream_constructor : constructor_body :=
  {| cstr_name := "next"; cstr_args := [vass norm_name Sort.type0 norm_S];
     cstr_indices := []; cstr_type := tProd norm_name Sort.type0 Sort.type0 norm_S norm_S; cstr_arity := 1 |}.
Definition norm_projection_body : projection_body :=
  {| proj_name := "field"; proj_relevance := Relevant; proj_type := norm_B; proj_sort := Sort.type0 |}.
Definition norm_ind_body name ctors projections : one_inductive_body :=
  {| ind_name := name; ind_indices := []; ind_sort := Sort.type0; ind_type := tSort Sort.type0;
     ind_type_sort := Sort.type1; ind_kelim := Some IntoAny; ind_ctors := ctors;
     ind_projs := projections; ind_relevance := Relevant |}.
Definition norm_block finite body : mutual_inductive_body :=
  {| ind_finite := finite; ind_npars := 0; ind_params := []; ind_bodies := [body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition norm_environment : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(norm_pair.(inductive_mind), InductiveDecl (norm_block BiFinite
          (norm_ind_body "NormPair" [norm_pair_constructor] [norm_projection_body])));
        (norm_bool.(inductive_mind), InductiveDecl (norm_block Finite
          (norm_ind_body "NormBool" [norm_bool_constructor "false"; norm_bool_constructor "true"] [])));
        (norm_stream.(inductive_mind), InductiveDecl (norm_block CoFinite
          (norm_ind_body "NormStream" [norm_stream_constructor] [])))];
     retroknowledge := Retroknowledge.empty |}.
Definition norm_projection : projection :=
  {| proj_ind := norm_pair; proj_npars := 0; proj_arg := 0 |}.
Definition norm_identity_type := tProd norm_name Sort.type0 Sort.type0 norm_B norm_B.
Definition norm_identity := tLambda norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 0).
Definition norm_identity_app := tApp norm_name Sort.type0 Sort.type0 norm_B norm_B norm_identity norm_true.
Definition norm_fix : mfixpoint :=
  [{| dname := norm_name; dtype := norm_identity_type; dsort := Sort.type0;
      dbody := norm_identity; rarg := 0 |}].
Definition norm_cofix : mfixpoint :=
  [{| dname := norm_name; dtype := norm_S; dsort := Sort.type0;
      dbody := tConstruct norm_stream 0 [] [tRel 0]; rarg := 0 |}].
Definition norm_predicate : predicate term :=
  {| puinst := []; pparams := []; pindices := [];
     pcontext := [vass norm_name Sort.type0 norm_B]; preturn := norm_B; psort := Sort.type0 |}.
Definition norm_case_info : case_info := {| ci_ind := norm_bool; ci_npar := 0; ci_relevance := Relevant |}.
Definition norm_branches : list (branch term) :=
  [{| bcontext := []; bbody := norm_false |}; {| bcontext := []; bbody := norm_true |}].

Section Execution.
Context {gc : GuardChecker}.
Local Instance flags : checker_flags := sprop_checker_flags.
Context (wfΣ : wf norm_environment)
  (guards : forall kind Γ ds, {guard kind norm_environment Γ ds} + {~ guard kind norm_environment Γ ds}).
Local Abbreviation run := (run_normalization (sq wfΣ) guards).
Local Abbreviation normalize := (normalize_with_fuel (sq wfΣ) guards).

Example universe_reflexivity : normal_sort_eqb UnivConstraintSet.empty Sort.type0 Sort.type0 = true.
Proof. vm_compute. reflexivity. Qed.

Example universe_distinction : normal_sort_eqb UnivConstraintSet.empty Sort.type0 Sort.type1 = false.
Proof. vm_compute. reflexivity. Qed.

Example universe_constraint_equality :
  let u := Universe.make (Level.level "u", 0) in
  let v := Universe.make (Level.level "v", 0) in
  normal_universe_eqb (UnivConstraintSet.singleton (u, ConstraintType.Eq, v)) u v = true.
Proof. vm_compute. reflexivity. Qed.

Definition computed_head_view fuel Γ t :=
  match run fuel (task_head Γ t) with Some head => Some head.(head_term) | None => None end.
Definition computed_form fuel Γ t A s :=
  match normalize fuel Γ t A s with Some out => Some out.(normalized_term) | None => None end.

Example head_beta : computed_head_view 8 [] norm_identity_app = Some norm_true.
Proof. vm_compute. reflexivity. Qed.

Example deep_beta : computed_form 5 [] norm_identity_app norm_B Sort.type0 =
  Some (nfConstruct norm_bool 1 nfNil nfNil).
Proof. vm_compute. reflexivity. Qed.

(** Recovery's head-exposure fallback can read the computed certificate. *)
Example concrete_head_extraction :
  match normalize 5 [] norm_identity_app norm_B Sort.type0 with
  | Some out => match normal_head out.(normalization_derivation) eq_refl with
      | existT u _ => u = norm_true end
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Example head_iota : computed_head_view 10 []
    (tCase norm_case_info norm_predicate norm_true norm_branches) = Some norm_true.
Proof. vm_compute. reflexivity. Qed.

Example head_projection : computed_head_view 10 []
    (tProj norm_projection [] [] Sort.type0 (tConstruct norm_pair 0 [] [norm_true])) = Some norm_true.
Proof. vm_compute. reflexivity. Qed.

(** Case analysis cannot unfold a cofixpoint scrutinee. *)
Example head_cofix_case_rejected : computed_head_view 15 []
    (tCase {| ci_ind := norm_stream; ci_npar := 0; ci_relevance := Relevant |}
      {| puinst := []; pparams := []; pindices := [];
         pcontext := [vass norm_name Sort.type0 norm_S]; preturn := norm_B; psort := Sort.type0 |}
      (tCoFix norm_cofix 0)
      [{| bcontext := [vass norm_name Sort.type0 norm_S]; bbody := norm_true |}]) = None.
Proof. vm_compute. reflexivity. Qed.

Example head_cofix_projection : computed_head_view 15 []
    (tProj norm_projection [] [] Sort.type0
      (tCoFix [{| dname := norm_name; dtype := norm_P; dsort := Sort.type0;
                 dbody := tConstruct norm_pair 0 [] [norm_true]; rarg := 0 |}] 0)) = Some norm_true.
Proof. vm_compute. reflexivity. Qed.

Example head_fixpoint : computed_head_view 20 []
    (mkApps (tFix norm_fix 0) [mk_app_annot norm_name Sort.type0 Sort.type0 norm_B norm_B norm_true]) = Some norm_true.
Proof. vm_compute. reflexivity. Qed.

(** A stuck recursive argument preserves neutrality of the source, rather
    than merely producing a neutral endpoint after reduction. *)
Definition computed_source_neutral fuel Γ t :=
  match run fuel (task_head Γ t) with
  | Some head => option_map (fun _ => true) head.(head_source_neutral)
  | None => None
  end.

Example stuck_fixpoint_source_neutral :
  computed_source_neutral 8 [vass norm_name Sort.type0 norm_B]
    (mkApps (tFix norm_fix 0)
      [mk_app_annot norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 0)]) = Some true.
Proof. vm_compute. reflexivity. Qed.

Definition norm_binary_type := tProd norm_name Sort.type0 Sort.type0 norm_B norm_identity_type.
Definition norm_binary_fix recarg : mfixpoint :=
  [{| dname := norm_name; dtype := norm_binary_type; dsort := Sort.type0; rarg := recarg;
      dbody := tLambda norm_name Sort.type0 Sort.type0 norm_B norm_identity_type norm_identity |}].
Definition norm_binary_apply recarg a b := mkApps (tFix (norm_binary_fix recarg) 0)
  [mk_app_annot norm_name Sort.type0 Sort.type0 norm_B norm_identity_type a;
   mk_app_annot norm_name Sort.type0 Sort.type0 norm_B norm_B b].

Example stuck_fixpoint_source_neutral_with_prefix :
  computed_source_neutral 8 [vass norm_name Sort.type0 norm_B]
    (norm_binary_apply 1 norm_true (tRel 0)) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example stuck_fixpoint_source_neutral_with_suffix :
  computed_source_neutral 8 [vass norm_name Sort.type0 norm_B]
    (norm_binary_apply 0 (tRel 0) norm_true) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example reducing_fixpoint_argument_has_no_source_neutrality :
  computed_source_neutral 8 [vass norm_name Sort.type0 norm_B]
    (mkApps (tFix norm_fix 0)
      [mk_app_annot norm_name Sort.type0 Sort.type0 norm_B norm_B
        (tApp norm_name Sort.type0 Sort.type0 norm_B norm_B norm_identity (tRel 0))]) = None.
Proof. vm_compute. reflexivity. Qed.

Example record_eta :
  match computed_form 45 [vass norm_name Sort.type0 norm_P] (tRel 0) norm_P Sort.type0 with
  | Some n => normal_form_eqb norm_environment n
      (nfConstruct norm_pair 0 nfNil
        (nfCons (nfProj norm_projection nfNil nfNil Sort.type0 (nfRel 0)) nfNil)) = true
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Example neutral_case :
  match computed_form 50 [vass norm_name Sort.type0 norm_B]
      (tCase norm_case_info norm_predicate (tRel 0) norm_branches) norm_B Sort.type0 with
  | Some (nfCase ind _ _ _ _ _ _ _ _ (nfRel 0) _) => ind = norm_bool
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.

Example function_eta :
  match computed_form 50 [vass norm_name Sort.type0 norm_identity_type] (tRel 0) norm_identity_type Sort.type0 with
  | Some (nfLambda Relevant _ _ _ _ (nfApp Relevant _ _ (nfRel 1) _ _ (nfRel 0))) => True
  | _ => False end.
Proof. vm_compute. exact I. Qed.

(** Application caches may use a convertible codomain instead of the
    syntactic codomain in the function's declaration. *)
Definition norm_cached_codomain :=
  tLetIn norm_name Sort.type1 norm_B (tSort Sort.type0) norm_B (tSort Sort.type0).
Example convertible_application_cache :
  match computed_form 20
      [vass norm_name Sort.type0 (tProd norm_name Sort.type0 Sort.type0 norm_B norm_cached_codomain)]
      (tApp norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 0) norm_true) norm_B Sort.type0 with
  | Some (nfApp Relevant _ _ (nfRel 0) (nfInd dom nfNil nfNil) (nfInd cod nfNil nfNil)
      (nfConstruct arg 1 nfNil nfNil)) => (dom, cod, arg) = (norm_bool, norm_bool, norm_bool)
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.

Example recursive_block :
  match run 45 (task_mfix [] (fix_context norm_fix) norm_fix) with
  | Some (existT (nfCons (nfMfix Relevant 0 _ _ (nfLambda Relevant _ _ _ _ (nfRel 0))) nfNil) _) => True
  | _ => False end.
Proof. vm_compute. exact I. Qed.

Context (productive : cofix_guard norm_environment [] norm_cofix).

(** A guard backend accepting this certified productive block. *)
Definition productive_guards kind Γ ds :
    {guard kind norm_environment Γ ds} + {~ guard kind norm_environment Γ ds}.
Proof.
  destruct kind.
  - exact (guards Fix Γ ds).
  - destruct (eqb Γ [] && eqb ds norm_cofix) eqn:matches.
    + left. apply andb_true_iff in matches. destruct matches as [context definitions].
      apply eqb_eq in context. apply eqb_eq in definitions. subst Γ ds. exact productive.
    + exact (guards CoFix Γ ds).
Defined.

Example deep_cofixpoint :
  match normalize_with_fuel (sq wfΣ) productive_guards 30 [] (tCoFix norm_cofix 0) norm_S Sort.type0 with
  | Some out => match out.(normalized_term) with
      | nfCoFix 0 (nfCons (nfMfix Relevant 0 _ _ (nfConstruct ind 0 _ _)) nfNil) nfNil =>
          ind = norm_stream
      | _ => False end
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Example fuel_exhaustion : normalize 0 [] norm_identity_app norm_B Sort.type0 = None.
Proof. reflexivity. Qed.

Example missing_variable : computed_head_view 4 [] (tRel 0) = None.
Proof. reflexivity. Qed.

(** A proof term can be syntactically divergent: erasure must only normalize
    its proposition, without inspecting the proof itself. *)
Definition norm_omega := tApp norm_name Sort.type0 Sort.type0 norm_B norm_B
  (tLambda norm_name Sort.type0 Sort.type0 norm_B norm_B
    (tApp norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 0) (tRel 0)))
  (tLambda norm_name Sort.type0 Sort.type0 norm_B norm_B
    (tApp norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 0) (tRel 0))).
Example proof_erasure : computed_form 30
    [vass norm_name (Sort.super sSProp) (tSort sSProp)] norm_omega (tRel 0) sSProp =
  Some (nfProof (nfRel 0)).
Proof. vm_compute. reflexivity. Qed.

(** Let entries have no argument form. Unused entries must be substituted
    without evaluating their bodies or their types. *)
Example unused_telescope_definition :
  match run 2 (task_args [] []
    [vdef norm_name Sort.type0 norm_omega (tRel 42)]) with
  | Some (existT nfNil _) => True
  | _ => False end.
Proof. vm_compute. exact I. Qed.

End Execution.
