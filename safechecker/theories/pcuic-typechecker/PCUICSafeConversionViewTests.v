(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes BasicAst
  UnivConstraintType uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".

Definition view_name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition view_identity := tLambda view_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0).
Definition view_beta := tApp view_name Sort.type1 Sort.type1
  (tSort Sort.type0) (tSort Sort.type0) view_identity (tRel 0).

Fixpoint view_nested_products (n : nat) (leaf : term) : term :=
  match n with
  | 0 => leaf
  | S n => tProd view_name Sort.type1 Sort.type1
      (tSort Sort.type0) (view_nested_products n leaf)
  end.

Fixpoint view_small_products (n index : nat) : term :=
  match n with
  | 0 => tRel index
  | S n => tProd view_name Sort.type0 Sort.type0 (tRel index)
      (view_small_products n (S index))
  end.

Definition view_duplicating_type_at (binder : aname) (index : nat) :=
  tLetIn view_name Sort.type1 (view_small_products 16 index) (tSort Sort.type0)
    (tProd binder Sort.type0 Sort.type0 (tRel 0) (tRel 1)) (tSort Sort.type0).

Definition view_duplicating_type binder := view_duplicating_type_at binder 0.

(** * Descending views

    These tests pass an ARBITRARY normalizer, as the ones above do, so a
    [true] answer is a proof that no normal form was built. Before the
    congruence and eta views, every pair below reached the deep checker. *)

Definition view_other_name := {| binder_name := nNamed "x"; binder_relevance := Relevant |}.

(** A context in which both are stuck: the head is a variable without a body,
    so no shallow step applies and the pair reaches the congruence. *)
Definition view_app_context : context :=
  [vass view_name Sort.type1
     (tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0));
   vass view_name Sort.type1 (tSort Sort.type0)].

(** A projection of a constructor of the projection's own inductive. The field
    sits past the parameters, so the node selects [tRel 1] out of the
    constructor's arguments. *)
Definition view_record_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewRecord"); inductive_ind := 0 |}.

(** A one-field record, declared by hand. Only the lookup, the constructor
    count, the eta flag and the projection list are read by the view, so the
    declaration need not be well formed; the typings are hypotheses, as in
    every example here. The field's sort is [sProp] so that instantiating it
    at the empty instance is syntactically itself. *)
Definition view_record_field_body : projection_body :=
  {| proj_name := "field"; proj_relevance := Relevant;
     proj_type := tSort Sort.type0; proj_sort := Sort.type1 |}.
Definition view_record_constructor : constructor_body :=
  {| cstr_name := "mk";
     cstr_args := [vass view_name Sort.type1 (tSort Sort.type0)];
     cstr_indices := [];
     cstr_type := tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tInd view_record_ind [] []);
     cstr_arity := 1 |}.
Definition view_record_body : one_inductive_body :=
  {| ind_name := "ViewRecord"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [view_record_constructor];
     ind_projs := [view_record_field_body]; ind_relevance := Relevant |}.

(** A one parameter inductive, for the argument walk. Only its parameter
    context is read, since the telescope of a saturated node is computed from
    it; the block declares no constructor. *)
Definition view_box_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewBox"); inductive_ind := 0 |}.
Definition view_box_body : one_inductive_body :=
  {| ind_name := "ViewBox"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type1);
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition view_box_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass view_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [view_box_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** An inductive with two parameters whose SECOND type mentions the first, so
    that substituting two different first arguments leaves two different
    telescope tails. This is the case the one sided walk declined. *)
Definition view_dep_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewDep"); inductive_ind := 0 |}.
Definition view_dep_body : one_inductive_body :=
  {| ind_name := "ViewDep"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tProd view_name Sort.type0 Sort.type1 (tRel 0) (tSort Sort.type1));
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition view_dep_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [vass view_name Sort.type0 (tRel 0);
                    vass view_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [view_dep_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** An INDEXED inductive with no constructor, so that a predicate has indices
    to differ in and no branch to be typed. *)
Definition view_idx_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewIdx"); inductive_ind := 0 |}.
Definition view_idx_body : one_inductive_body :=
  {| ind_name := "ViewIdx";
     ind_indices := [vass view_name Sort.type1 (tSort Sort.type0)];
     ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type1);
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition view_idx_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [view_idx_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** A one parameter inductive WITH a constructor, so that one match has both a
    parameter to differ in and a branch to walk. *)
Definition view_cell_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewCell"); inductive_ind := 0 |}.
Definition view_cell_constructor : constructor_body :=
  {| cstr_name := "cell";
     cstr_args := [vass view_name Sort.type1 (tRel 0)];
     cstr_indices := [];
     cstr_type := tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tProd view_name Sort.type1 Sort.type1 (tRel 0)
         (tInd view_cell_ind [] [tRel 1]));
     cstr_arity := 1 |}.
Definition view_cell_body : one_inductive_body :=
  {| ind_name := "ViewCell"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type1);
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := [view_cell_constructor]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition view_cell_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass view_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [view_cell_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** A record WITH a parameter, so that a projection node carries a parameter
    list for the walk to compare. Eta holds of it: one constructor, no
    indices, and as many projections as the constructor has assumptions. *)
Definition view_par_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewParRecord"); inductive_ind := 0 |}.
Definition view_par_field_body : projection_body :=
  {| proj_name := "parfield"; proj_relevance := Relevant;
     proj_type := tRel 1; proj_sort := Sort.type0 |}.
Definition view_par_constructor : constructor_body :=
  {| cstr_name := "parmk";
     cstr_args := [vass view_name Sort.type0 (tRel 0)];
     cstr_indices := [];
     cstr_type := tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tProd view_name Sort.type0 Sort.type1 (tRel 0)
         (tInd view_par_ind [] [tRel 1]));
     cstr_arity := 1 |}.
Definition view_par_body : one_inductive_body :=
  {| ind_name := "ViewParRecord"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd view_name Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type1);
     ind_type_sort := Sort.super Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := [view_par_constructor];
     ind_projs := [view_par_field_body]; ind_relevance := Relevant |}.
Definition view_par_block : mutual_inductive_body :=
  {| ind_finite := BiFinite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass view_name Sort.type1 (tSort Sort.type0)];
     ind_bodies := [view_par_body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

Definition view_record_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := [(view_box_ind.(inductive_mind),
       InductiveDecl view_box_block);
       (view_dep_ind.(inductive_mind), InductiveDecl view_dep_block);
       (view_idx_ind.(inductive_mind), InductiveDecl view_idx_block);
       (view_record_ind.(inductive_mind),
       InductiveDecl {| ind_finite := BiFinite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
         ind_bodies := [view_record_body]; ind_universes := Monomorphic_ctx;
         ind_variance := None |});
       (view_cell_ind.(inductive_mind), InductiveDecl view_cell_block);
       (view_par_ind.(inductive_mind), InductiveDecl view_par_block)];
     retroknowledge := Retroknowledge.empty |}.

Definition view_record_type := tInd view_record_ind [] [].
Definition view_record_context : context :=
  [vass view_name Sort.type1 view_record_type].
(** The projection node exactly as the view builds it: at the declaration's
    parameter count, the type's instance and the type's parameters. *)
Definition view_record_proj (x : term) :=
  tProj (mkProjection view_record_ind 0 0) [] []
    (subst_instance [] view_record_field_body.(proj_sort)) x.
(** A record variable written out as its own eta expansion. *)
Definition view_record_value :=
  tConstruct view_record_ind 0 [] [view_record_proj (tRel 0)].

Section RecordBranch.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (wfΣ : ∥ wf view_record_env ∥) (hInj : ∥ DeepTypeCtorInjStatement view_record_env ∥) (hHeads : ∥ DeclarativeNeutralInjectivity view_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_record_env ∥).
Context (normalize : normalization_function (Σ := view_record_env)).

(** A step inside a match's scrutinee, which is what exposes its iota. The
    environment is read for the lookup and the relevance, so this example
    fixes one; the branches and the predicate are untouched. *)
Definition view_case_info : case_info :=
  {| ci_ind := view_box_ind; ci_npar := 1; ci_relevance := Relevant |}.
Definition view_case_predicate : predicate term :=
  {| pparams := [tRel 2]; pindices := []; psort := Sort.type1;
     puinst := []; pcontext := [vass view_name Sort.type1 (tInd view_box_ind [] [tRel 0])];
     preturn := tSort Sort.type0 |}.

(** Two matches agreeing on predicate and branches, whose scrutinees are
    STUCK applications differing in one argument. The scrutinee step cannot
    help here, so the match congruence descends to the scrutinees and the
    application congruence descends from there to the argument, where a beta
    step settles it. Nothing is normalized. *)
Definition view_case_scrutinee (a : term) :=
  tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0)
    (tInd view_box_ind [] [tRel 3]) (tRel 1) a.

(** Two projections of the same field whose scrutinees are stuck applications
    differing in one argument. The projection congruence walks the stored
    parameters, which this record has none of, and descends to the scrutinees;
    the application congruence takes it from there. *)
Definition view_record_scrutinee (a : term) :=
  tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_record_type
    (tRel 0) a.
Definition view_proj_node (c : term) :=
  tProj (mkProjection view_record_ind 0 0) [] [] Sort.type1 c.

(** Two occurrences of one polymorphic constant at instances that are NOT
    syntactically equal but are identified by the ambient constraints. This is
    the only congruence whose instance comparison is the semantic one, so the
    environment has to carry a constraint for it to decide: syntactically
    equal instances would make the two terms equal and reflexivity would
    settle them before any view is consulted. *)
Definition view_level_a : Level.t := Level.level "viewa".
Definition view_level_b : Level.t := Level.level "viewb".
Definition view_univ_a : Universe.t := Universe.make (LevelExpr.make view_level_a).
Definition view_univ_b : Universe.t := Universe.make (LevelExpr.make view_level_b).
Definition view_const_kn : kername := (MPfile [], "ViewConstant").
Definition view_const_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a; view_level_b],
       constraints_of_list
         [(view_univ_a, ConstraintType.Eq, view_univ_b)]);
     declarations := [(view_const_kn,
       ConstantDecl {| cst_type := tSort Sort.type0; cst_body := None;
         cst_universes := Polymorphic_ctx ([nNamed "u"],
           UnivConstraintSet.empty);
         cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |})];
     retroknowledge := Retroknowledge.empty |}.

(** The instance names differ, but the environment equates them. These
    declarations' argument telescopes do not mention the universe variable,
    so both instantiated telescopes remain literally equal. *)
Definition view_instance_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a; view_level_b],
       constraints_of_list [(view_univ_a, ConstraintType.Eq, view_univ_b)]);
     declarations :=
       [(view_box_ind.(inductive_mind),
         InductiveDecl
           {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
              ind_params := view_box_block.(ind_params);
              ind_bodies := [view_box_body];
              ind_universes := Polymorphic_ctx ([nNamed "u"],
                UnivConstraintSet.empty); ind_variance := None |});
        (view_record_ind.(inductive_mind),
         InductiveDecl
           {| ind_finite := BiFinite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
              ind_bodies := [view_record_body];
              ind_universes := Polymorphic_ctx ([nNamed "u"],
                UnivConstraintSet.empty); ind_variance := None |})];
     retroknowledge := Retroknowledge.empty |}.

(** Two matches agreeing on the scrutinee, the predicate and the branch
    CONTEXTS, whose one branch body differs by a beta step. A branch's type
    reads its context and the predicate and not its body, so the walk compares
    the bodies where they stand. *)
Definition view_case_record_info : case_info :=
  {| ci_ind := view_record_ind; ci_npar := 0; ci_relevance := Relevant |}.
Definition view_case_record_predicate : predicate term :=
  {| pparams := []; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := [vass view_name Sort.type1 view_record_type];
     preturn := tSort Sort.type0 |}.
(** A branch of the one-constructor, one-argument inductives below: its
    context binds the constructor's argument, of type the parameter. *)
Definition view_branch (body : term) : branch term :=
  {| bcontext := [vass view_name Sort.type1 (tRel 0)]; bbody := body |}.
(** A branch of the record's constructor, whose one field is a type. *)
Definition view_record_branch (body : term) : branch term :=
  {| bcontext := [vass view_name Sort.type1 (tSort Sort.type0)]; bbody := body |}.

(** Two matches whose PREDICATES differ, in the one field a branch's type does
    not read: the indices. The walk over the parameters and indices compares
    them, and the right scrutinee is moved to the left's type along that walk,
    since the scrutinee's type carries the indices. *)
Definition view_idx_info : case_info :=
  {| ci_ind := view_idx_ind; ci_npar := 0; ci_relevance := Relevant |}.
Definition view_idx_pred (ix : term) : predicate term :=
  {| pparams := []; pindices := [ix]; psort := Sort.type1; puinst := [];
     pcontext := [vass view_name Sort.type1 (tInd view_idx_ind [] [tRel 0]);
                  vass view_name Sort.type1 (tSort Sort.type0)];
     preturn := tSort Sort.type0 |}.

(** Two matches whose predicates differ in their PARAMETERS and whose branch
    BODIES differ too. The branch types are related only because the return
    reads nothing of the predicate's context: the substituted return cannot
    see which spine was substituted, so the parameters' difference never
    leaves the spine. The predicate's context has the scrutinee in it, so the
    check on the return is not vacuous. *)
Definition view_cell_info : case_info :=
  {| ci_ind := view_cell_ind; ci_npar := 1; ci_relevance := Relevant |}.
Definition view_cell_pred (a : term) : predicate term :=
  {| pparams := [a]; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := [vass view_name Sort.type1 (tInd view_cell_ind [] [tRel 0])];
     preturn := tSort Sort.type0 |}.

(** Two projections of the same field whose nodes carry distinct PARAMETERS.
    The agreement for a projection head carries the walk over those
    parameters, so the walk's refutation travels back to the two nodes. The
    comparison sits at a nonrecord inductive, which is positive; the record
    the projections observe is not, which is why the refutation is read at the
    whole observation rather than at its scrutinee. *)
Definition view_par_proj (pars : list term) (x : term) :=
  tProj (mkProjection view_par_ind 1 0) [] pars Sort.type0 x.
Definition view_boxed_record :=
  tInd view_box_ind [] [tInd view_record_ind [] []].

(** The same, with a DEPENDENT return: the return READS the predicate's
    context, so nothing makes the two branch types the same term and they are
    related only through the relation between the two spines, which the
    injectivity the view assumes reads off the two constructor nodes' own
    conclusions. *)
Definition view_cell_dep_pred (a : term) : predicate term :=
  {| pparams := [a]; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := [vass view_name Sort.type1 (tInd view_cell_ind [] [tRel 0])];
     preturn := tInd view_cell_ind [] [tRel 0] |}.

(** Two matches whose predicates differ in their PARAMETERS, by a beta step.
    The parameters build the predicate's CONTEXT, so the two contexts are no
    longer the same term: the walk over the parameters and indices relates
    them, the returns are compared in the left one, and the branches are
    asked to be the same list, since a branch's type reads the parameters
    too. *)
Definition view_box_info : case_info :=
  {| ci_ind := view_box_ind; ci_npar := 1; ci_relevance := Relevant |}.
Definition view_box_pred (a : term) : predicate term :=
  {| pparams := [a]; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := [vass view_name Sort.type1 (tInd view_box_ind [] [tRel 0])];
     preturn := tSort Sort.type0 |}.

(** Two matches whose predicates differ in their RETURN, by a beta step. The
    return is the one field of a predicate that reaches a branch's type
    through the MOTIVE, so the two branch types are no longer the same term:
    the walk compares the returns in the predicate's own context and retypes
    the right branch's body at the left's type across that conversion. *)
Definition view_case_return_predicate (r : term) : predicate term :=
  {| pparams := []; pindices := []; psort := Sort.type0; puinst := [];
     pcontext := [vass view_name Sort.type1 view_record_type]; preturn := r |}.
(** These cases remain stuck while their recursively compared components grow
    under zeta. An arbitrary backend must remain unevaluated. *)
Definition view_case_function_context : context :=
  [vass view_name Sort.type1 (tSort Sort.type0);
   vass view_name Sort.type1
     (tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0)
       (tInd view_box_ind [] [tRel 1]));
   vass view_name Sort.type1 (tSort Sort.type0)].

Definition view_case_parameter_context : context :=
  [vass view_name Sort.type1
     (tInd view_box_ind [] [view_duplicating_type view_name]);
   vass view_name Sort.type1 (tSort Sort.type0)].

Definition view_case_body_context : context :=
  [vass view_name Sort.type1 (tInd view_cell_ind [] [tSort Sort.type0]);
   vass view_name Sort.type1 (tSort Sort.type0)].
Definition view_case_field_branch (body : term) : branch term :=
  {| bcontext := [vass view_name Sort.type1 (tRel 0)]; bbody := body |}.

Definition view_case_function_type :=
  tProd view_name Sort.type1 Sort.type1
    (view_nested_products 16 (tSort Sort.type0))
    (view_nested_products 16 (tSort Sort.type0)).
Definition view_case_return_context : context :=
  [vass view_name Sort.type1 (tInd view_cell_ind [] [tSort Sort.type0]);
   vass view_name Sort.type1 view_case_function_type].
Definition view_case_growing_predicate binder : predicate term :=
  {| pparams := [tSort Sort.type0]; pindices := []; psort := Sort.type1; puinst := [];
     pcontext := [vass view_name Sort.type1 (tInd view_cell_ind [] [tRel 0])];
     preturn := tLetIn view_name (Sort.super Sort.type1)
       (view_nested_products 16 (tSort Sort.type0)) (tSort Sort.type1)
       (tProd binder Sort.type1 Sort.type1 (tRel 0) (tRel 1)) (tSort Sort.type1) |}.

Definition view_recursive_domain := tInd view_cell_ind [] [tSort Sort.type0].
Definition view_fix_growth_type := tProd view_name Sort.type1 Sort.type1
  view_recursive_domain (tSort Sort.type0).
Definition view_fix_growth_block binder : mfixpoint :=
  [{| dname := view_name; dtype := view_fix_growth_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
        (view_duplicating_type_at binder 2) |}].

Definition view_fix_argument_context : context :=
  [vass view_name Sort.type1
     (tProd view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_recursive_domain);
   vass view_name Sort.type1 (tSort Sort.type0)].
Definition view_fix_constant_block : mfixpoint :=
  [{| dname := view_name; dtype := view_fix_growth_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
        (tRel 3) |}].
Definition view_fix_growing_argument binder :=
  tApp view_name Sort.type1 Sort.type1 (tSort Sort.type0) view_recursive_domain
    (tRel 0) (view_duplicating_type_at binder 1).
Definition view_fix_applied binder :=
  tApp view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
    (tFix view_fix_constant_block 0) (view_fix_growing_argument binder).

(** Exercise the tail of the retained mfix walk and a nonzero selected index.
    The first definition is identical; only the second body needs reduction. *)
Definition view_mutual_fix_block binder : mfixpoint :=
  [{| dname := view_name; dtype := view_fix_growth_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
        (tRel 3) |};
   {| dname := view_other_name; dtype := view_fix_growth_type; dsort := Sort.type1; rarg := 0;
      dbody := tLambda view_name Sort.type1 Sort.type1 view_recursive_domain (tSort Sort.type0)
        (view_duplicating_type_at binder 3) |}].

End RecordBranch.

(** A record whose second field has the first field as its type. Comparing a
    value with its eta expansion must move that dependent type across the
    comparison of the first projections. *)
Definition view_dependent_record_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewDependentRecord"); inductive_ind := 0 |}.
Definition view_dependent_record_projection0 (c : term) : term :=
  tProj (mkProjection view_dependent_record_ind 0 0) [] [] Sort.type1 c.
Definition view_dependent_record_projection1 (c : term) : term :=
  tProj (mkProjection view_dependent_record_ind 0 1) [] [] Sort.type0 c.
Definition view_dependent_record_constructor : constructor_body :=
  {| cstr_name := "mkDependent";
     cstr_args :=
       [vass view_name Sort.type0 (tRel 0);
        vass view_name Sort.type1 (tSort Sort.type0)];
     cstr_indices := [];
     cstr_type := tProd view_name Sort.type1 Sort.type0 (tSort Sort.type0)
       (tProd view_name Sort.type0 Sort.type1 (tRel 0)
         (tInd view_dependent_record_ind [] []));
     cstr_arity := 2 |}.
Definition view_dependent_record_body : one_inductive_body :=
  {| ind_name := "ViewDependentRecord"; ind_indices := [];
     ind_sort := Sort.type1; ind_type := tSort Sort.type1;
     ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny;
     ind_ctors := [view_dependent_record_constructor];
     ind_projs :=
       [{| proj_name := "first"; proj_relevance := Relevant;
           proj_type := tSort Sort.type0; proj_sort := Sort.type1 |};
        {| proj_name := "second"; proj_relevance := Relevant;
           proj_type := view_dependent_record_projection0 (tRel 0);
           proj_sort := Sort.type0 |}];
     ind_relevance := Relevant |}.
Definition view_dependent_record_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(view_dependent_record_ind.(inductive_mind),
         InductiveDecl
           {| ind_finite := BiFinite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
              ind_bodies := [view_dependent_record_body];
              ind_universes := Monomorphic_ctx; ind_variance := None |})];
     retroknowledge := Retroknowledge.empty |}.
Definition view_dependent_record_type :=
  tInd view_dependent_record_ind [] [].
Definition view_dependent_record_value :=
  tConstruct view_dependent_record_ind 0 []
    [view_dependent_record_projection0 (tRel 0);
     view_dependent_record_projection1 (tRel 0)].

Definition view_empty_record_ind : inductive :=
  {| inductive_mind := (MPfile [], "ViewEmptyRecord"); inductive_ind := 0 |}.
Definition view_empty_record_constructor : constructor_body :=
  {| cstr_name := "empty"; cstr_args := []; cstr_indices := [];
     cstr_type := tInd view_empty_record_ind [] []; cstr_arity := 0 |}.
Definition view_empty_record_body : one_inductive_body :=
  {| ind_name := "ViewEmptyRecord"; ind_indices := [];
     ind_sort := Sort.type1; ind_type := tSort Sort.type1;
     ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [view_empty_record_constructor];
     ind_projs := []; ind_relevance := Relevant |}.
Definition view_empty_record_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(view_empty_record_ind.(inductive_mind),
         InductiveDecl
           {| ind_finite := BiFinite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
              ind_bodies := [view_empty_record_body];
              ind_universes := Monomorphic_ctx; ind_variance := None |})];
     retroknowledge := Retroknowledge.empty |}.
Definition view_empty_record_type := tInd view_empty_record_ind [] [].
