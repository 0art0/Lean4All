(* Distributed under the terms of the MIT license. *)
(** Pending blocks expose named signatures, but never completed capabilities.
    Deliberate name collisions test that denied lookups cannot fall through
    to an older declaration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
  TemplateDirectCheckHeads TemplateDirectCheckHeadTests TemplateDirectCheckUniverseTests
  TemplateStagedEnvironment TemplateStagedHeads.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope string_scope.

Definition staged_test_body params indices s : template_inductive_signature :=
  {| signature_name := "Pending"; signature_indices := indices; signature_sort := s;
     signature_type := direct_abstract_type (indices ++ params) (Ast.tSort s);
     signature_relevance := relevance_of_sort s |}.
Definition staged_test_block params bodies univs : template_mutual_signature :=
  {| signature_finite := Finite; signature_npars := template_assumptions params; signature_npars_rec := template_assumptions params;
     signature_params := params; signature_bodies := bodies;
     signature_universes := univs; signature_variance := None |}.
Definition staged_test_box := staged_test_block [heads_parameter]
  [staged_test_body [heads_parameter] [] Sort.type0] Monomorphic_ctx.
Definition staged_test_declarations := stage_arities heads_declarations heads_box.(inductive_mind) staged_test_box.
Definition staged_test_infer := infer_staged_global_head staged_test_declarations heads_instance.

Example staged_pending_type_is_named :
  staged_test_infer (Ast.tInd heads_box []) =
  Some (Ast.tLambda heads_name (Ast.tSort Sort.type0)
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 0]),
    Ast.tProd heads_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0)).
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_previous_constructor_is_available :
  staged_test_infer (Ast.tConstruct heads_unit 0 []) =
    Some (Ast.tConstruct heads_unit 0 [], Ast.tInd heads_unit []).
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_pending_constructor_is_unavailable :
  staged_test_infer (Ast.tConstruct heads_box 0 []) = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_pending_elimination_is_unavailable :
  staged_elimination staged_test_declarations heads_box = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_previous_elimination_is_available :
  staged_elimination staged_test_declarations heads_unit = Some IntoAny.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_pending_has_no_completed_body :
  staged_completed_inductive staged_test_declarations heads_box = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_pending_has_no_projection :
  staged_projection staged_test_declarations {| proj_ind := heads_box; proj_npars := 1; proj_arg := 0 |} = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_pending_is_not_a_constant :
  staged_test_infer (Ast.tConst heads_box.(inductive_mind) []) = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_missing_inductive_is_rejected :
  staged_test_infer (Ast.tInd (mkInd (MPfile [], "Missing") 0) []) = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_missing_body_is_rejected :
  staged_test_infer (Ast.tInd (mkInd heads_box.(inductive_mind) 1) []) = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_extra_instance_is_rejected :
  staged_test_infer (Ast.tInd heads_box [Universe.make LevelExpr.set]) = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.

Definition staged_test_mutual := staged_test_block []
  [staged_test_body [] [] Sort.type0; staged_test_body [] [] Sort.sProp] Monomorphic_ctx.
Definition staged_test_mutual_declarations := stage_arities [] heads_box.(inductive_mind) staged_test_mutual.
Example staged_mutual_first_body :
  infer_staged_inductive_head staged_test_mutual_declarations heads_instance heads_box [] =
    Some (Ast.tInd heads_box [], Ast.tSort Sort.type0).
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_mutual_second_body :
  let ind := mkInd heads_box.(inductive_mind) 1 in
  infer_staged_inductive_head staged_test_mutual_declarations heads_instance ind [] =
    Some (Ast.tInd ind [], Ast.tSort Sort.sProp).
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_mutual_missing_body :
  infer_staged_inductive_head staged_test_mutual_declarations heads_instance
    (mkInd heads_box.(inductive_mind) 2) [] = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.

Definition staged_test_indexed := staged_test_block [heads_parameter]
  [staged_test_body [heads_parameter] [heads_field] Sort.type0] Monomorphic_ctx.
Example staged_dependent_indices_preserve_scope :
  infer_staged_inductive_head (stage_arities [] heads_indexed.(inductive_mind) staged_test_indexed)
    heads_instance heads_indexed [] =
  Some (Ast.tLambda heads_name (Ast.tSort Sort.type0)
    (Ast.tLambda heads_name (Ast.tRel 0)
      (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tRel 1; Ast.tRel 0])),
    Ast.tProd heads_name (Ast.tSort Sort.type0)
      (Ast.tProd heads_name (Ast.tRel 0) (Ast.tSort Sort.type0))).
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.

Definition staged_test_poly required := staged_test_block []
  [staged_test_body [] [] (Sort.sType direct_universe_var)] (direct_universe_poly required).
Definition staged_test_poly_infer required constraints inst :=
  infer_staged_inductive_head
    (stage_arities [] heads_box.(inductive_mind) (staged_test_poly required))
    (direct_instanceb direct_universe_levels constraints) heads_box inst.
Example staged_polymorphic_instance_is_substituted :
  staged_test_poly_infer UnivConstraintSet.empty UnivConstraintSet.empty [direct_universe_u] =
  Some (Ast.tInd heads_box [direct_universe_u], Ast.tSort (Sort.sType direct_universe_u)).
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_polymorphic_missing_instance_is_rejected :
  staged_test_poly_infer UnivConstraintSet.empty UnivConstraintSet.empty [] = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_undeclared_universe_is_rejected :
  staged_test_poly_infer UnivConstraintSet.empty UnivConstraintSet.empty [direct_universe_v] = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_unentailed_constraint_is_rejected :
  staged_test_poly_infer direct_universe_required UnivConstraintSet.empty [direct_universe_u] = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_entailed_constraint_is_accepted :
  staged_test_poly_infer direct_universe_required direct_universe_equality [direct_universe_u] =
  Some (Ast.tInd heads_box [direct_universe_u], Ast.tSort (Sort.sType direct_universe_u)).
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.

Example staged_constant_in_completed_prefix :
  infer_staged_global_head
    (stage_arities (direct_universe_decl (direct_universe_poly UnivConstraintSet.empty))
      heads_box.(inductive_mind) staged_test_box)
    (direct_instanceb direct_universe_levels UnivConstraintSet.empty)
    (Ast.tConst direct_universe_kn [direct_universe_u]) =
  Some (Ast.tConst direct_universe_kn [direct_universe_u], Ast.tSort (Sort.sType direct_universe_u)).
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.

Definition staged_test_projection_block : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := 1; Ast.Env.ind_npars_rec := 1; Ast.Env.ind_params := [heads_parameter];
     Ast.Env.ind_bodies :=
       [{| Ast.Env.ind_name := "Record"; Ast.Env.ind_indices := []; Ast.Env.ind_sort := Sort.type0;
           Ast.Env.ind_type := Ast.tProd heads_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0);
           Ast.Env.ind_kelim := IntoAny;
           Ast.Env.ind_ctors := [heads_ctor [heads_field] [] (Ast.tRel 0)];
           Ast.Env.ind_projs := [{| Ast.Env.proj_name := "field"; Ast.Env.proj_relevance := Relevant;
                                   Ast.Env.proj_type := Ast.tRel 1 |}];
           Ast.Env.ind_relevance := Relevant |}];
     Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition staged_test_projection := {| proj_ind := heads_box; proj_npars := 1; proj_arg := 0 |}.
Definition staged_test_record_prefix := [(heads_box.(inductive_mind), Ast.Env.InductiveDecl staged_test_projection_block)].
Example staged_completed_projection_is_available :
  staged_projection (stage_completed staged_test_record_prefix) staged_test_projection =
    Some {| Ast.Env.proj_name := "field"; Ast.Env.proj_relevance := Relevant; Ast.Env.proj_type := Ast.tRel 1 |}.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Example staged_pending_shadows_existing_projection :
  staged_projection (stage_arities staged_test_record_prefix heads_box.(inductive_mind) staged_test_box)
    staged_test_projection = None.
Proof. first [reflexivity | apply eqb_eq; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
