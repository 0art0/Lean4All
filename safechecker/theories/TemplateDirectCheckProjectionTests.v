(* Distributed under the terms of the MIT license. *)
(** Direct projection inference, including dependent fields and checked views.
    Finite call graphs certify the test executions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion
  TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitValues
  PartialFixpointGraph TemplateConversionTestFixtures TemplateDirectCheck
  TemplateDirectCheckHeads TemplateDirectCheckProjection TemplateDirectCheckCasts
  TemplateDirectCheckHeadTests.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope string_scope.

Definition projection_pack := mkInd (MPfile [], "DirectPack") 0.
Definition projection_first := mkProjection projection_pack 0 0.
Definition projection_second := mkProjection projection_pack 0 1.
Definition projection_box := mkProjection heads_box 1 0.
Definition projection_field A : Ast.Env.projection_body :=
  {| Ast.Env.proj_name := "direct_field"; Ast.Env.proj_relevance := Relevant;
     Ast.Env.proj_type := A |}.
Definition projection_declaration params sort ctors projs : Ast.Env.global_decl :=
  Ast.Env.InductiveDecl
    {| Ast.Env.ind_finite := Finite;
       Ast.Env.ind_npars := template_assumptions params; Ast.Env.ind_npars_rec := template_assumptions params;
       Ast.Env.ind_params := params;
       Ast.Env.ind_bodies :=
         [{| Ast.Env.ind_name := "DirectRecord";
             Ast.Env.ind_indices := []; Ast.Env.ind_sort := sort;
             Ast.Env.ind_type := direct_abstract_type params (Ast.tSort sort);
             Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := ctors;
             Ast.Env.ind_projs := projs; Ast.Env.ind_relevance := Relevant |}];
       Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition projection_declarations :=
  [(projection_pack.(inductive_mind),
    projection_declaration [] (Sort.super Sort.type0)
      [heads_ctor [heads_field; heads_parameter] []
        (Ast.tProd heads_name (Ast.tSort Sort.type0)
          (Ast.tProd heads_name (Ast.tRel 0) (Ast.tRel 2))) ]
      [{| Ast.Env.proj_name := "direct_type"; Ast.Env.proj_relevance := Relevant;
          Ast.Env.proj_type := Ast.tSort Sort.type0 |};
       projection_field (Ast.tProj projection_first (Ast.tRel 0))]);
   (heads_box.(inductive_mind),
    projection_declaration [heads_parameter] Sort.type0
      [heads_ctor [heads_field] []
        (Ast.tProd heads_name (Ast.tSort Sort.type0)
          (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tRel 2) [Ast.tRel 1])))]
      [projection_field (Ast.tRel 1)])] ++ heads_declarations.
Definition projection_context := [Ast.Env.vass heads_name (Ast.tInd projection_pack [])].
Definition projection_run raw Γ := template_direct_infer_casts projection_declarations
  (template_constraint_universes UnivConstraintSet.empty) (fun _ => true) heads_instance raw Γ.

Ltac projection_exec :=
  unfold projection_run;
  cbv beta iota zeta delta [template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_projection Ast.isApp map];
  repeat match goal with
  | |- context [direct_global_head ?ds ?vi ?raw] =>
      let result := eval vm_compute in (direct_global_head ds vi raw) in
      let same := fresh "head" in
      assert (same : direct_global_head ds vi raw = result) by heads_compute;
      rw same; clear same
  | |- context [direct_global_view ?ds ?vi ?raw] => unfold direct_global_view
  end;
  cbn [option_map snd]; heads_step.

Example direct_projection_first_field :
  projection_run (Ast.tProj projection_first (Ast.tRel 0)) projection_context ↦
    Some (Ast.tSort Sort.type0).
Proof. projection_exec. Qed.
Example direct_projection_dependent_field :
  projection_run (Ast.tProj projection_second (Ast.tRel 0)) projection_context ↦
    Some (Ast.tProj projection_first (Ast.tRel 0)).
Proof. projection_exec. Qed.
Example direct_projection_parameter_substitution :
  projection_run (Ast.tProj projection_box (Ast.tRel 0))
    [Ast.Env.vass heads_name (Ast.mkApps (Ast.tInd heads_box []) [Ast.tInd heads_unit []])] ↦
    Some (Ast.tInd heads_unit []).
Proof. projection_exec. Qed.
Example direct_projection_casted_scrutinee :
  projection_run (Ast.tProj projection_second
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tInd projection_pack []))) projection_context ↦
    Some (Ast.tProj projection_first (Ast.tRel 0)).
Proof. projection_exec. Qed.
Example direct_projection_exposes_scrutinee_type :
  projection_run (Ast.tProj projection_first (Ast.tRel 0))
    [Ast.Env.vass heads_name
      (Ast.tLetIn heads_name (Ast.tInd projection_pack []) (Ast.tSort (Sort.super Sort.type0))
        (Ast.tRel 0))] ↦ Some (Ast.tSort Sort.type0).
Proof. projection_exec. Qed.
Example direct_projection_under_binder :
  projection_run (Ast.tLambda heads_name (Ast.tInd projection_pack [])
    (Ast.tProj projection_first (Ast.tRel 0))) [] ↦
    Some (Ast.tProd heads_name (Ast.tInd projection_pack []) (Ast.tSort Sort.type0)).
Proof. projection_exec. Qed.
Example direct_projection_rejects_unbound_scrutinee :
  projection_run (Ast.tProj projection_first (Ast.tRel 0)) [] ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_nonrecord :
  projection_run (Ast.tProj projection_first (Ast.tInd heads_unit [])) [] ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_wrong_record :
  projection_run (Ast.tProj projection_first (Ast.tRel 0))
    [Ast.Env.vass heads_name (Ast.tInd heads_unit [])] ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_wrong_parameter_count :
  projection_run (Ast.tProj (mkProjection projection_pack 1 0) (Ast.tRel 0))
    projection_context ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_missing_field :
  projection_run (Ast.tProj (mkProjection projection_pack 0 2) (Ast.tRel 0))
    projection_context ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_invalid_scrutinee_cast :
  projection_run (Ast.tProj projection_first
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tInd heads_unit []))) projection_context ↦ None.
Proof. projection_exec. Qed.

(** Lookup rejects malformed metadata before constructing a field type. *)
Example direct_projection_rejects_missing_declaration :
  direct_projection_decl [] projection_first = None.
Proof. vm_compute; reflexivity. Qed.
Example direct_projection_rejects_missing_constructor :
  direct_projection_decl
    [(projection_pack.(inductive_mind), projection_declaration [] Sort.type0 []
      [projection_field (Ast.tSort Sort.type0)])] projection_first = None.
Proof. vm_compute; reflexivity. Qed.
Example direct_projection_rejects_declaration_parameter_mismatch :
  direct_projection_decl projection_declarations (mkProjection heads_box 0 0) = None.
Proof. vm_compute; reflexivity. Qed.
