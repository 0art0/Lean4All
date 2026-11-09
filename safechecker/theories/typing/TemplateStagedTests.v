(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes UnivConstraintType.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion TemplateDirectCheck TemplateDirectCheckTests TemplateStaged TemplateDirectConstructorCheck TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateConversionVerdicts TemplateConversionPartialProofs TemplateConversionSimulations TemplateDirectCheckEliminations TemplateDirectDeclarationTests.
From Stdlib Require ssreflect ssrbool.
From Partial Require Util Partial PFix.
From MetaRocq.PCUIC Require PCUICAst PCUICLiftSubst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.

(** * TemplateStagedEnvironmentTests *)
(** Pending blocks expose named signatures, but never completed capabilities.
    Deliberate name collisions test that denied lookups cannot fall through
    to an older declaration. *)
Import utils.
Import config BasicAst Universes UnivConstraintType.
Import TemplateConversion TemplateDirectCheck TemplateDirectCheckTests TemplateStaged TemplateDirectConstructorCheck.
Import ssreflect ssrbool.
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

(** * TemplateStagedConversionTests *)
Local Close Scope string_scope.
(** Graph executions exercise recursive signature reading and the isolation
    of pending declarations. Finite call graphs certify the tests. *)
Import utils.
Import BasicAst Universes.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateDirectCheckTests TemplateStaged.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope type_scope.

Definition staged_conversion_test_run :=
  staged_split_run staged_test_declarations (template_constraint_universes UnivConstraintSet.empty).
Definition staged_conversion_test_context := [heads_parameter].
Definition staged_conversion_test_box := Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 0].
Definition staged_conversion_test_beta :=
  Ast.tApp (Ast.tLambda heads_name (Ast.tSort Sort.type0) (Ast.tRel 0)) [Ast.tRel 0].

Ltac staged_conversion_graph :=
 lazymatch goal with
 | |- @graph ?Q ?R ?body ?q ?r =>
     let query := eval vm_compute in q in
     let certificate := partial_graph_certificate Q R body query (body query) in
     lazymatch certificate with @existT _ _ ?answer ?proof =>
       first [exact proof |
         let result_eq := fresh "execution_result" in
         assert (result_eq : answer = r) by
           (apply ReflectEq.eqb_eq; vm_compute; reflexivity);
         exact (@eq_ind (R q) answer (fun result => @graph Q R body q result)
           proof r result_eq)]
     end
 end.

Ltac staged_conversion_exec :=
  apply staged_split_graph_value;
  staged_conversion_graph.

Example staged_reader_pending_head :
  staged_conversion_test_run (split_local (request_infer [] (Ast.tInd heads_box []))) ↦
    Some (Ast.tProd heads_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0)).
Proof. staged_conversion_exec. Qed.
Example staged_reader_pending_application :
  staged_conversion_test_run (split_local
    (request_infer staged_conversion_test_context staged_conversion_test_box)) ↦ Some (Ast.tSort Sort.type0).
Proof. staged_conversion_exec. Qed.
Example staged_pending_application_whnf :
  staged_conversion_test_run (split_local
    (request_whnf staged_conversion_test_context staged_conversion_test_box)) ↦ Some staged_conversion_test_box.
Proof. staged_conversion_exec. Qed.
Example staged_conversion_under_pending_head :
  staged_conversion_test_run
    (split_compare staged_conversion_test_context (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      staged_conversion_test_context (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      staged_conversion_test_box (Ast.mkApps (Ast.tInd heads_box []) [staged_conversion_test_beta])) ↦ Some true.
Proof. staged_conversion_exec. Qed.

Definition staged_conversion_test_values :=
  [Ast.Env.vass heads_name (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 1]);
   Ast.Env.vass heads_name staged_conversion_test_box; heads_parameter].
Example staged_conversion_distinct_pending_values :
  staged_conversion_test_run
    (split_compare staged_conversion_test_values (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 2]) Sort.type0
      staged_conversion_test_values (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 2]) Sort.type0
      (Ast.tRel 0) (Ast.tRel 1)) ↦ Some false.
Proof. staged_conversion_exec. Qed.
Example staged_reader_rejects_pending_constructor :
  staged_conversion_test_run (split_local (request_infer [] (Ast.tConstruct heads_box 0 []))) ↦ None.
Proof. staged_conversion_exec. Qed.
Example staged_reader_keeps_completed_constructor :
  staged_conversion_test_run (split_local (request_infer [] (Ast.tConstruct heads_unit 0 []))) ↦
    Some (Ast.tInd heads_unit []).
Proof. staged_conversion_exec. Qed.

Definition staged_conversion_test_case :=
  Ast.tCase {| ci_ind := heads_box; ci_npar := 1; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := [Ast.tRel 2]; Ast.pcontext := [];
       Ast.preturn := Ast.tSort Sort.type0; Ast.pinvert := Some [] |}
    (Ast.tRel 0) [].
Example staged_reader_rejects_pending_elimination :
  staged_conversion_test_run (split_local
    (request_infer staged_conversion_test_values staged_conversion_test_case)) ↦ None.
Proof. staged_conversion_exec. Qed.
Example staged_whnf_rejects_pending_elimination :
  staged_conversion_test_run (split_local
    (request_whnf staged_conversion_test_values staged_conversion_test_case)) ↦ None.
Proof. staged_conversion_exec. Qed.
Example staged_reader_rejects_pending_projection :
  staged_conversion_test_run (split_local
    (request_infer staged_conversion_test_values (Ast.tProj staged_test_projection (Ast.tRel 0)))) ↦ None.
Proof. staged_conversion_exec. Qed.

(** * TemplateStagedReductionTests *)
(** Completed cases keep reducing beside pending signatures. Pending blocks
    cannot regain completed case metadata through an older declaration. *)
Import utils.
Import BasicAst Universes.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateDirectCheckTests TemplateStaged.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope type_scope.

Definition staged_case_declarations :=
  stage_arities cases_declarations heads_box.(inductive_mind) staged_test_box.
Definition staged_case_run := staged_split_run staged_case_declarations
  (template_constraint_universes UnivConstraintSet.empty).
Definition staged_case scrutinee := Ast.tCase cases_info cases_predicate scrutinee cases_branches.

Example staged_completed_case_first_constructor :
  staged_case_run (split_local (request_whnf [] (staged_case (Ast.tConstruct cases_bool 0 [])))) ↦
    Some cases_tt.
Proof. staged_conversion_exec. Qed.
Example staged_completed_case_second_constructor :
  staged_case_run (split_local (request_whnf [] (staged_case (Ast.tConstruct cases_bool 1 [])))) ↦
    Some cases_tt.
Proof. staged_conversion_exec. Qed.
Example staged_completed_case_reduces_scrutinee :
  staged_case_run (split_local (request_whnf []
    (staged_case (Ast.tLetIn heads_name (Ast.tConstruct cases_bool 1 []) (Ast.tInd cases_bool [])
      (Ast.tRel 0))))) ↦ Some cases_tt.
Proof. staged_conversion_exec. Qed.
Example staged_completed_case_stops_at_variable :
  staged_case_run (split_local (request_whnf cases_context (staged_case (Ast.tRel 0)))) ↦
    Some (staged_case (Ast.tRel 0)).
Proof. staged_conversion_exec. Qed.
Example staged_shadowed_case_cannot_reduce :
  staged_split_run (stage_arities cases_declarations cases_bool.(inductive_mind) staged_test_box)
    (template_constraint_universes UnivConstraintSet.empty)
    (split_local (request_whnf [] (staged_case (Ast.tConstruct cases_bool 0 [])))) ↦ None.
Proof. staged_conversion_exec. Qed.

(** * TemplateStagedReaderTests *)
(** Exercise the generic reader proofs in the staged model. These tests
    include let-bindings between arguments and at the end of a telescope. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst PCUICLiftSubst.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateConversionVerdicts TemplateConversionPartialProofs TemplateConversionSimulations TemplateDirectCheckTests TemplateStaged.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionLocalModel TemplateConversionPartialGraph
  TemplateConversionPartialInference TemplateConversionPartialReduction TemplateConversionTelescope.
Local Open Scope type_scope.
Local Open Scope string_scope.

Definition staged_reader_test_tel : context :=
  [vass heads_name (Sort.super Sort.type0) (tSort Sort.type0);
   vdef heads_name (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0);
   vass heads_name Sort.type0 (tRel 0)].
Definition staged_reader_test_signature := staged_test_block []
  [{| signature_name := "WithLet";
      signature_indices := trans_local (List.rev staged_reader_test_tel);
      signature_sort := Sort.type0;
      signature_type := trans (it_mkProd_or_LetIn (List.rev staged_reader_test_tel)
        (Sort.super Sort.type0) (tSort Sort.type0));
      signature_relevance := Relevant |}] Monomorphic_ctx.
Definition staged_reader_test_declarations :=
  stage_arities [] heads_box.(inductive_mind) staged_reader_test_signature.
Definition staged_reader_test_universes := template_constraint_universes UnivConstraintSet.empty.
Definition staged_reader_test_run := staged_split_run staged_reader_test_declarations staged_reader_test_universes.
Definition staged_reader_source_context : context :=
  [vass heads_name Sort.type0 (tSort Sort.sProp)].
Definition staged_reader_test_context := trans_local staged_reader_source_context.

Example staged_generic_application :
  staged_conversion_test_run (split_local (request_infer []
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.sProp]))) ↦ Some (Ast.tSort Sort.type0).
Proof.
  apply staged_split_graph_value.
  eapply (template_generic_infer_mkApp _ _
    (model := staged_split_local_model staged_test_declarations staged_reader_test_universes))
    with (cod := Ast.tSort Sort.type0).
  - apply staged_split_value_graph. exact staged_reader_pending_head.
  - apply template_generic_whnf_leaf. exact I.
Qed.

Example staged_generic_telescope_skips_definition :
  staged_reader_test_run (split_local (request_infer staged_reader_test_context
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.sProp; Ast.tRel 0]))) ↦ Some (Ast.tSort Sort.type0).
Proof.
  apply staged_split_graph_value.
  eapply (template_generic_infer_mkApps _ _
    (model := staged_split_local_model staged_reader_test_declarations staged_reader_test_universes)).
  - unfold graph. constructor.
  - pose proof (read := template_generic_apply_telescope _ _
      (model := staged_split_local_model staged_reader_test_declarations staged_reader_test_universes)
      staged_reader_test_tel (Sort.super Sort.type0) (tSort Sort.type0) []
      [tSort Sort.sProp; tRel 0] (tSort Sort.type0) staged_reader_source_context eq_refl).
    rewrite subst_empty in read.
    cbn [signature_type snd].
    assert (instantiated : subst_instance []
      (trans (it_mkProd_or_LetIn (List.rev staged_reader_test_tel)
        (Sort.super Sort.type0) (tSort Sort.type0))) =
      trans (it_mkProd_or_LetIn (List.rev staged_reader_test_tel)
        (Sort.super Sort.type0) (tSort Sort.type0))).
    { apply eqb_eq. vm_compute. reflexivity. }
    rewrite instantiated. exact read.
Qed.

Example staged_reader_partial_telescope_keeps_trailing_definition :
  staged_reader_test_run (split_local (request_infer staged_reader_test_context
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.sProp]))) ↦
    Some (Ast.tLetIn heads_name (Ast.tSort Sort.sProp) (Ast.tSort Sort.type0)
      (Ast.tProd heads_name (Ast.tRel 0) (Ast.tSort Sort.type0))).
Proof. staged_conversion_exec. Qed.

Example staged_reader_telescope_rejects_extra_argument :
  staged_reader_test_run (split_local (request_infer staged_reader_test_context
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.sProp; Ast.tRel 0; Ast.tRel 0]))) ↦ None.
Proof. staged_conversion_exec. Qed.

Example staged_reader_telescope_keeps_pending_constructor_unavailable :
  staged_reader_test_run (split_local (request_infer staged_reader_test_context (Ast.tConstruct heads_box 0 []))) ↦ None.
Proof. staged_conversion_exec. Qed.

(** * TemplateStagedPrincipalReaderTests *)
Local Close Scope string_scope.
(** Principal inference uses completed elimination metadata alongside pending
    signatures. Finite call graphs certify executions in tests. *)
Import utils.
Import BasicAst Universes.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateDirectCheckTests TemplateStaged.
Import Util Partial.
Import ssreflect ssrbool.

Definition staged_projection_declarations :=
  stage_arities projection_declarations heads_box.(inductive_mind) staged_test_box.
Definition staged_projection_run := staged_split_run staged_projection_declarations
  (template_constraint_universes UnivConstraintSet.empty).

Example staged_principal_case_reader_execution :
  staged_case_run (split_local (request_infer cases_context (staged_case (Ast.tRel 0)))) ↦
    Some cases_type.
Proof. staged_conversion_exec. Qed.

Example staged_principal_projection_reader_execution :
  staged_projection_run (split_local (request_infer projection_context
    (Ast.tProj projection_first (Ast.tRel 0)))) ↦ Some (Ast.tSort Sort.type0).
Proof. staged_conversion_exec. Qed.

Example staged_principal_dependent_projection_reader_execution :
  staged_projection_run (split_local (request_infer projection_context
    (Ast.tProj projection_second (Ast.tRel 0)))) ↦ Some (Ast.tProj projection_first (Ast.tRel 0)).
Proof. staged_conversion_exec. Qed.

Example staged_principal_projection_exposes_inferred_type :
  staged_projection_run (split_local (request_infer
    [Ast.Env.vass heads_name
      (Ast.tLetIn heads_name (Ast.tInd projection_pack [])
        (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0))]
    (Ast.tProj projection_first (Ast.tRel 0)))) ↦ Some (Ast.tSort Sort.type0).
Proof. staged_conversion_exec. Qed.

Example staged_principal_shadowed_case_reader_rejected :
  staged_split_run (stage_arities cases_declarations cases_bool.(inductive_mind) staged_test_box)
    (template_constraint_universes UnivConstraintSet.empty)
    (split_local (request_infer cases_context (staged_case (Ast.tRel 0)))) ↦ None.
Proof. staged_conversion_exec. Qed.

Example staged_principal_shadowed_projection_reader_rejected :
  staged_split_run (stage_arities projection_declarations projection_pack.(inductive_mind) staged_test_box)
    (template_constraint_universes UnivConstraintSet.empty)
    (split_local (request_infer projection_context (Ast.tProj projection_first (Ast.tRel 0)))) ↦ None.
Proof. staged_conversion_exec. Qed.

(** * TemplateStagedTotalityTests *)
(** Exercise the inferred comparison entry point through finite call graphs. *)
Import utils.
Import BasicAst Universes.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateDirectCheckTests TemplateStaged.
Import Util Partial PFix.
Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require PartialFixpoint.

Definition staged_inferred_test_compare := infer_template_conversion_staged staged_test_declarations
  (template_constraint_universes UnivConstraintSet.empty).

Ltac staged_inferred_exec :=
  cbv beta iota zeta delta [staged_inferred_test_compare infer_template_conversion_staged infer_template_conversion_with];
  lazymatch goal with
  | |- p_ret _ ↦ _ => apply hasdef_ret
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _);
        apply staged_split_graph_value; solve_partial_graph|]; cbv beta iota);
      cbn; constructor
  | |- staged_split_run _ _ _ ↦ _ =>
      apply staged_split_graph_value;
      solve_partial_graph
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [staged_inferred_exec|staged_inferred_exec]
  end.

Example staged_inferred_pending_self :
  staged_inferred_test_compare staged_conversion_test_context
    staged_conversion_test_box staged_conversion_test_box ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_pending_beta :
  staged_inferred_test_compare staged_conversion_test_context staged_conversion_test_box
    (Ast.mkApps (Ast.tInd heads_box []) [staged_conversion_test_beta]) ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_distinct_pending_values :
  staged_inferred_test_compare staged_conversion_test_values (Ast.tRel 0) (Ast.tRel 1) ↦ Some false.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_completed_constructor :
  staged_inferred_test_compare [] (Ast.tConstruct heads_unit 0 []) (Ast.tConstruct heads_unit 0 []) ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_pending_constructor_rejected :
  staged_inferred_test_compare [] (Ast.tConstruct heads_box 0 []) (Ast.tConstruct heads_box 0 []) ↦ None.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_pending_case_rejected :
  staged_inferred_test_compare staged_conversion_test_values
    staged_conversion_test_case staged_conversion_test_case ↦ None.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_completed_case :
  infer_template_conversion_staged staged_case_declarations
    (template_constraint_universes UnivConstraintSet.empty) cases_context
    (staged_case (Ast.tRel 0)) (staged_case (Ast.tRel 0)) ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_completed_projection :
  infer_template_conversion_staged staged_projection_declarations
    (template_constraint_universes UnivConstraintSet.empty) projection_context
    (Ast.tProj projection_first (Ast.tRel 0)) (Ast.tProj projection_first (Ast.tRel 0)) ↦ Some true.
Proof. staged_inferred_exec. Qed.

Example staged_inferred_shadowed_projection_rejected :
  infer_template_conversion_staged
    (stage_arities projection_declarations projection_pack.(inductive_mind) staged_test_box)
    (template_constraint_universes UnivConstraintSet.empty) projection_context
    (Ast.tProj projection_first (Ast.tRel 0)) (Ast.tProj projection_first (Ast.tRel 0)) ↦ None.
Proof. staged_inferred_exec. Qed.

(** * TemplateStagedDirectCheckTests *)
Import utils.
Import BasicAst Universes.
Import Ast.
Import TemplateConversion TemplateStaged TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationTests TemplateDirectCheckTests.
Import Util Partial.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition staged_direct_test_run ds := template_direct_infer_staged ds
  (template_constraint_universes UnivConstraintSet.empty)
  declaration_test_sort declaration_test_instance (fun _ _ _ => false).
Definition staged_direct_box n := Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel n].
Definition staged_direct_context :=
  [Ast.Env.vass heads_name (staged_direct_box 0); heads_parameter].

Ltac staged_direct_exec :=
  unfold staged_direct_test_run, template_direct_infer_staged;
  cbv beta iota zeta delta [staged_direct_box staged_direct_context
    cases_predicate cases_info cases_branches cases_branch cases_context cases_tt projection_context];
  cbv beta iota zeta delta [template_direct_infer_terms direct_cast_view direct_projection Ast.isApp map];
  cases_step.

Example staged_direct_reads_pending_head :
  staged_direct_test_run staged_test_declarations (Ast.tInd heads_box []) [] ↦
    Some (Ast.tProd heads_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0)).
Proof. staged_direct_exec. Qed.
Example staged_direct_checks_pending_argument :
  staged_direct_test_run staged_test_declarations (staged_direct_box 0) [heads_parameter] ↦
    Some (Ast.tSort Sort.type0).
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_bad_pending_argument :
  staged_direct_test_run staged_test_declarations
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tSort Sort.type0]) [] ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_unbound_pending_argument :
  staged_direct_test_run staged_test_declarations (staged_direct_box 0) [] ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_product :
  staged_direct_test_run staged_test_declarations
    (Ast.tProd heads_name (staged_direct_box 0) (staged_direct_box 1)) [heads_parameter] ↦
    Some (Ast.tSort Sort.type0).
Proof. staged_direct_exec. Qed.
Example staged_direct_lambda :
  staged_direct_test_run staged_test_declarations
    (Ast.tLambda heads_name (staged_direct_box 0) (Ast.tRel 0)) [heads_parameter] ↦
    Some (Ast.tProd heads_name (staged_direct_box 0) (staged_direct_box 1)).
Proof. staged_direct_exec. Qed.
Example staged_direct_application :
  staged_direct_test_run staged_test_declarations
    (Ast.mkApps (Ast.tLambda heads_name (staged_direct_box 1) (Ast.tRel 0)) [Ast.tRel 0])
    staged_direct_context ↦ Some (staged_direct_box 1).
Proof. staged_direct_exec. Qed.
Example staged_direct_cast :
  staged_direct_test_run staged_test_declarations
    (Ast.tCast (Ast.tRel 0) Cast (staged_direct_box 1)) staged_direct_context ↦ Some (staged_direct_box 1).
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_bad_cast :
  staged_direct_test_run staged_test_declarations
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tSort Sort.type0)) staged_direct_context ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_pending_constructor :
  staged_direct_test_run staged_test_declarations (Ast.tConstruct heads_box 0 []) [] ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_preserves_completed_constructor :
  staged_direct_test_run staged_test_declarations (Ast.tConstruct heads_unit 0 []) [] ↦
    Some (Ast.tInd heads_unit []).
Proof. staged_direct_exec. Qed.
Example staged_direct_preserves_completed_case :
  staged_direct_test_run staged_case_declarations
    (Ast.tCase cases_info cases_predicate (Ast.tRel 0) cases_branches) cases_context ↦
    Some TemplateDirectCheckTests.cases_type.
Proof. staged_direct_exec. Qed.
Example staged_direct_preserves_completed_projection :
  staged_direct_test_run staged_projection_declarations
    (Ast.tProj projection_first (Ast.tRel 0)) projection_context ↦ Some (Ast.tSort Sort.type0).
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_shadowed_case :
  staged_direct_test_run (stage_arities cases_declarations cases_bool.(inductive_mind) staged_test_box)
    (Ast.tCase cases_info cases_predicate (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. staged_direct_exec. Qed.
Example staged_direct_rejects_shadowed_projection :
  staged_direct_test_run (stage_arities projection_declarations projection_pack.(inductive_mind) staged_test_box)
    (Ast.tProj projection_first (Ast.tRel 0)) projection_context ↦ None.
Proof. staged_direct_exec. Qed.
