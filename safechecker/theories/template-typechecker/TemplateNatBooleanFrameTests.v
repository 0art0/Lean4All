(* Distributed under the terms of the MIT license. *)
(** Operational controls for finite frame registration. They make no claim
    that the fixture environment has been checked by the environment checker.
    The proof argument is an axiom; discovering it grants no data equation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatRegistrationTests PCUICNatArithmetic.
From MetaRocq.TemplatePCUIC Require Import PCUICNatRegistrationBridgeTests.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatBooleanFrameValidation TemplateDirectDeclarationTests TemplateDirectCheckTests TemplateDirectCheckApplication.
From MetaRocq.SafeChecker Require Import TemplateDeclarationIndex.
From Partial Require Import Partial.
From MetaRocq.SafeChecker Require Import TemplateConversionPartial TemplateConversionTwoContexts
 TemplateConversionTestFixtures TemplateConversionOrigins TemplateDirectCheckEliminations
 TemplateDirectDeclarationCheck TemplateDirectEnvCheck TemplateConversionCumul
 TemplateConversionBackend TemplateDirectConversionModel TemplateNatArithmeticDeclaration
 TemplateNatArithmeticBackend TemplateNatBooleanBackend TemplateCertifiedStrategy.
From MetaRocq.Utils Require Import PartialFixpoint CertifiedShortcut.
From Partial Require Import Util PFix.
From Stdlib Require Import ssreflect ssrbool.
Module FE := Ast.Env.
Definition frame_proposition_key : kername := (MPfile [],"FrameProposition").
Definition frame_proof_key : kername := (MPfile [],"OpaqueFrameProof").
Definition frame_proposition := Ast.tConst frame_proposition_key [].
Definition frame_constant ty relevance : FE.constant_body :=
 {| FE.cst_type := ty; FE.cst_body := None; FE.cst_universes := Monomorphic_ctx;
    FE.cst_relevance := relevance; FE.cst_quot := None; FE.cst_height := 0; FE.cst_abbrev := false; FE.cst_opaque := false  |}.
Definition frame_declarations :=
 (frame_proof_key, FE.ConstantDecl (frame_constant frame_proposition Irrelevant)) ::
 (frame_proposition_key, FE.ConstantDecl (frame_constant (Ast.tSort sSProp) Relevant)) :: tr_declarations.
Definition frame_universes := template_universes (nr_after_bool, Monomorphic_ctx).
Definition frame_sort_valid (_ : sort) := true.
Definition frame_instance_valid (_ : universes_decl) (_ : Instance.t) := true.
Definition frame_negate := Ast.tLambda arithmetic_binder (Ast.tSort sSProp) (Ast.tRel 0).
Definition frame_positive := Ast.tLambda arithmetic_binder (Ast.tInd (mkInd nr_bool 0) []) frame_proposition.
Definition frame_always_yes := Ast.mkApps (Ast.tRel 1)
 [Ast.mkApps (Ast.tRel 3) [Ast.tConst frame_proof_key []]].
Definition frame_always_no := Ast.mkApps (Ast.tRel 0)
 [Ast.mkApps (Ast.tRel 2) [Ast.tConst frame_proof_key []]].
Definition frame_register := arithmetic_validate_frame frame_declarations frame_universes
 frame_sort_valid frame_instance_valid (mkInd nr_nat 0) (mkInd nr_bool 0)
 frame_negate frame_positive frame_positive.
Definition frame_boundary := arithmetic_frame_boundary_check frame_declarations frame_universes
 frame_sort_valid frame_instance_valid (mkInd nr_nat 0) (mkInd nr_bool 0)
 frame_negate frame_positive frame_positive.

Definition frame_boolean_case :=
 Ast.tCase {| ci_ind := mkInd nr_bool 0; ci_npar := 0; ci_relevance := Relevant |}
 {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [arithmetic_binder];
    Ast.preturn := Ast.tInd (mkInd nr_nat 0) []; Ast.pinvert := Some [] |}
 (Ast.tRel 4)
 [{| Ast.bcontext := []; Ast.bbody := frame_always_no |};
  {| Ast.bcontext := []; Ast.bbody := frame_always_yes |}].

Ltac frame_cases_step :=
  cbv beta iota zeta delta [shared_lift shared_subst shared_instance syntax_equal Ast.isApp Ast.mkApps Ast.map_predicate Ast.map_branch Ast.pparams Ast.preturn Ast.puinst Ast.pcontext Ast.pinvert Ast.bcontext Ast.bbody TemplateBasicAst.map_context TemplateBasicAst.map_decl
    ci_ind ci_npar inductive_mind inductive_ind mapi
    Ast.Env.cstr_args Ast.Env.cstr_indices Ast.Env.cstr_type Ast.Env.ind_ctors Ast.Env.ind_indices Ast.Env.ind_params Ast.Env.ind_bodies
    List.app List.map List.rev List.firstn fst snd nth_error option_map eqb relevance_of_sort heads_name binder_relevance
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    template_lookup direct_constant direct_lambda direct_let direct_apply direct_application direct_global_infer direct_global_checked_view direct_cast direct_sort direct_check direct_head template_subst_context template_indices_context template_motive template_predicate_context template_abstract
    template_parameter_values template_context_values template_context_values_outer template_context_names
    template_inductive_subst template_context_arguments template_fields_context template_branch_application template_motive_application direct_case direct_case_branches direct_check_with direct_redex_head direct_product_view template_cumul_conv cumul_accept];
  lazymatch goal with
  | |- context [template_shared_lookup ?ds ?key] =>
      rw (template_shared_lookup_correct ds key); frame_cases_step
  | |- context [template_lookup_list ?ds ?key] =>
      let result := eval vm_compute in (template_lookup_list ds key) in
      change (template_lookup_list ds key) with result; frame_cases_step
  | |- context [@direct_global_head ?ds ?sig ?vi ?raw] =>
      let result := eval vm_compute in (@direct_global_head ds sig vi raw) in
      let same := fresh "head" in
      assert (same : @direct_global_head ds sig vi raw = result) by heads_compute;
      rw same; clear same; frame_cases_step
  | |- context [direct_global_view ?ds ?vi ?raw] => unfold direct_global_view; frame_cases_step
  | |- context [template_predicate_context ?ci ?md ?id ?p] =>
      let result := eval vm_compute in (template_predicate_context ci md id p) in
      change (template_predicate_context ci md id p) with result; frame_cases_step
  | |- context [template_branch_application ?ci ?md ?id ?p ?cd ?k ?names] =>
      let result := eval vm_compute in (template_branch_application ci md id p cd k names) in
      change (template_branch_application ci md id p cd k names) with result; frame_cases_step
  | |- direct_global_application _ _ _ _ _ _ ↦ _ =>
      cbn [direct_global_application]; frame_cases_step
  | |- context [@direct_signature_lookup ?ds ?sig ?ind] =>
      let found := eval vm_compute in (@direct_signature_lookup ds sig ind) in
      change (@direct_signature_lookup ds sig ind) with found; frame_cases_step
  | |- context [template_inductive ?ds ?ind] =>
      let found := eval vm_compute in (template_inductive ds ind) in
      change (template_inductive ds ind) with found; frame_cases_step
  | |- context [template_constructor ?ds ?ind ?k] =>
      let found := eval vm_compute in (template_constructor ds ind k) in
      change (template_constructor ds ind k) with found; frame_cases_step
  | |- direct_arguments ?ds ?u ?Γ ?Δ ?subs ?inputs ↦ _ =>
      let telescope := eval vm_compute in Δ in
      change Δ with telescope;
      cbn [direct_arguments map fst snd TemplateBasicAst.decl_body TemplateBasicAst.decl_type]; frame_cases_step
  | |- p_ret ?computed ↦ ?expected =>
      first [apply hasdef_ret |
        let same := fresh "same" in
        assert (same : computed = expected) by
          (repeat first [reflexivity | heads_compute | progress f_equal]);
        rw same; apply hasdef_ret]
  | |- template_backend_run _ _ _ ↦ _ =>
      apply template_backend_graph_value;
      solve_partial_graph
  | |- template_split_run _ _ _ ↦ _ =>
      apply template_split_graph_value;
      solve_partial_graph
  | |- direct_bind _ _ ↦ _ =>
      unfold direct_bind; eapply hasdef_bind; [frame_cases_step|cbv beta iota; frame_cases_step]
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [frame_cases_step|frame_cases_step]
  | |- direct_backend_cumul _ _ _ _ _ ↦ _ => cases_step
  | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ => cases_step
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ =>
      unfold infer_template_conversion_split, infer_template_conversion_with; frame_cases_step
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); frame_cases_step|]; cbv beta iota);
      cbn; declaration_reduce_ifs;
      lazymatch goal with |- orec_returns _ (o_ret ?v) _ => exact (returns_ret v) | _ => constructor end
  | |- (if ?b then _ else _) ↦ _ =>
      let reduced := eval compute in b in change b with reduced; frame_cases_step
  | |- context [TemplateDirectCheck.T.lift ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.lift n k t) in
      change (TemplateDirectCheck.T.lift n k t) with r; cbv beta iota; frame_cases_step
  | |- context [TemplateDirectCheck.T.subst ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.subst n k t) in
      change (TemplateDirectCheck.T.subst n k t) with r; cbv beta iota; frame_cases_step
  | |- context [template_sort_leq ?u ?a ?b] =>
      let r := eval vm_compute in (template_sort_leq u a b) in
      change (template_sort_leq u a b) with r; cbv beta iota; frame_cases_step
  | |- context [@length ?A ?l] =>
      let r := eval vm_compute in (@length A l) in
      progress change (@length A l) with r; cbv beta iota; frame_cases_step
  | |- context [if ?b then _ else _] =>
      let r := eval vm_compute in b in
      progress change b with r; cbv beta iota; frame_cases_step
  | |- ?G => fail 1 "Unsupported execution goal:" G
  end.

Ltac frame_exec :=
 cbv beta iota zeta delta [frame_register frame_boundary frame_declarations frame_universes frame_sort_valid frame_instance_valid
  frame_negate frame_positive frame_proposition frame_proof_key frame_proposition_key frame_constant
  frame_always_yes frame_always_no frame_boolean_case arithmetic_raw_frame_context
  arithmetic_raw_frame_boundary_context arithmetic_raw_frame_boundary_body arithmetic_raw_handler_domain
  arithmetic_raw_proof_map arithmetic_raw_code_apply arithmetic_raw_nat
  AstUtils.decompose_app Ast.mkApps app firstn template_subst_context
  arithmetic_raw_boolean
  Ast.Env.vass TemplateBasicAst.decl_name TemplateBasicAst.decl_type TemplateBasicAst.decl_body];
 lazymatch goal with
   | |- arithmetic_validate_frame _ _ _ _ _ _ _ _ _ _ ↦ _ => unfold arithmetic_validate_frame;frame_exec
   | |- arithmetic_validate_frame_body _ _ _ _ _ _ _ _ _ _ ↦ _ => unfold arithmetic_validate_frame_body;frame_exec
   | |- arithmetic_frame_infer _ _ _ _ _ _ ↦ _ => unfold arithmetic_frame_infer; declaration_reduce_ifs;frame_exec
   | |- arithmetic_code_function_check _ _ _ _ _ _ ↦ _ => unfold arithmetic_code_function_check;frame_exec
   | |- arithmetic_frame_body_check _ _ _ _ _ _ _ _ _ _ ↦ _ => unfold arithmetic_frame_body_check;frame_exec
   | |- arithmetic_frame_boundary_check _ _ _ _ _ _ _ _ _ _ _ ↦ _ => unfold arithmetic_frame_boundary_check;frame_exec
   | |- (if ?flag then _ else _) ↦ _ =>
       let computed := eval vm_compute in flag in change flag with computed;frame_exec
   | |- isconv_template_split _ _ _ _ _ _ _ ↦ _ => unfold isconv_template_split;frame_exec
   | |- template_split_run _ _ _ ↦ _ => apply template_split_graph_value;solve_partial_graph
   | |- direct_check _ _ _ _ _ ↦ _ => unfold direct_check;frame_exec
   | |- direct_bind _ _ ↦ _ => unfold direct_bind;eapply hasdef_bind;[frame_exec|cbv beta iota;frame_exec]
   | |- p_bind _ _ ↦ _ => eapply hasdef_bind;[frame_exec|cbv beta iota;frame_exec]
 | _ => frame_cases_step
 end.

Example frame_well_typed_body_passes_initial_check :
 arithmetic_validate_frame_body frame_declarations frame_universes frame_sort_valid frame_instance_valid
  (mkInd nr_nat 0) (mkInd nr_bool 0) frame_negate frame_positive frame_positive frame_always_yes
 ↦ Some tt.
Proof. frame_exec. Qed.
Example frame_true_discovers_and_checks_opaque_argument :
 frame_boundary frame_always_yes true ↦ Some
  (Ast.mkApps (Ast.tRel 3) [Ast.tConst frame_proof_key []]).
Proof. frame_exec. Qed.
Example frame_false_rejects_unconditional_true_handler :
 frame_boundary frame_always_yes false ↦ None.
Proof. frame_exec. Qed.
Example frame_unconditional_true_is_not_registered : frame_register frame_always_yes ↦ None.
Proof. frame_exec. Qed.
Example frame_true_rejects_unconditional_false_handler : frame_boundary frame_always_no true ↦ None.
Proof. frame_exec. Qed.
Example frame_unconditional_false_is_not_registered : frame_register frame_always_no ↦ None.
Proof. frame_exec. Qed.

Example frame_two_branches_typecheck :
 arithmetic_validate_frame_body frame_declarations frame_universes frame_sort_valid frame_instance_valid
  (mkInd nr_nat 0) (mkInd nr_bool 0) frame_negate frame_positive frame_positive frame_boolean_case ↦ Some tt.
Proof. frame_exec. Qed.
Example frame_two_certified_branches_are_registered : frame_register frame_boolean_case ↦ Some tt.
Proof. frame_exec. Qed.

Example frame_ill_typed_discovered_argument_is_rejected :
 frame_boundary (Ast.mkApps (Ast.tRel 1) [Ast.tSort Sort.type1]) true ↦ None.
Proof. frame_exec. Qed.
