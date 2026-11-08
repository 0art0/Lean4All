(* Distributed under the terms of the MIT license. *)
(** Direct cases: typed inversion indices, motives, branches and rejection.
    Finite call graphs certify these executable regressions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion
  TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitValues
  PartialFixpointGraph TemplateConversionTestFixtures TemplateDirectCheck
  TemplateDirectCheckArguments TemplateDirectCheckSpines TemplateDirectCheckHeads
  TemplateDirectCheckCaseShape TemplateDirectCheckCase TemplateDirectCheckCasts TemplateDirectCheckHeadTests.
From MetaRocq.SafeChecker Require Import TemplateConversionBackend TemplateDirectConversionModel.
From MetaRocq.SafeChecker Require PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope string_scope.

Definition cases_bool := mkInd (MPfile [], "DirectBool") 0.
Definition cases_declarations :=
  (cases_bool.(inductive_mind), heads_decl cases_bool [] []
    [heads_ctor [] [] (Ast.tRel 0); heads_ctor [] [] (Ast.tRel 0)]) :: heads_declarations.
Definition cases_info := {| ci_ind := cases_bool; ci_npar := 0; ci_relevance := Relevant |}.
Definition cases_predicate : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [heads_name];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := Some [] |}.
Definition cases_branch names body : Ast.branch Ast.term := {| Ast.bcontext := names; Ast.bbody := body |}.
Definition cases_tt := Ast.tConstruct heads_unit 0 [].
Definition cases_branches := [cases_branch [] cases_tt; cases_branch [] cases_tt].
Definition cases_context := [Ast.Env.vass heads_name (Ast.tInd cases_bool [])].
Definition cases_run raw Γ := template_direct_infer_casts cases_declarations
  (template_constraint_universes UnivConstraintSet.empty) (fun _ => true) heads_instance raw Γ.
Definition cases_type := Ast.mkApps (Ast.tLambda heads_name (Ast.tInd cases_bool [])
  (Ast.tInd heads_unit [])) [Ast.tRel 0].

Ltac cases_step :=
  cbv beta iota zeta delta [Ast.isApp Ast.mkApps Ast.map_predicate Ast.map_branch Ast.pparams Ast.preturn Ast.puinst Ast.pcontext Ast.pinvert Ast.bcontext Ast.bbody Ast.Env.ind_ctors app map fst snd nth_error option_map eqb relevance_of_sort heads_name binder_relevance
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    direct_lambda direct_let direct_apply direct_application direct_global_infer direct_global_checked_view direct_cast direct_sort direct_check direct_head direct_case direct_case_branches direct_check_with direct_redex_head direct_product_view template_cumul_conv];
  lazymatch goal with
  | |- context [@direct_global_head ?ds ?sig ?vi ?raw] =>
      let result := eval vm_compute in (@direct_global_head ds sig vi raw) in
      let same := fresh "head" in
      assert (same : @direct_global_head ds sig vi raw = result) by heads_compute;
      rw same; clear same; cases_step
  | |- context [direct_global_view ?ds ?vi ?raw] => unfold direct_global_view; cases_step
  | |- context [template_predicate_context ?ci ?md ?id ?p] =>
      let result := eval vm_compute in (template_predicate_context ci md id p) in
      change (template_predicate_context ci md id p) with result; cases_step
  | |- context [template_branch_application ?ci ?md ?id ?p ?cd ?k ?names] =>
      let result := eval vm_compute in (template_branch_application ci md id p cd k names) in
      change (template_branch_application ci md id p cd k names) with result; cases_step
  | |- direct_global_application _ _ _ _ _ _ ↦ _ =>
      cbn [direct_global_application]; cases_step
  | |- context [@direct_signature_lookup ?ds ?sig ?ind] =>
      let found := eval vm_compute in (@direct_signature_lookup ds sig ind) in
      change (@direct_signature_lookup ds sig ind) with found; cases_step
  | |- context [template_inductive ?ds ?ind] =>
      let found := eval vm_compute in (template_inductive ds ind) in
      change (template_inductive ds ind) with found; cases_step
  | |- context [template_constructor ?ds ?ind ?k] =>
      let found := eval vm_compute in (template_constructor ds ind k) in
      change (template_constructor ds ind k) with found; cases_step
  | |- direct_arguments ?ds ?u ?Γ ?Δ ?subs ?inputs ↦ _ =>
      let telescope := eval vm_compute in Δ in
      change Δ with telescope;
      cbn [direct_arguments map fst snd TemplateBasicAst.decl_body TemplateBasicAst.decl_type]; cases_step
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
      unfold direct_bind; eapply hasdef_bind; [cases_step|cbv beta iota; cases_step]
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [cases_step|cases_step]
  | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion, infer_template_conversion_with; cases_step
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ =>
      unfold infer_template_conversion_split, infer_template_conversion_with; cases_step
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); cases_step|]; cbv beta iota);
      cbn; constructor
  | |- (if ?b then _ else _) ↦ _ =>
      let reduced := eval compute in b in change b with reduced; cases_step
  | |- context [TemplateDirectCheck.T.lift ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.lift n k t) in
      change (TemplateDirectCheck.T.lift n k t) with r; cbv beta iota; cases_step
  | |- context [TemplateDirectCheck.T.subst ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.subst n k t) in
      change (TemplateDirectCheck.T.subst n k t) with r; cbv beta iota; cases_step
  | |- context [template_sort_leq ?u ?a ?b] =>
      let r := eval vm_compute in (template_sort_leq u a b) in
      change (template_sort_leq u a b) with r; cbv beta iota; cases_step
  | |- context [@length ?A ?l] =>
      let r := eval vm_compute in (@length A l) in
      progress change (@length A l) with r; cbv beta iota; cases_step
  | |- context [if ?b then _ else _] =>
      let r := eval vm_compute in b in
      progress change b with r; cbv beta iota; cases_step
  | |- ?G => fail 1 "Unsupported execution goal:" G
  end.

Ltac cases_exec := cbv beta iota zeta delta [cases_run cases_predicate cases_info cases_branches cases_branch cases_context cases_tt]; cases_step.

Example direct_case_boolean :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0) cases_branches) cases_context ↦ Some cases_type.
Proof. cases_exec. Qed.
Example direct_case_rejects_unbound_scrutinee :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 1) cases_branches) cases_context ↦ None.
Proof. cases_exec. Qed.
Example direct_case_rejects_missing_branch :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0) [cases_branch [] cases_tt]) cases_context ↦ None.
Proof. cases_exec. Qed.
Example direct_case_rejects_extra_branch :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0) (cases_branches ++ [cases_branch [] cases_tt])) cases_context ↦ None.
Proof. cases_exec. Qed.
Example direct_case_rejects_bad_branch :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0)
    [cases_branch [] cases_tt; cases_branch [] (Ast.tRel 1)]) cases_context ↦ None.
Proof. cases_exec. Qed.
Example direct_case_rejects_bad_branch_context :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0)
    [cases_branch [heads_name] cases_tt; cases_branch [] cases_tt]) cases_context ↦ None.
Proof. cases_exec. Qed.
Definition cases_without_indices : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [heads_name];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := None |}.
Example direct_case_requires_inversion_indices :
  cases_run (Ast.tCase cases_info cases_without_indices (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. unfold cases_without_indices. cases_exec. Qed.
Definition cases_indexed_info := {| ci_ind := heads_indexed; ci_npar := 1; ci_relevance := Relevant |}.
Definition cases_indexed_predicate : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := [Ast.tInd heads_unit []]; Ast.pcontext := [heads_name; heads_name];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := Some [cases_tt] |}.
Definition cases_indexed_context := [Ast.Env.vass heads_name
  (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tInd heads_unit []; cases_tt])].
Definition cases_indexed_type := Ast.mkApps
  (Ast.tLambda heads_name (Ast.tInd heads_unit [])
    (Ast.tLambda heads_name (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tInd heads_unit []; Ast.tRel 0])
      (Ast.tInd heads_unit []))) [cases_tt; Ast.tRel 0].
Example direct_case_indexed :
  cases_run (Ast.tCase cases_indexed_info cases_indexed_predicate (Ast.tRel 0)
    [cases_branch [heads_name] (Ast.tRel 0)]) cases_indexed_context ↦ Some cases_indexed_type.
Proof. unfold cases_indexed_info, cases_indexed_predicate, cases_indexed_context. cases_exec. Qed.

Definition cases_dependent_context :=
  [Ast.Env.vass heads_name (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tInd heads_unit []; cases_tt]);
   Ast.Env.vass heads_name (Ast.tProd heads_name (Ast.tInd heads_unit []) (Ast.mkApps (Ast.tRel 1) [Ast.tRel 0]));
   Ast.Env.vass heads_name (Ast.tProd heads_name (Ast.tInd heads_unit []) (Ast.tSort Sort.type0))].
Definition cases_dependent_predicate : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := [Ast.tInd heads_unit []]; Ast.pcontext := [heads_name; heads_name];
     Ast.preturn := Ast.mkApps (Ast.tRel 4) [Ast.tRel 1]; Ast.pinvert := Some [cases_tt] |}.
Definition cases_dependent_type := Ast.mkApps
  (Ast.tLambda heads_name (Ast.tInd heads_unit [])
    (Ast.tLambda heads_name (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tInd heads_unit []; Ast.tRel 0])
      (Ast.mkApps (Ast.tRel 4) [Ast.tRel 1]))) [cases_tt; Ast.tRel 0].
Example direct_case_dependent_motive :
  cases_run (Ast.tCase cases_indexed_info cases_dependent_predicate (Ast.tRel 0)
    [cases_branch [heads_name] (Ast.mkApps (Ast.tRel 2) [Ast.tRel 0])]) cases_dependent_context ↦ Some cases_dependent_type.
Proof. unfold cases_indexed_info, cases_dependent_predicate, cases_dependent_context. cases_exec. Qed.

Definition cases_bad_index : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := [Ast.tInd heads_unit []]; Ast.pcontext := [heads_name; heads_name];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := Some [Ast.tInd heads_unit []] |}.
Example direct_case_rejects_ill_typed_index :
  cases_run (Ast.tCase cases_indexed_info cases_bad_index (Ast.tRel 0)
    [cases_branch [heads_name] (Ast.tRel 0)]) cases_indexed_context ↦ None.
Proof. unfold cases_indexed_info, cases_bad_index, cases_indexed_context. cases_exec. Qed.
Definition cases_bad_motive : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [heads_name];
     Ast.preturn := cases_tt; Ast.pinvert := Some [] |}.
Example direct_case_rejects_unsorted_motive :
  cases_run (Ast.tCase cases_info cases_bad_motive (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. unfold cases_bad_motive. cases_exec. Qed.
Definition cases_bad_context : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := Some [] |}.
Example direct_case_rejects_predicate_context :
  cases_run (Ast.tCase cases_info cases_bad_context (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. unfold cases_bad_context. cases_exec. Qed.
Definition cases_eta_info := {| ci_ind := heads_unit; ci_npar := 0; ci_relevance := Relevant |}.
Example direct_case_rejects_eta_record :
  cases_run (Ast.tCase cases_eta_info cases_predicate cases_tt [cases_branch [] cases_tt]) [] ↦ None.
Proof. unfold cases_eta_info. cases_exec. Qed.
Definition cases_irrelevant_info := {| ci_ind := cases_bool; ci_npar := 0; ci_relevance := Irrelevant |}.
Example direct_case_rejects_wrong_relevance :
  cases_run (Ast.tCase cases_irrelevant_info cases_predicate (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. unfold cases_irrelevant_info. cases_exec. Qed.
Example direct_case_checks_casted_scrutinee :
  cases_run (Ast.tCase cases_info cases_predicate
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tInd cases_bool [])) cases_branches) cases_context ↦ Some cases_type.
Proof. cases_exec. Qed.
Example direct_case_checks_casted_branch :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0)
    [cases_branch [] (Ast.tCast cases_tt Cast (Ast.tInd heads_unit [])); cases_branch [] cases_tt])
      cases_context ↦ Some cases_type.
Proof. cases_exec. Qed.
Example direct_case_rejects_wrong_record :
  cases_run (Ast.tCase cases_info cases_predicate cases_tt cases_branches) cases_context ↦ None.
Proof. cases_exec. Qed.
