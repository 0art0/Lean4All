(* Distributed under the terms of the MIT license. *)
(** Graph executions exercise recursive signature reading and the isolation
    of pending declarations. Finite call graphs certify the tests. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionTestFixtures
  TemplateDirectCheckHeadTests TemplateStagedEnvironment TemplateStagedEnvironmentTests
  TemplateStagedConversion.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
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
