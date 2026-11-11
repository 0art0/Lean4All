(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionDeltaFree
  TemplateConversionTestFixtures.
From MetaRocq.UntypedSafeChecker Require Import UntypedLazyDeltaTests UntypedRecursiveTests.
From Partial Require Import Partial.
Import ListNotations.

Local Definition expose :=
  TemplateDeltaFree.expose recursive_projection_declarations template_exact_universes [].

Ltac expose_graph :=
  unfold expose, TemplateDeltaFree.expose, TemplateDeltaFree.run;
  lazymatch goal with
  | |- @computational_pfix ?Q ?R ?body ?q ↦ ?r =>
    apply (proj1 (@computational_pfix_graph_iff Q R body q r))
  end; solve_partial_graph.

Example opaque_at_a_transparent_constant :
  expose recursive_alias ↦ Some recursive_alias.
Proof. apply TemplateDeltaFree.constants_remain_opaque. Qed.

Example repeated_beta_without_delta :
  expose (recursive_beta (recursive_beta recursive_alias)) ↦ Some recursive_alias.
Proof. expose_graph. Qed.

Example repeated_zeta_without_delta :
  expose (recursive_zeta (recursive_zeta recursive_alias)) ↦ Some recursive_alias.
Proof. expose_graph. Qed.

Example projection_without_delta :
  expose (recursive_project recursive_alias) ↦ Some recursive_alias.
Proof. expose_graph. Qed.

Definition exposure_case field :=
  tCase {| ci_ind := recursive_record; ci_npar := 0; ci_relevance := Relevant |}
    {| puinst := []; pparams := []; pcontext := [ld_name];
       preturn := tSort Sort.type1; pinvert := None |}
    (tApp (tConstruct recursive_record 0 []) [field])
    [{| bcontext := [ld_name]; bbody := tRel 0 |}].

Example iota_without_delta :
  expose (exposure_case recursive_alias) ↦ Some recursive_alias.
Proof. expose_graph. Qed.

Definition exposure_fix :=
  tFix [{| dname := ld_name;
           dtype := tProd ld_name (tInd recursive_record []) (tSort Sort.type1);
           dbody := tLambda ld_name (tInd recursive_record []) recursive_alias;
           rarg := 0 |}] 0.

Example fixpoint_without_delta :
  expose (tApp exposure_fix [tApp (tConstruct recursive_record 0 []) [tSort Sort.type0]])
    ↦ Some recursive_alias.
Proof. expose_graph. Qed.

Definition exposure_cofix :=
  tCoFix [{| dname := ld_name; dtype := tInd recursive_record [];
             dbody := tApp (tConstruct recursive_record 0 []) [recursive_alias];
             rarg := 0 |}] 0.

Example cofixpoint_projection_without_delta :
  expose (tProj recursive_projection exposure_cofix) ↦ Some recursive_alias.
Proof. expose_graph. Qed.

Example alternating_head_reductions_without_delta :
  expose (recursive_beta (exposure_case (recursive_zeta
    (recursive_project (recursive_beta recursive_alias))))) ↦ Some recursive_alias.
Proof. expose_graph. Qed.
