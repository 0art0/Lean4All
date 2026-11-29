(* Distributed under the terms of the MIT license. *)
(** Discovery on the unchanged reference runner. Neither a discovered name
    nor its occurrence in a trace certifies a worker equation. *)
From MetaRocq.Utils Require Import utils ObservedRecursion.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts.
From Partial Require Import Partial PFix.

Record arithmetic_worker_observation := {
 worker_observed_context : Ast.Env.context;
 worker_observed_term : Ast.term
}.
Definition arithmetic_dite_hint (key : kername) :=
 String.prefix "[""dite""]@" (snd key) || String.prefix "dite@" (snd key).

Definition arithmetic_worker_inspect (q : template_split_request) :
 option arithmetic_worker_observation :=
 match q with
 | split_local (request_whnf context term) =>
   match AstUtils.decompose_app term with
   | (Ast.tConst key _,[Ast.tInd _ []; _; _; _; _]) =>
     if arithmetic_dite_hint key then
      Some {| worker_observed_context := context; worker_observed_term := term |}
     else None
   | _ => None
   end
 | _ => None
 end.

Definition arithmetic_observe_worker declarations universes context term :=
 observed_run (TemplateSplit.step declarations universes) arithmetic_worker_inspect
   (split_local (request_whnf context term)).

Theorem arithmetic_observe_worker_reference declarations universes context term result :
 (exists seen, arithmetic_observe_worker declarations universes context term ↦ (result,seen)) <->
 graph (TemplateSplit.step declarations universes)
   (split_local (request_whnf context term)) result.
Proof. apply observed_run_reference. Qed.

(** These controls concern discovery only; no declaration or equation is
    accepted on account of the observer's output. *)
Definition worker_observation_probe :=
 Ast.mkApps (Ast.tConst (MPfile [],"[""dite""]@0") [])
   [Ast.tInd (mkInd (MPfile [],"NatProbe") 0) [];
    Ast.tRel 0;Ast.tRel 1;Ast.tRel 2;Ast.tRel 3].
Example worker_data_conditional_is_discovered :
 arithmetic_worker_inspect (split_local (request_whnf [] worker_observation_probe)) =
 Some {|worker_observed_context := [];worker_observed_term := worker_observation_probe|}.
Proof. vm_compute;reflexivity. Qed.
Example worker_inference_is_not_a_data_observation :
 arithmetic_worker_inspect (split_local (request_infer [] worker_observation_probe)) = None.
Proof. reflexivity. Qed.
Example worker_sort_valued_conditional_is_not_discovered :
 arithmetic_worker_inspect (split_local (request_whnf []
  (Ast.mkApps (Ast.tConst (MPfile [],"[""dite""]@0") [])
   [Ast.tSort sSProp;Ast.tRel 0;Ast.tRel 1;Ast.tRel 2;Ast.tRel 3]))) = None.
Proof. vm_compute;reflexivity. Qed.
