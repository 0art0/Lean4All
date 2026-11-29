(* Distributed under the terms of the MIT license. *)
(** Validation adapters for completed declarations and completed environment
    walks. Requested names are permitted to be forward references during a
    walk; the final check requires each request to have become available. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import NatRegistration.
From MetaRocq.Template Require Import Ast TemplateNatRegistration.
From Partial Require Import Util Partial.

Definition literal_result_map {A B} (f : A -> B) (source : partial A) : partial B :=
 guarded (defined source) (fun p => f (value source p)).
Lemma literal_result_map_spec {A B} (f : A -> B) source result :
 literal_result_map f source ↦ result <-> exists original, source ↦ original /\ f original = result.
Proof.
 split.
 - intros [ready returned]. exists (value source ready). split.
   + split;[exact ready|intros other;apply unique_value].
   + exact (returned ready).
 - intros [original [[ready returned] same]]. split;[exact ready|].
   intros other;cbn. rw (returned other). exact same.
Qed.
Lemma literal_result_map_identity {A} (f : A -> A) source :
 (forall x,f x=x) -> literal_result_map f source ≈ source.
Proof. intros identity. split;[reflexivity|]. intros p q;cbn. rw identity. apply unique_value. Qed.

Definition literal_validate_declaration requests key (result : option Ast.Env.mutual_inductive_body) :=
 match result with
 | None => None
 | Some md => if template_literal_declarationb requests key md then Some md else None
 end.
Definition literal_validate_worker requests
 (worker : Ast.Env.global_env_ext -> kername -> Ast.Env.mutual_inductive_body -> partial (option Ast.Env.mutual_inductive_body))
 env key raw := literal_result_map (literal_validate_declaration requests key) (worker env key raw).
Lemma literal_validate_worker_accepts requests worker env key raw checked :
 literal_validate_worker requests worker env key raw ↦ Some checked <->
 worker env key raw ↦ Some checked /\
 (forall kind,requested requests kind=Some key -> template_literal_shape kind checked).
Proof.
 unfold literal_validate_worker. rw literal_result_map_spec.
 split.
 - intros [[md|] [execution returned]];[|discriminate].
   cbn [literal_validate_declaration] in returned.
   destruct (template_literal_declarationb requests key md) eqn:valid;[|discriminate].
   injection returned as <-. split;[exact execution|now apply template_literal_declaration_spec].
 - intros [execution valid]. exists (Some checked);split;[exact execution|].
   cbn [literal_validate_declaration]. apply template_literal_declaration_spec in valid. now rw valid.
Qed.
Lemma literal_validate_worker_no_requests worker env key raw :
 literal_validate_worker no_literal_requests worker env key raw ≈ worker env key raw.
Proof.
 apply literal_result_map_identity. intros [md|];[|reflexivity].
 cbn [literal_validate_declaration]. now rw no_literal_requests_accepts.
Qed.

Definition literal_validate_environment requests (result : option Ast.Env.global_declarations) :=
 match result with
 | None => None
 | Some ds => if template_literal_requestsb ds requests then Some ds else None
 end.
Definition literal_validate_walk requests
 (walk : Ast.Env.global_declarations -> partial (option Ast.Env.global_declarations)) input :=
 literal_result_map (literal_validate_environment requests) (walk input).
Lemma literal_validate_walk_accepts requests walk input checked :
 literal_validate_walk requests walk input ↦ Some checked <->
 walk input ↦ Some checked /\ template_literal_completed checked requests.
Proof.
 unfold literal_validate_walk. rw literal_result_map_spec.
 split.
 - intros [[ds|] [execution returned]];[|discriminate].
   cbn [literal_validate_environment] in returned.
   destruct (template_literal_requestsb ds requests) eqn:valid;[|discriminate].
   injection returned as <-. split;[exact execution|now apply template_literal_requests_spec].
 - intros [execution valid]. exists (Some checked);split;[exact execution|].
   cbn [literal_validate_environment]. apply template_literal_requests_spec in valid. now rw valid.
Qed.
Lemma literal_validate_walk_no_requests walk input :
 literal_validate_walk no_literal_requests walk input ≈ walk input.
Proof.
 apply literal_result_map_identity. intros [ds|];[|reflexivity].
 cbn [literal_validate_environment]. now rw template_literal_no_requests.
Qed.
