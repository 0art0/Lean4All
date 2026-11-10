(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatLiteralShape.

(** Metadata survives type conversion and universe lifting of a literal. *)
Definition literal_typing_metadata (Σ : global_env_ext) ind : Type :=
 {md : mutual_inductive_body &
  literal_nat_rule_view ind.(inductive_mind) md *
  (lookup_env Σ.1 ind.(inductive_mind) = Some (InductiveDecl md)) *
  (ind.(inductive_ind) = 0)}.

Lemma literal_typed_metadata {cf : checker_flags} {gc : GuardChecker} :
 forall Σ Γ t A, typing Σ Γ t A ->
 match t return Type with
 | tNat ind _ => literal_typing_metadata Σ ind
 | _ => unit
 end.
Proof.
 fix recurse 5. intros Σ Γ t A typed;destruct typed;cbn;try exact tt.
 all: try (destruct t;try exact tt).
 all: try match goal with
 | old : typing ?E ?G (tNat ?ind ?value) ?B |- _ =>
   exact (recurse E G (tNat ind value) B old)
 end.
 exists md. split;[split;[exact view|eassumption]|reflexivity].
Qed.
