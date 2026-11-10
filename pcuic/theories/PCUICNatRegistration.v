(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Export NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICReflect.

(** The requested names are input configuration. A usable registry is derived
    from the actual prefix and is certified only by the executable shape test.
    Environment typing remains a separate obligation: shape validation alone
    is not a proof of well-typedness. *)
Module PCUICLiteralRegistration := LiteralRegistration PCUICTerm PCUICTermDecide PCUICEnvironment.
Import PCUICLiteralRegistration.

Record usable_literal_registry (Σ : global_env) := {
 usable_names : literal_requests;
 usable_names_completed : completed Σ usable_names }.
Arguments usable_names {Σ} _.
Arguments usable_names_completed {Σ} _.

Definition stage_literal_registry Σ requests : usable_literal_registry Σ :=
 {| usable_names := active Σ requests;
    usable_names_completed := active_completed Σ requests |}.

Definition usable_nat Σ requests : option inductive :=
 option_map (fun kn => mkInd kn 0) (resolve Σ requests LiteralNat).
Definition usable_bool Σ requests : option inductive :=
 option_map (fun kn => mkInd kn 0) (resolve Σ requests LiteralBool).

Lemma staged_registry_arities_fresh Σ u requests key md :
 lookup_env Σ key = None ->
 usable_names (stage_literal_registry (arities_env (Σ,u) key md).1 requests) =
 usable_names (stage_literal_registry Σ requests).
Proof. exact (active_arities_fresh Σ u requests key md). Qed.

Lemma usable_nat_lookup Σ requests ind : usable_nat Σ requests = Some ind ->
 exists kn md, ind = mkInd kn 0 /\
 lookup_env Σ kn = Some (InductiveDecl md) /\ shape LiteralNat kn md.
Proof.
 unfold usable_nat. destruct (resolve Σ requests LiteralNat) as [kn|] eqn:resolved;cbn;[|discriminate].
 intros same;injection same as <-. apply resolve_spec in resolved.
 destruct (proj2 resolved) as [md [found good]]. exists kn,md;auto.
Qed.

Lemma usable_bool_lookup Σ requests ind : usable_bool Σ requests = Some ind ->
 exists kn md, ind = mkInd kn 0 /\
 lookup_env Σ kn = Some (InductiveDecl md) /\ shape LiteralBool kn md.
Proof.
 unfold usable_bool. destruct (resolve Σ requests LiteralBool) as [kn|] eqn:resolved;cbn;[|discriminate].
 intros same;injection same as <-. apply resolve_spec in resolved.
 destruct (proj2 resolved) as [md [found good]]. exists kn,md;auto.
Qed.
