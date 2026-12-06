(* Distributed under the terms of the MIT license. *)
(** * Run 192: let-in containers through their zeta image (R160 §2, checker side)

    [mvp_container_z Σ k] is the container block the let-in layer reads for
    the key [k]: the declared block [cmd0], or its zeta image
    [mvp_zeta_block k.1.1 cmd0] when [cmd0] has let-in constructor fields
    and the image exists.  [mvp_container_z_spec] is the disjunctive
    declaration fact of R160 ([cmd = cmd0 \/ zeta image]); a block without
    let-in fields is read as before ([mvp_container_z_noletb]).

    [mvp_icontainer_z kn cmd0] is the lazy container test: the old test
    first, then the test on the zeta image.

    [zt_recarg_okb kn Γ] decides that no recursive field of a constructor
    telescope is hidden behind a let (a field whose zeta'd type concludes
    in the block [kn] concludes in the same inductive before the zeta map);
    [zt_recarg_okb_spec] reflects it to [zt_recarg_ok], the hypothesis of
    the zeta container model ([container_model_zeta],
    ModelNestedZetaBlock.v). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpIContainerNpr NestedMvpCompile NestedMvpZeta.
Set Default Goal Selector "!".

Definition mvp_zeta_or (kn : kername) (c : mutual_inductive_body) : mutual_inductive_body :=
  if mvp_has_letb c then match mvp_zeta_block kn c with Some c' => c' | None => c end else c.

Definition mvp_container_z (Σ : global_declarations) (k : mvp_key) : option mutual_inductive_body :=
  match lookup_global Σ k.1.1 with Some (InductiveDecl c) => Some (mvp_zeta_or k.1.1 c) | _ => None end.

Lemma mvp_zeta_or_spec kn c : mvp_zeta_or kn c = c \/ mvp_zeta_block kn c = Some (mvp_zeta_or kn c).
Proof.
  rw /mvp_zeta_or. destruct (mvp_has_letb c); [|now left].
  destruct (mvp_zeta_block kn c) eqn:e; [now right|now left].
Qed.

Lemma mvp_container_z_spec Σ k cmd : mvp_container_z Σ k = Some cmd ->
  exists cmd0, lookup_global Σ k.1.1 = Some (InductiveDecl cmd0) /\ (cmd = cmd0 \/ mvp_zeta_block k.1.1 cmd0 = Some cmd).
Proof.
  rw /mvp_container_z. destruct (lookup_global Σ k.1.1) as [[|c]|]; try discriminate.
  intros [= <-]. exists c. split; [reflexivity|]. exact (mvp_zeta_or_spec k.1.1 c).
Qed.

Lemma mvp_container_z_noletb Σ k cmd : lookup_global Σ k.1.1 = Some (InductiveDecl cmd) -> mvp_has_letb cmd = false ->
  mvp_container_z Σ k = Some cmd.
Proof. intros hl h. rw /mvp_container_z hl /mvp_zeta_or h. reflexivity. Qed.

Lemma mvp_container_z_none Σ k : mvp_container Σ k = None -> mvp_container_z Σ k = None.
Proof. rw /mvp_container_z /mvp_container. destruct (lookup_global Σ k.1.1) as [[|c]|]; congruence. Qed.

(** Run 196 (A1r): the guarded container is the zeta-or image when the
    recursive-field check holds. *)
Lemma mvp_container_z_gd Σ k cmd : mvp_container Σ k = Some cmd ->
  exists cmd0, lookup_global Σ k.1.1 = Some (InductiveDecl cmd0) /\
    (cmd = cmd0 \/ (zt_block_recarg_okb k.1.1 cmd0 /\ mvp_zeta_block k.1.1 cmd0 = Some cmd /\ mvp_container_z Σ k = Some cmd)).
Proof.
  intros h. destruct (mvp_container_inv Σ k cmd h) as [c [hl ->]]. exists c. split; [exact hl|].
  destruct (mvp_zeta_gd_spec k.1.1 c) as [e|[hlb [hr hz]]]; [now left|right].
  split; [exact hr|]. split; [exact hz|]. rw /mvp_container_z hl /mvp_zeta_or hlb hz. reflexivity.
Qed.

(** The lazy container test: the old one first. *)
Definition mvp_icontainer_z (kn : kername) (cmd0 : mutual_inductive_body) : bool :=
  if mvp_icontainer (mvp_npr_full cmd0) then true
  else mvp_icontainer (mvp_npr_full (mvp_zeta_or kn cmd0)).

Lemma mvp_icontainer_z_of kn cmd0 : mvp_icontainer (mvp_npr_full cmd0) -> mvp_icontainer_z kn cmd0.
Proof. rw /mvp_icontainer_z. now intros ->. Qed.

(** The deciders [zt_recarg_okb] / [zt_block_recarg_okb] moved to
    NestedMvpZeta.v in run 196 ([mvp_container] reads them). *)
