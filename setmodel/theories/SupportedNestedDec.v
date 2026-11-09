(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.SetModel Require Import ConsistencySpec SupportedDec SupportedNestedSpec.

(** * Deciding [only_supported_nested]

    Boolean versions of [nested_supported] and [only_supported_nested],
    with reflection lemmas. *)

Definition nested_telb (Σ : global_declarations) (kn : kername) (Δ : context) : bool :=
  forallb (fun d => option_default (no_ind_occ kn) d.(decl_body) true &&
    match d.(decl_body) with
    | None => no_ind_occ kn d.(decl_type) || prod_ind_shape kn d.(decl_type) ||
              nested_occ Σ kn d.(decl_type)
    | Some _ => true
    end) Δ.

Lemma nested_telb_spec Σ kn Δ : nested_telb Σ kn Δ <-> nested_tel Σ kn Δ.
Proof.
  apply forallb_Forall_iff. intros d. rw andb_and.
  destruct (decl_body d); cbn; split; intros [h1 h2]; split; try easy.
Qed.

Definition nested_supportedb (Σ : global_declarations) (kn : kername)
    (mdecl : mutual_inductive_body) : bool :=
  rel_blockb kn mdecl &&
  forallb (fun d => no_ind_occ kn d.(decl_type) && option_default (no_ind_occ kn) d.(decl_body) true)
    mdecl.(ind_params) &&
  forallb (fun idecl => forallb (fun cdecl => nested_telb Σ kn cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies) &&
  nested_annotations_faithful mdecl && nested_rigid_sources Σ kn mdecl.

Lemma nested_supportedb_spec Σ kn mdecl :
  nested_supportedb Σ kn mdecl <-> nested_supported Σ kn mdecl.
Proof.
  unfold nested_supportedb, nested_supported. rw !andb_and rel_blockb_spec.
  rw (forallb_Forall_iff (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)).
  { intros d. rw andb_and. reflexivity. }
  rw (forallb_Forall_iff (fun idecl => Forall (fun cdecl => nested_tel Σ kn cdecl.(cstr_args)) idecl.(ind_ctors))).
  { intros idecl. apply forallb_Forall_iff. intros cdecl. apply nested_telb_spec. }
  tauto.
Qed.

Lemma nested_supportedP Σ kn mdecl :
  reflect (nested_supported Σ kn mdecl) (nested_supportedb Σ kn mdecl).
Proof. apply iff_reflect. symmetry. apply nested_supportedb_spec. Qed.

Definition supported_nested_declb (Σ : global_declarations) (kn : kername)
    (mdecl : mutual_inductive_body) : bool :=
  (supported_declb kn mdecl && plain_declb kn mdecl) || nested_supportedb Σ kn mdecl.

Lemma supported_nested_declb_spec Σ kn mdecl :
  supported_nested_declb Σ kn mdecl <-> supported_nested_decl Σ kn mdecl.
Proof.
  unfold supported_nested_declb, supported_nested_decl.
  pose proof (supported_declb_spec kn mdecl) as e1. pose proof (plain_declb_spec kn mdecl) as e2.
  pose proof (nested_supportedb_spec Σ kn mdecl) as e3.
  destruct supported_declb, plain_declb, nested_supportedb; cbn in *; unfold is_true in *.
  all: intuition (try discriminate).
Qed.

Fixpoint only_supported_nested_declsb (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | d :: rest =>
    match d.2 with
    | InductiveDecl mdecl => supported_nested_declb rest d.1 mdecl
    | ConstantDecl _ => true
    end && only_supported_nested_declsb rest
  end.

Definition only_supported_nestedb (Σ : global_env) : bool :=
  only_supported_nested_declsb Σ.(declarations).

Lemma only_supported_nested_declsb_spec decls :
  only_supported_nested_declsb decls <-> only_supported_nested_decls decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; [easy| |].
  - rw IH. tauto.
  - rw andb_and IH supported_nested_declb_spec. reflexivity.
Qed.

Lemma only_supported_nestedb_spec Σ : only_supported_nestedb Σ <-> only_supported_nested Σ.
Proof. apply only_supported_nested_declsb_spec. Qed.

Lemma only_supported_nestedP Σ : reflect (only_supported_nested Σ) (only_supported_nestedb Σ).
Proof. apply iff_reflect. symmetry. apply only_supported_nestedb_spec. Qed.
