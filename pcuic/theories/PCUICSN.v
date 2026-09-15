(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import
  PCUICAst PCUICAstUtils PCUICTyping 
  PCUICReduction PCUICEquality.

From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect.

(** We assume normalization of the reduction.
    We state is as well-foundedness of the reduction.

    This is the assumption used by the legacy weak-head development.
    PCUICNormal.DeepNormalizationIn states the assumption for the new mutual
    reduction/deep-normalization presentation, which erases proof bodies.
    No implication between the two assumptions has been established.
*)

Section Cored.
  Context {cf : checker_flags}.

  (* red is the reflexive transitive closure of one-step reduction and thus
     can't be used as well order. We thus define the transitive closure,
     but we take the symmetric version.
   *)
  Inductive cored (Σ : global_env_ext) Γ: term -> term -> Prop :=
  | cored1 : forall u v, red1 Σ Γ u v -> cored Σ Γ v u
  | cored_trans : forall u v w, cored Σ Γ v u -> red1 Σ Γ v w -> cored Σ Γ w u.

  Derive Signature for cored.

End Cored.

Record normalizing_flags {cf : checker_flags} : Prop :=
  {  }.

Existing Class normalizing_flags.

Class NormalizationIn {cf : checker_flags} {no : normalizing_flags} (Σ : global_env_ext) :=
  normalization_in :
    forall Γ t,
      welltyped Σ Γ t ->
      Acc (cored Σ Γ) t.

Class Normalization {cf : checker_flags} {no : normalizing_flags} :=
  normalization : forall Σ, wf_ext Σ -> NormalizationIn Σ.
#[export] Hint Mode NormalizationIn - - + : typeclass_instances.
#[export] Typeclasses Opaque Normalization.
