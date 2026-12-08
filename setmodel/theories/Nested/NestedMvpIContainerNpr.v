(** * Run 159 (C1): containers with non-uniform data parameters

    [mvp_npr_full cmd] is [cmd] with every parameter declared recursively
    uniform ([ind_npars_rec := ind_npars]), so
    [mvp_icontainer (mvp_npr_full cmd)] is [mvp_icontainer cmd] without its
    uniformity conjunct.  No proof reads that conjunct: a non-uniform
    argument of a key is a capture of its born copies (run 92,
    [NestedMvpBornNu]), and a recursive occurrence of the container at
    another non-uniform argument is the same key at another capture.  The
    old fact is the special case [mvp_icontainer_npr_full]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMvpIContainer.
From Stdlib Require Import ssreflect ssrbool.

Import PCUICEnvironment.

Definition mvp_npr_full (cmd : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := cmd.(ind_finite); ind_npars := cmd.(ind_npars); ind_npars_rec := cmd.(ind_npars);
     ind_params := cmd.(ind_params); ind_bodies := cmd.(ind_bodies);
     ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}.

Lemma mvp_icontainer_npr_full cmd : mvp_icontainer cmd -> mvp_icontainer (mvp_npr_full cmd).
Proof. rw /mvp_icontainer /= => /andP [/andP [/andP [_ ->] ->] ->]. by rw Nat.eqb_refl. Qed.

