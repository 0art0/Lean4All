(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelBlockLfp.

(** * A rose-tree block, nested through a container, in the parallel records
    (run 242, T4; opt-in, [_RocqTests.in])

    The constructor [node : A -> list (rose A) -> rose A] of a block [rose],
    nested through a container [ind_list] of another kernel name, is
    positive in the nested sense ([postel_n]) without the nested-to-mutual
    encoding: its last field is accessible ([acc_nested1]) from the
    container's least-tuple invariant ([container_inv]) and the block's own
    structural occurrence ([acc_of_mpos]).  The plain-block side
    ([block_ok_n_of_plain]) is the identity on fields.  An [env_model] of an
    environment holding [rose] is not obtained here: [GM.env_model_cons]
    needs [GM.block_ok], whose [postel] field has no nested rule (see
    [design/R242-nested-block.md]). *)
Module ModelBlockNTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlockLfp.ModelBlockLfp Z C.
Import L.
Set Default Goal Selector "!".

Section Rose.
Context (n : nat) (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body)
  (idecl : one_inductive_body).
Context (hat : mdecl_at_i kn mdecl idecl (mkInd kn 0)) (hreal : ind_realargs idecl = 0).
Context (ind_list : inductive) (hl : inductive_mind ind_list <> kn) (ul : Instance.t).
Context (ci : forall v, container_inv n g0 ind_list ul v).

Definition rose_self : term := tInd (mkInd kn 0) (abstract_ind_instance mdecl) [].
Definition rose_field : term := tInd ind_list ul [rose_self].

Lemma rose_self_small bnd (hb : forall j, bnd j ∈ 𝕍 n) v γ X :
  AC.TSp n X -> opT g0 kn bnd v γ rose_self X ∈ 𝕍 n.
Proof.
  intros _. unfold opT, rose_self. cbn [interp gfam g_ind map].
  destruct (inductive_mind (mkInd kn 0) == kn) eqn:e; cbn [inductive_mind] in e.
  - apply (sub_in_univ n _ (bnd 0)); [|exact (hb 0)]. intros x hx. apply ZFincomp in hx. exact (fstS hx).
  - rw eqb_refl in e. discriminate.
Qed.

Lemma rose_field_apos bnd (hb : forall j, bnd j ∈ 𝕍 n) : apos n g0 kn bnd rose_field.
Proof.
  intros v γ. unfold rose_field.
  refine (acc_nested1 n g0 kn bnd ind_list ul v γ rose_self [] (ci v) hl _ (rose_self_small bnd hb v γ) All_nil).
  refine (acc_of_mpos n g0 kn bnd mdecl [] rose_self _ v γ).
  unfold rose_self. apply (mpos_concl _ _ _ [] _ idecl); [cbn; now rw hreal|constructor|exact hat].
Defined.

Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.

Definition rose_ctor_tel (s : sort) : list context_decl :=
  [vass (bn "A") (Sort.super s) (tSort s); vass (bn "x") s (tRel 0); vass (bn "ts") s rose_field].

Lemma rose_postel_n s :
  postel_n kn mdecl 0 n g0 (rose_ctor_tel s) rose_self.
Proof.
  apply ptn_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
  apply ptn_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
  apply ptn_nest; [reflexivity|exact rose_field_apos|].
  apply (ptn_nil _ _ _ _ _ (empty_ext empty_global_env) []).
  intros ind u args e. inversion e. constructor.
Qed.

End Rose.

(** A plain block's record is a nested-aware one at every level. *)
Definition plain_is_n {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gsh : GuardShape} n Σr g kn mdecl
  (bo : GM.block_ok Σr g kn mdecl) : block_ok_n n Σr g kn mdecl :=
  block_ok_n_of_plain n Σr g kn mdecl bo.

End ModelBlockNTests.
