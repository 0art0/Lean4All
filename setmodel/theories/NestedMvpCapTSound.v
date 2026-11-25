(** * Run 124 (T1, L2a): the two instances of the capture-sort test

    The typing chain of the copies is generic in the per-binder capture-sort
    test [cso] ([NestedMvpCapT.v], Section CopyT of [NestedMvpCtorTyping.v],
    [NestedMvpBornBody.v]).  The only property of the test that the body
    checks read is [mvp_cso_sound]: an accepted capture is smaller than the
    sort of the body.  This file gives

    - the syntactic test [mvp_cap_sort_okb] (the gate's) as an instance,
      unconditionally ([mvp_cap_sort_okb_smaller], NestedMvpTarget.v);
    - the oracle test [mvp_cap_sort_okb_u] (the emitted born block's,
      NestedMvpBornIxW.v) as an instance under [mvp_up_sound];
    - the oracle definitions [mvp_cap_sorts_okb_u], [mvp_cap_sort_u],
      [mvp_copy_sort_sh_u] as the generic ones at [mvp_cap_sort_okb_u]
      (conversions). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpShare NestedMvpTarget NestedMvpBornIxW NestedMvpCapT.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** The soundness of a capture-sort test for the universe constraints [φ]. *)
Class mvp_cso_sound {cf : checker_flags} (φ : UnivConstraintSet.t) (cso : sort -> nested_binder -> bool) : Prop :=
  mvp_cso_sound_prf : forall s nb, Sort.is_propositional s = false -> cso s nb ->
    constructor_arg_smaller φ nb.(nb_sort) s.

#[export] Instance mvp_cso_sound_syn {cf : checker_flags} φ : mvp_cso_sound φ mvp_cap_sort_okb.
Proof. intros s nb. exact (mvp_cap_sort_okb_smaller φ s nb). Qed.

#[export] Instance mvp_cso_sound_u {cf : checker_flags} {orc : mvp_orc} φ {hup : mvp_up_sound φ} :
  mvp_cso_sound φ mvp_cap_sort_okb_u.
Proof. intros s nb. exact (mvp_cap_sort_okb_u_smaller φ s nb). Qed.

(** The capture sort of the generic chain, at a sound test, on a body sort:
    the identity when the test accepts all captures. *)
Lemma mvp_cso_sound_caps {cf : checker_flags} φ cso {hc : mvp_cso_sound φ cso} caps ui cmd bc :
  mvp_cap_sorts_okb_t cso caps ui cmd -> In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort)@[ui] = false ->
  forall nb, In nb caps -> constructor_arg_smaller φ nb.(nb_sort) bc.(ind_sort)@[ui].
Proof.
  rewrite /mvp_cap_sorts_okb_t. move/forallb_forall => h hb hs nb hnb.
  apply hc; [exact hs|]. exact (proj1 (forallb_forall _ _) (h bc hb) nb hnb).
Qed.

(** The oracle definitions are the generic ones at the oracle test. *)
Section OracleInstance.
Context {orc : mvp_orc}.
Lemma mvp_cap_sorts_okb_u_t caps ui cmd : mvp_cap_sorts_okb_u caps ui cmd = mvp_cap_sorts_okb_t mvp_cap_sort_okb_u caps ui cmd.
Proof. reflexivity. Qed.
Lemma mvp_cap_sort_u_t caps ui cmd s : mvp_cap_sort_u caps ui cmd s = mvp_cap_sort_t mvp_cap_sort_okb_u caps ui cmd s.
Proof. reflexivity. Qed.
Lemma mvp_copy_sort_sh_u_t {hxf : mvp_hxf} target C cmd k kc q d :
  mvp_copy_sort_sh_u target C cmd k kc q d = mvp_copy_sort_sh_t mvp_cap_sort_okb_u target C cmd k kc q d.
Proof. reflexivity. Qed.
Lemma mvp_copy_sorts_sh_u_t {hxf : mvp_hxf} target C cmd k kc q T :
  mvp_copy_sorts_sh_u target C cmd k kc q T = mvp_copy_sorts_sh_t mvp_cap_sort_okb_u target C cmd k kc q T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.
End OracleInstance.
