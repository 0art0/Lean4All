(* Distributed under the terms of the MIT license. *)
(** One-step simulation between related closures.

   If the left closure, applied to a spine of related arguments, takes a
   weak-head step, the right one reduces to a closure related to the reduct
   ([COMPLETENESS_PLAN.md], section 3.2). The statement measures nothing. It
   is proved by induction on the closure of the HEAD: when the head is an
   instance of a neutral source, the variable at the head of the source is
   looked up in the substitution and the arguments of the source join the
   spine, so the left term does not change and the entry closure, a
   sub-derivation, takes over. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalSound PCUICNormalClosure PCUICNormalEta.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section NeutralInversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The shape of a neutral is read off its normal form. *)
Lemma neutral_nfRel_inv {j} (h : normal_derivation Σ j) :
  forall Γ t i A s, j = nj_neutral Γ t (nfRel i) A s -> t = tRel i.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  - match goal with e : nfRel _ = nfRel _ |- _ => now injection e as -> end.
  - eauto.
Qed.

Lemma neutral_nfApp_inv {j} (h : normal_derivation Σ j) :
  forall Γ t nf nA nB nc T s, j = nj_neutral Γ t (nfApp nf nA nB nc) T s ->
  ∑ f a na A B S s1 s2,
    (t = tApp f a) ×
    normal_derivation Σ (nj_neutral Γ f nf (tProd na A B) S) ×
    normal_derivation Σ (nj_type Γ A nA s1) ×
    normal_derivation Σ (nj_type (Γ ,, vass na A) B nB s2) ×
    normal_derivation Σ (nj_normal Γ a nc A nA s1).
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  - match goal with e : nfApp _ _ _ _ = nfApp _ _ _ _ |- _ => injection e as -> -> -> -> end.
    eexists _, _, _, _, _, _, _, _. split; [reflexivity|]. repeat split; eassumption.
  - eauto.
Qed.

End NeutralInversion.

Section Sim.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Instances of arguments with equal normal forms are related closures:
    as sources if they are relevant, as proofs otherwise. *)
Lemma clos_rel_of_normal {Δ Δ' Ξ Ξ' σ σ' a a' n n' A A' nA nA' s s'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  deep_normal Σ Ξ a n A nA s -> deep_normal Σ Ξ' a' n' A' nA' s' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nA nA' = true ->
  clos_rel Σ Δ Δ' a.[σ] a'.[σ'].
Proof using wfΣ.
  intros w w' el hs hs' hr h h' e eA.
  assert (pr : forall Θ Θ0 τ b m B nB, wf_local Σ Θ -> Σ ;;; Θ ⊢ τ : Θ0 ->
    deep_normal Σ Θ0 b m B nB sProp -> proof_at Σ Θ b.[τ]).
  { intros Θ Θ0 τ b m B nB wΘ hτ hb.
    destruct (deep_normal_typing _ _ _ _ _ _ hb) as [hB hb'].
    exists B.[τ]. split; [exact (type_inst wΘ hτ hb')|exact (type_inst wΘ hτ hB)]. }
  destruct (Sort.is_prop s) eqn:p, (Sort.is_prop s') eqn:p'.
  - destruct s; try discriminate p. destruct s'; try discriminate p'.
    apply cr_proof; [exact (pr _ _ _ _ _ _ _ w hs h)|exact (pr _ _ _ _ _ _ _ w' hs' h')].
  - exfalso. destruct s; try discriminate p.
    pose proof (deep_normal_prop h) as ->. destruct n'; try discriminate e.
    pose proof (deep_normal_nfProof h') as ->. discriminate p'.
  - exfalso. destruct s'; try discriminate p'.
    pose proof (deep_normal_prop h') as ->. destruct n; try discriminate e.
    pose proof (deep_normal_nfProof h) as ->. discriminate p.
  - exact (cr_clos Σ Δ Δ' Ξ Ξ' a a' σ σ' el
      (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p' h h' e eA) hs hs' hr).
Qed.

(** The simulation statement for a head [F], against [F']: a weak-head step
    of [F] applied to any spine of related arguments is matched. [H] stands
    for what is known of the two terms, which head lookups do not change. *)
Definition sim_at (H : term -> term -> Type) (Δ Δ' : context) (F F' : term) : Type :=
  forall l l' T1, All2 (clos_rel Σ Δ Δ') l l' -> H (mkApps F l) (mkApps F' l') ->
    whred1 Σ Δ (mkApps F l) T1 ->
    ∑ T1', whred Σ Δ' (mkApps F' l') T1' × clos_rel Σ Δ Δ' T1 T1'.

(** The variable at the head of a neutral normal form of the function
    fragment. *)
Fixpoint nf_head_var (n : normal_form) : option nat :=
  match n with
  | nfRel i => Some i
  | nfApp f _ _ _ => nf_head_var f
  | _ => None
  end.

(** An instance of a neutral source whose head is a variable: the entry of
    that variable takes over, and the arguments of the source join the
    spine. Only the entry of the head variable is required to simulate. *)
Lemma sim_neutral (H : term -> term -> Type) {Δ Δ'} (w : wf_local Σ Δ) (w' : wf_local Σ Δ')
  {j} (h : normal_derivation Σ j) :
  forall Ξ g n G s, j = nj_neutral Ξ g n G s ->
  forall y, nf_head_var n = Some y ->
  forall Ξ' g' n' G' s', normal_derivation Σ (nj_neutral Ξ' g' n' G' s') ->
  normal_form_eqb Σ n n' = true ->
  forall σ σ', #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  sim_at H Δ Δ' (σ y) (σ' y) -> sim_at H Δ Δ' g.[σ] g'.[σ'].
Proof using wfΣ.
  induction h; intros Ξ0 g0 n0 G0 s0 ej; try discriminate ej; noconf ej;
    intros y ey Ξ' g' n' G' s' h' eqn σ σ' el hs hs' hr hy; try discriminate ey.
  - (* variable *)
    cbn in ey. noconf ey. destruct n'; try discriminate eqn. cbn in eqn.
    apply eqb_eq in eqn. subst.
    rw (neutral_nfRel_inv h' _ _ _ _ _ eq_refl). exact hy.
  - (* application *)
    cbn in ey. destruct n'; try discriminate eqn. cbn [normal_form_eqb] in eqn.
    move/andP: eqn => [/andP [/andP [ef eA] eB] ea].
    destruct (neutral_nfApp_inv h' _ _ _ _ _ _ _ _ eq_refl)
      as (f' & a' & na0 & A' & B' & S' & s1' & s2' & -> & hf' & hA' & hB' & ha').
    pose proof (IHh2 _ _ _ _ _ eq_refl y ey _ _ _ _ _ hf' ef σ σ' el hs hs' hr hy) as IHf.
    intros l l' T1 hl hH hw. cbn.
    apply (IHf (a.[σ] :: l) (a'.[σ'] :: l') T1); [|exact hH|exact hw].
    constructor; [|exact hl].
    exact (clos_rel_of_normal w w' el hs hs' hr h5 ha' ea eA).
  - (* retyping *)
    exact (IHh1 _ _ _ _ _ eq_refl y ey _ _ _ _ _ h' eqn σ σ' el hs hs' hr hy).
Qed.

End Sim.
