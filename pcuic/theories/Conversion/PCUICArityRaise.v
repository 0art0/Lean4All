(* Distributed under the terms of the MIT license. *)
(** * Raising the final sort of an arity (TO_REVIEW note 45b, ruling (c))

    The Template inference computes principal types of erasures, which lie
    below the PCUIC types of a term by lifts: a lift [tUp a b T] erases to
    [T], so its inferred type is the sort [a] of [T] while the term has type
    [tSort b], and a lift under lambdas raises only the final sort of the
    arity.  [Raise Γ X A] relates such types: up to [Chain] they are the same
    telescope of domains, ending either in the same type or in sorts
    [a <= b] (so of the same relevance).

    Ruling (c) compares two terms at the arity of the inferred type of the
    left one, with its final sort replaced by the supremum of the two final
    sorts.  That needs elaborations (terms with the same erasure) typed at
    every arity between the inferred type and the given type.  This file
    starts that development with the relation and the case of an empty
    telescope, where the elaboration is a lift. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICAnnotatedTypingUnique PCUICWfUniverses PCUICLiftSubst
  PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICSigmaCalculus.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICErasureSimulation
  PCUICNormalSound.

Set Default Goal Selector "!".

Section Raise.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

(** [Raise Γ X A]: [A] is [X] with the final sort of its arity raised. *)
Inductive Raise (Γ : context) : term -> term -> Type :=
| raise_chain X A : Chain Σ Γ X A -> Raise Γ X A
| raise_sort X A a b :
    Chain Σ Γ X (tSort a) -> Chain Σ Γ (tSort b) A ->
    wf_sort Σ b -> leq_sort (global_ext_constraints Σ) a b -> Raise Γ X A
| raise_prod X A na sD sX D X' na' sD' sA D' A' :
    Chain Σ Γ X (tProd na sD sX D X') -> Chain Σ Γ D' D ->
    Chain Σ Γ (tProd na' sD' sA D' A') A ->
    Raise (Γ ,, vass na' sD' D') X' A' -> Raise Γ X A.

(** The domains of a raise are related by a chain only, so they may sit at
    different sorts: Template compares types up to lift erasure (note 43),
    and a variable of type [D'] has type [D] as well, since a chain retypes
    every term. *)
Lemma raise_refl Γ X : Raise Γ X X.
Proof. apply raise_chain, chain_nil. Qed.

(** Chains on either side are absorbed. *)
Lemma raise_chain_left {Γ Y X A} : Chain Σ Γ Y X -> Raise Γ X A -> Raise Γ Y A.
Proof.
  intros ch r. destruct r as [X A c|X A a b c c' w l|X A na sD sX D X' na' sD' sA D' A' c cd c' r].
  - exact (raise_chain _ _ _ (chain_trans ch c)).
  - exact (raise_sort _ _ _ a b (chain_trans ch c) c' w l).
  - exact (raise_prod _ _ _ na sD sX D X' na' sD' sA D' A' (chain_trans ch c) cd c' r).
Qed.

Lemma raise_chain_right {Γ X A B} : Raise Γ X A -> Chain Σ Γ A B -> Raise Γ X B.
Proof.
  intros r ch. destruct r as [X A c|X A a b c c' w l|X A na sD sX D X' na' sD' sA D' A' c cd c' r].
  - exact (raise_chain _ _ _ (chain_trans c ch)).
  - exact (raise_sort _ _ _ a b c (chain_trans c' ch) w l).
  - exact (raise_prod _ _ _ na sD sX D X' na' sD' sA D' A' c cd (chain_trans c' ch) r).
Qed.

(** A raised sort keeps its relevance. *)
Lemma raise_sort_relevance {a b rel} :
  leq_sort (global_ext_constraints Σ) a b ->
  relevance_of_sort a = rel -> relevance_of_sort b = rel.
Proof. intros l e. exact (leq_relevance l e). Qed.
End Raise.

(** [eta_up t0 t]: the elaboration [t] of [t0] has the same erasure as
    [t0] after eta expansions.  This is the one relation by which the
    checker's elaborations (TO_REVIEW note 46) are read back: an expansion
    abstracts over the domain and applies the weakened term to the bound
    variable; a lift is erased, so lifts are invisible to it. *)
Inductive eta_up : term -> term -> Type :=
| eta_up_same t t' : erase_annotations t' = erase_annotations t -> eta_up t t'
| eta_up_expand t na sA sB A B na' s1 s2 D C b :
    eta_up (tApp na sA sB A B (lift0 1 t) (tRel 0)) b ->
    eta_up t (tLambda na' s1 s2 D C b).

Lemma eta_up_refl t : eta_up t t.
Proof. now apply eta_up_same. Qed.

Lemma rel0_lift_subst (M : term) : (lift 1 1 M) {0 := tRel 0} = M.
Proof.
  unfold subst1. change 1 with (Datatypes.S 0) at 2.
  rewrite (subst_reli_lift_id 0 0 M (le_n 0)). apply lift0_id.
Qed.

Section Elaboration.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** The empty telescope: a code below [tSort c] is lifted to [tSort c]; the
    lift is erased, so the elaboration has the same erasure. *)
Lemma sort_elaboration {Γ t0 X a c} :
  typing Σ Γ t0 X -> Chain Σ Γ X (tSort a) ->
  wf_sort Σ c -> leq_sort (global_ext_constraints Σ) a c ->
  ∑ t', (erase_annotations t' = erase_annotations t0) × typing Σ Γ t' (tSort c).
Proof.
  intros typed ch w l.
  exists (tUp a c t0). split; [reflexivity|].
  apply type_Up; [exact (chain_retype wfΣ ch typed)|exact w|exact l].
Qed.

(** The target of a chain is a type when its source is (as
    [chain_target_sorted], without that file's injectivity context). *)
Lemma chain_target_sorted_any {Γ A B} (ch : Chain Σ Γ A B) :
  forall s, typing Σ Γ A (tSort s) -> ∑ s', typing Σ Γ B (tSort s').
Proof.
  induction ch as [A|A X B [r st] ch IH|A s0 s1 B h w l ch IH|A s0 s1 B h w l ch IH];
    intros s hA.
  - exists s. exact hA.
  - exact (IH r (cumul_typing wfΣ _ _ _ _ _ st).2).
  - exact (IH s1 (type_Up _ _ _ _ _ h w l)).
  - exact (IH s0 h).
Qed.

(** A term at a product type applied to the bound variable of a binder
    whose type is chain related to the domain: the body of its eta
    expansion. *)
Lemma eta_body_typing {Γ t0 na sD sX D X' na' sD' D'} :
  typing Σ Γ t0 (tProd na sD sX D X') -> Chain Σ Γ D' D ->
  lift_typing typing Σ Γ (j_vass_s na' D' sD') ->
  ∑ sA sB A B, typing Σ (Γ ,, vass na' sD' D') (tApp na sA sB A B (lift0 1 t0) (tRel 0)) X'.
Proof.
  intros ht cd hD'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [sp hp].
  pose proof (typing_wf_local ht) as hwΓ.
  assert (hw : wf_local Σ (Γ ,, vass na' sD' D')) by (constructor; assumption).
  pose proof (weakening Σ Γ [vass na' sD' D'] _ _ wfΣ hw ht) as ht1.
  pose proof (weakening Σ Γ [vass na' sD' D'] _ _ wfΣ hw hp) as hp1.
  cbn in ht1, hp1. destruct (inversion_tProd hp1) as [hD1 hX1].
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na' sD' D']) hw cd) as cd1. cbn in cd1.
  pose proof (chain_retype wfΣ cd1 (type_Rel Σ _ 0 (vass na' sD' D') hw eq_refl)) as hv.
  exists sD, sX, (lift0 1 D), (lift 1 1 X').
  pose proof (type_App _ _ _ _ _ _ _ _ _ hD1 hX1 ht1 hv) as h.
  rewrite rel0_lift_subst in h. exact h.
Qed.

(** Every raise of the type of a term has an elaboration: a lift at a final
    sort, an eta expansion at each product of the raised telescope. *)
Theorem raise_elaboration {Γ X A} : Raise Σ Γ X A ->
  forall t0 s, typing Σ Γ t0 X -> typing Σ Γ A (tSort s) ->
  ∑ t', eta_up t0 t' × typing Σ Γ t' A.
Proof.
  induction 1 as [Γ X A ch|Γ X A a b ch ch' w l|Γ X A na sD sX D X' na' sD' sA D' A' ch cd ch' r IH];
    intros t0 s ht hA.
  - exists t0. split; [apply eta_up_refl|exact (chain_retype wfΣ ch ht)].
  - destruct (sort_elaboration ht ch w l) as [t' [e h]].
    exists t'. split; [now apply eta_up_same|exact (chain_retype wfΣ ch' h)].
  - pose proof (chain_retype wfΣ ch ht) as hp.
    destruct (chain_target_sorted_any (chain_sym ch') _ hA) as [sP hP].
    destruct (inversion_tProd hP) as [hD hA'].
    destruct (eta_body_typing hp cd hD) as (sA0 & sB0 & A0 & B0 & hb).
    destruct (IH _ _ hb hA') as [b [eb hb']].
    exists (tLambda na' sD' sA D' A' b). split.
    + exact (eta_up_expand _ _ _ _ _ _ _ _ _ _ _ _ eb).
    + exact (chain_retype wfΣ ch' (type_Lambda _ _ _ _ _ _ _ _ hD hA' hb')).
Qed.
End Elaboration.
