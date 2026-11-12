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
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICAnnotatedTypingUnique PCUICWfUniverses PCUICLiftSubst
  PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICSigmaCalculus PCUICSubstitution PCUICSubslet.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICErasureSimulation PCUICDeepNormal PCUICNormalForms PCUICNormalInjectivity PCUICNormalComplete PCUICNormalCertificate
  PCUICNormalSound.

Set Default Goal Selector "!".

(** The least common upper bound of two sorts of the same family. *)
Definition sort_join (b a : sort) : option sort :=
  match b, a with
  | sType u, sType v => Some (sType (Universe.sup u v))
  | sProp, sProp => Some sProp
  | sSProp, sSProp => Some sSProp
  | _, _ => None
  end.

Lemma leq_universe_sup_lub φ u u2 w : leq_universe φ u w -> leq_universe φ u2 w ->
  leq_universe φ (Universe.sup u u2) w.
Proof.
  unfold leq_universe, leq0_universe. intros H1 H2 val0 Hv.
  rewrite val_sup. specialize (H1 val0 Hv). specialize (H2 val0 Hv). lia.
Qed.

Lemma sort_join_lub φ a b c : leq_sort φ b c -> leq_sort φ a c ->
  ∑ j, (sort_join b a = Some j) × leq_sort φ b j × leq_sort φ a j × leq_sort φ j c.
Proof.
  destruct a, b, c; cbn; intros lb la; try contradiction.
  all: eexists; split; [reflexivity|]; repeat split.
  all: try reflexivity.
  all: first [apply leq_universe_sup_l|apply leq_universe_sup_r|now apply leq_universe_sup_lub].
Qed.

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
  - exact (IH r (conv_typing wfΣ _  _ _ _ st).2).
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
(** Substitution: chains and raises are stable under a well-typed
    substitution in the middle of the context.  No separate well-formedness
    hypothesis is needed: every step carries a typing derivation. *)
Lemma chain_substitution {Γ Γ' Δ s X Y} :
  subslet Σ Γ s Γ' ->
  Chain Σ (Γ ,,, Γ' ,,, Δ) X Y ->
  Chain Σ (Γ ,,, subst_context s 0 Δ) (subst s #|Δ| X) (subst s #|Δ| Y).
Proof.
  intros hs ch. remember (Γ ,,, Γ' ,,, Δ) as G eqn:eG.
  induction ch as [X|X Y Z [r st] ch IH|X r r' Z h w l ch IH|X r r' Z h w l ch IH];
    subst G.
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists r.
    exact (substitution_convSpec0 (s := s) hs
      (typing_wf_local (conv_typing wfΣ _  _ _ _ st).1) st).
  - pose proof (substitution_prop hs
      (substitution_wf_local hs (typing_wf_local h)) h) as h'. cbn in h'.
    pose proof IH as IH'. cbn in IH'. exact (chain_raise h' w l IH').
  - pose proof (substitution_prop hs
      (substitution_wf_local hs (typing_wf_local h)) h) as h'. cbn in h'.
    cbn. exact (chain_lower h' w l IH).
Qed.

Lemma raise_substitution {Γ Γ' Δ s X A} :
  subslet Σ Γ s Γ' ->
  Raise Σ (Γ ,,, Γ' ,,, Δ) X A ->
  Raise Σ (Γ ,,, subst_context s 0 Δ) (subst s #|Δ| X) (subst s #|Δ| A).
Proof.
  intros hs r. remember (Γ ,,, Γ' ,,, Δ) as G eqn:eG. revert Δ eG.
  induction r as [G X A c|G X A a b c c' w l|G X A na sD sX D X' na' sD' sA D' A' c cd c' r IH];
    intros Δ eG; subst G.
  - exact (raise_chain _ _ _ _ (chain_substitution hs c)).
  - pose proof (chain_substitution hs c) as c1. pose proof (chain_substitution hs c') as c2.
    cbn in c1, c2. exact (raise_sort _ _ _ _ a b c1 c2 w l).
  - pose proof (chain_substitution hs c) as c1. pose proof (chain_substitution hs cd) as c2.
    pose proof (chain_substitution hs c') as c3. cbn in c1, c3.
    pose proof (IH (Δ ,, vass na' sD' D') eq_refl) as r'.
    change (Δ ,, vass na' sD' D') with (vass na' sD' D' :: Δ) in r'.
    rewrite subst_context_snoc in r'. cbn [length subst_decl map_decl decl_type vass] in r'.
    rewrite Nat.add_0_r in r'.
    exact (raise_prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 c3 r').
Qed.

Lemma raise_substitution0 {Γ na sA A a X B} :
  typing Σ Γ a A ->
  Raise Σ (Γ ,, vass na sA A) X B ->
  Raise Σ Γ (X {0 := a}) (B {0 := a}).
Proof.
  intros ha r.
  exact (raise_substitution (Γ' := [vass na sA A]) (Δ := []) (s := [a])
    (subslet_ass_tip ha) r).
Qed.

(** Raises weaken. *)
Lemma raise_weakening {Γ Γ' Γ'' X A} :
  wf_local Σ (Γ ,,, Γ'') ->
  Raise Σ (Γ ,,, Γ') X A ->
  Raise Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ')
    (lift #|Γ''| #|Γ'| X) (lift #|Γ''| #|Γ'| A).
Proof.
  intros hw r. remember (Γ ,,, Γ') as G eqn:eG. revert Γ' eG.
  induction r as [G X A c|G X A a b c c' w l|G X A na sD sX D X' na' sD' sA D' A' c cd c' r IH];
    intros Γ' ->.
  - apply raise_chain. exact (chain_weakening wfΣ hw c).
  - exact (raise_sort _ _ _ _ a b (chain_weakening wfΣ hw c) (chain_weakening wfΣ hw c') w l).
  - eapply raise_prod;
      [exact (chain_weakening wfΣ hw c)|exact (chain_weakening wfΣ hw cd)
      |exact (chain_weakening wfΣ hw c')|].
    specialize (IH (Γ' ,, vass na' sD' D') eq_refl).
    rewrite lift_context_snoc in IH. cbn in IH. rewrite Nat.add_0_r in IH. exact IH.
Qed.

Lemma raise_weakening_vass {Γ na sD D X A} :
  wf_local Σ (Γ ,, vass na sD D) ->
  Raise Σ Γ X A -> Raise Σ (Γ ,, vass na sD D) (lift0 1 X) (lift0 1 A).
Proof.
  intros hw r. exact (raise_weakening (Γ' := []) (Γ'' := [vass na sD D]) hw r).
Qed.
End Elaboration.

(** Inversions of [Raise] at a sort and at a product, through the
    constructor agreement of chains between weak head normal forms
    ([chain_lagree], Property 1). *)
Section RaiseInversion.
Import TypingCertificates.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Lemma chain_sorts {Γ a b} : wf_local Σ Γ -> wf_sort Σ a ->
  Chain Σ Γ (tSort a) (tSort b) -> eq_sort Σ  a b.
Proof.
  intros wΓ wa ch.
  pose proof (chain_lagree wfΣ hNorm hInj (type_Sort Σ Γ a wΓ wa)
    ltac:(apply dn_whnf_sort) ltac:(apply dn_whnf_sort) ch) as la.
  depelim la; try (cbn in *; discriminate). cbn [lift_core] in *.
  destruct (whnf_conv_sort wfΣ hInj ltac:(apply dn_whnf_sort) c) as [sx [ex cmp]].
  injection ex as ->. exact cmp.
Qed.

Lemma chain_prod_sort_absurd {Γ na sD sA D A s} : wf_local Σ Γ -> wf_sort Σ s ->
  Chain Σ Γ (tProd na sD sA D A) (tSort s) -> False.
Proof.
  intros wΓ ws ch.
  pose proof (chain_lagree wfΣ hNorm hInj (type_Sort Σ Γ s wΓ ws)
    ltac:(apply dn_whnf_sort) ltac:(apply dn_whnf_prod) (chain_sym ch)) as la.
  depelim la; cbn in *; discriminate.
Qed.

(** A raise into a sort starts from a lower sort. *)
Lemma raise_to_sort {Γ X s} : wf_local Σ Γ -> wf_sort Σ s ->
  Raise Σ Γ X (tSort s) ->
  ∑ a, Chain Σ Γ X (tSort a) × leq_sort (global_ext_constraints Σ) a s.
Proof.
  intros wΓ ws r. remember (tSort s) as S eqn:eS.
  destruct r as [X A c|X A a b c c' w l|X A na sD sX D X' na' sD' sA D' A' c cd c' r];
    subst A.
  - exists s. split; [exact c|reflexivity].
  - exists a. split; [exact c|].
    pose proof (chain_sorts wΓ w c') as e.
    etransitivity; [exact l|]. now apply eq_leq_sort.
  - exfalso. exact (chain_prod_sort_absurd wΓ ws c').
Qed.

(** A raise into a sort extends to any larger sort. *)
Lemma raise_up {Γ X s s' T} : wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) s s' -> Chain Σ Γ (tSort s') T ->
  Raise Σ Γ X (tSort s) -> Raise Σ Γ X T.
Proof.
  intros wΓ ws ws' l ch r.
  destruct (raise_to_sort wΓ ws r) as [a [c la]].
  exact (raise_sort _ _ _ _ a s' c ch ws' ltac:(etransitivity; [exact la|exact l])).
Qed.

(** A raise out of a sort ends at a larger sort. *)
Lemma raise_from_sort {Γ a A} : wf_local Σ Γ -> wf_sort Σ a ->
  Raise Σ Γ (tSort a) A ->
  ∑ c, Chain Σ Γ (tSort c) A × wf_sort Σ c × leq_sort (global_ext_constraints Σ) a c.
Proof.
  intros wΓ wa r. remember (tSort a) as S eqn:eS.
  destruct r as [X A c|X A a0 b c c' w l|X A na sD sX D X' na' sD' sA D' A' c cd c' r];
    subst X.
  - exists a. split; [exact c|split; [exact wa|reflexivity]].
  - exists b. split; [exact c'|split; [exact w|]].
    pose proof (chain_sorts wΓ wa c) as e.
    etransitivity; [|exact l]. now apply eq_leq_sort.
  - exfalso. exact (chain_prod_sort_absurd wΓ wa (chain_sym c)).
Qed.

(** A raise between products: the domains are related by a chain, and the
    codomains by a raise at every argument. *)
Lemma raise_prod_inv {Γ na sD sX D X na' sD' sA D' A s s'} :
  typing Σ Γ (tProd na sD sX D X) (tSort s) ->
  typing Σ Γ (tProd na' sD' sA D' A) (tSort s') ->
  Raise Σ Γ (tProd na sD sX D X) (tProd na' sD' sA D' A) ->
  Chain Σ Γ D' D ×
  (forall a, typing Σ Γ a D' -> Raise Σ Γ (X {0 := a}) (A {0 := a})).
Proof.
  intros h h' r.
  remember (tProd na sD sX D X) as P0 eqn:eP. remember (tProd na' sD' sA D' A) as Q0 eqn:eQ.
  destruct r as [P Q c|P Q a b c c' w l|P Q nb sE sY E Y nb' sE' sB E' B c cd c' r];
    subst P Q.
  - pose proof (chain_lagree wfΣ hNorm hInj h
      ltac:(apply dn_whnf_prod) ltac:(apply dn_whnf_prod) c) as la.
    depelim la; [|cbn in *; discriminate..]. split; [exact (chain_sym c0)|].
    intros a ha. apply raise_chain. apply c1. exact (chain_retype wfΣ (chain_sym c0) ha).
  - exfalso. exact (chain_prod_sort_absurd (typing_wf_local h) w (chain_sym c')).
  - pose proof (chain_lagree wfΣ hNorm hInj h
      ltac:(apply dn_whnf_prod) ltac:(apply dn_whnf_prod) c) as la1.
    depelim la1; [|cbn in *; discriminate..].
    destruct (chain_target_sorted_any wfΣ (chain_sym c') s' h') as [s1 h1].
    pose proof (chain_lagree wfΣ hNorm hInj h1
      ltac:(apply dn_whnf_prod) ltac:(apply dn_whnf_prod) c') as la2.
    depelim la2; [|cbn in *; discriminate..].
    split; [exact (chain_trans (chain_sym c2) (chain_trans cd (chain_sym c0)))|].
    intros a ha.
    pose proof (chain_retype wfΣ (chain_sym c2) ha) as hE'.
    pose proof (chain_retype wfΣ cd hE') as hE.
    eapply raise_chain_left; [exact (c1 a (chain_retype wfΣ (chain_sym c0) hE))|].
    eapply raise_chain_right; [exact (raise_substitution0 wfΣ hE' r)|].
    exact (c3 a hE').
Qed.
(** The codomains of a raise between products are related under the left
    binder. *)
Lemma raise_prod_codomain {Γ na sD sX D X na' sD' sA D' A s s'} :
  typing Σ Γ (tProd na sD sX D X) (tSort s) ->
  typing Σ Γ (tProd na' sD' sA D' A) (tSort s') ->
  wf_local Σ (Γ ,, vass na sD D) ->
  Raise Σ Γ (tProd na sD sX D X) (tProd na' sD' sA D' A) ->
  Chain Σ Γ D' D × Raise Σ (Γ ,, vass na sD D) X A.
Proof.
  intros h h' hw r.
  pose proof (raise_weakening_vass wfΣ hw r) as rw. cbn [lift] in rw.
  pose proof (weakening Σ Γ [vass na sD D] _ _ wfΣ hw h) as hl.
  pose proof (weakening Σ Γ [vass na sD D] _ _ wfΣ hw h') as hl'.
  cbn [lift] in hl, hl'.
  destruct (raise_prod_inv (Γ := Γ ,, vass na sD D) hl hl' rw) as [dom cod].
  split; [exact (raise_prod_inv h h' r).1|].
  specialize (cod (tRel 0)). rewrite !rel0_lift_subst in cod. apply cod.
  exact (chain_retype wfΣ (chain_sym dom) (type_Rel Σ _ 0 (vass na sD D) hw eq_refl)).
Qed.
End RaiseInversion.

Section RaiseTargets.
Import TypingCertificates.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** A weak head normal type raised into a product is a product. *)
Lemma raise_prod_target {Γ H na sa sb A B s} :
  typing Σ Γ H (tSort s) -> whnf Σ Γ H ->
  Raise Σ Γ H (tProd na sa sb A B) ->
  ∑ na' sa' sb' A' B', H = tProd na' sa' sb' A' B'.
Proof.
  intros h hw r. remember (tProd na sa sb A B) as Q eqn:eQ.
  destruct r as [P Q c|P Q a b c c' w l|P Q nb sE sY E Y nb' sE' sB E' B' c cd c' r]; subst Q.
  - pose proof (chain_lagree wfΣ hNorm hInj h hw ltac:(apply dn_whnf_prod) c) as la.
    depelim la; [now repeat eexists|cbn in *; discriminate..].
  - exfalso. exact (chain_prod_sort_absurd wfΣ hNorm hInj (typing_wf_local h) w (chain_sym c')).
  - pose proof (chain_lagree wfΣ hNorm hInj h hw ltac:(apply dn_whnf_prod) c) as la.
    depelim la; [now repeat eexists|cbn in *; discriminate..].
Qed.

(** Two sorts raised into the same type are below a common sort. *)
Lemma raise_sorts_bound {Γ a b A} : wf_local Σ Γ -> wf_sort Σ a -> wf_sort Σ b ->
  Raise Σ Γ (tSort a) A -> Raise Σ Γ (tSort b) A ->
  ∑ c, Chain Σ Γ (tSort c) A × wf_sort Σ c ×
    leq_sort (global_ext_constraints Σ) a c × leq_sort (global_ext_constraints Σ) b c.
Proof.
  intros wΓ wa wb ra rb.
  destruct (raise_from_sort wfΣ hNorm hInj wΓ wa ra) as [c [ca [wc la]]].
  destruct (raise_from_sort wfΣ hNorm hInj wΓ wb rb) as [d [cb [wd lb]]].
  pose proof (chain_sorts wfΣ hNorm hInj wΓ wd (chain_trans cb (chain_sym ca))) as e.
  exists c. split; [exact ca|split; [exact wc|split; [exact la|]]].
  etransitivity; [exact lb|]. now apply eq_leq_sort.
Qed.

(** A weak head normal type raised from a product is a product. *)
Lemma raise_prod_source {Γ H na sa sb A B s s0} :
  typing Σ Γ (tProd na sa sb A B) (tSort s0) ->
  typing Σ Γ H (tSort s) -> whnf Σ Γ H ->
  Raise Σ Γ (tProd na sa sb A B) H ->
  ∑ na' sa' sb' A' B', H = tProd na' sa' sb' A' B'.
Proof.
  intros hp h hw r. remember (tProd na sa sb A B) as Q eqn:eQ.
  destruct r as [P Q c|P Q a b c c' w l|P Q nb sE sY E Y nb' sE' sB E' B' c cd c' r]; subst P.
  - pose proof (chain_lagree wfΣ hNorm hInj h hw ltac:(apply dn_whnf_prod) (chain_sym c)) as la.
    depelim la; [now repeat eexists|cbn in *; discriminate..].
  - exfalso. pose proof (chain_lagree wfΣ hNorm hInj hp ltac:(apply dn_whnf_prod)
      ltac:(apply dn_whnf_sort) c) as la.
    depelim la; cbn in *; discriminate.
  - pose proof (chain_lagree wfΣ hNorm hInj h hw ltac:(apply dn_whnf_prod) (chain_sym c')) as la.
    depelim la; [now repeat eexists|cbn in *; discriminate..].
Qed.

(** A raise into an inductive type is a chain. *)
Lemma raise_ind_chain {Γ X i u l s} :
  typing Σ Γ (tInd i u l) (tSort s) ->
  Raise Σ Γ X (tInd i u l) -> Chain Σ Γ X (tInd i u l).
Proof.
  intros h r. remember (tInd i u l) as Q eqn:eQ.
  destruct r as [P Q c|P Q a b c c' w l'|P Q nb sE sY E Y nb' sE' sB E' B' c cd c' r]; subst Q.
  - exact c.
  - exfalso.
    pose proof (chain_lagree wfΣ hNorm hInj (type_Sort Σ Γ b (typing_wf_local h) w)
      ltac:(apply dn_whnf_sort) ltac:(apply dn_whnf_ind) c') as la.
    depelim la; try (cbn in *; discriminate). cbn [lift_core] in *.
    destruct (whnf_conv_sort wfΣ hInj ltac:(apply dn_whnf_ind) c0) as [sx [ex _]].
    discriminate ex.
  - exfalso.
    destruct (chain_target_sorted_any wfΣ (chain_sym c') s h) as [s1 h1].
    exact (chain_prod_ind_absurd wfΣ hNorm hInj h1 c').
Qed.
End RaiseTargets.
