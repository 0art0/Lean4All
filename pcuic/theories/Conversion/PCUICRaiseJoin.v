(* Distributed under the terms of the MIT license. *)
(** * Raises into a common type (step 2(ii) of TO_REVIEW note 46)
    Two types [X] and [Y] raised into the same type [A] have the same head
    class: both are sorts, both are products, or both are chained to [A].
    Raises are stable under a change of context that preserves typing, which
    lets a join recurse under the left domain while the target's codomain
    sits under its own. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICConversionBoundary PCUICAlphaAdmissible PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICChainCollapse PCUICArityRaise
  PCUICErasureNormalDeterminism.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Import TypingCertificates.

Section Transport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma chain_transport {Δ Γ} (tr : normal_ctx_transport Σ Δ Γ) Θ {X Y} :
  Chain Σ (Γ ,,, Θ) X Y -> Chain Σ (Δ ,,, Θ) X Y.
Proof.
  destruct tr as [_ [ht hc]].
  induction 1 as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - exact (chain_cons (s; hc _ _ _ _ st) IH).
  - exact (chain_raise (ht _ _ _ h) w l IH).
  - exact (chain_lower (ht _ _ _ h) w l IH).
Qed.

Lemma raise_transport {Δ Γ} (tr : normal_ctx_transport Σ Δ Γ) Θ {X A} :
  Raise Σ (Γ ,,, Θ) X A -> Raise Σ (Δ ,,, Θ) X A.
Proof.
  enough (H : forall Ξ X A, Raise Σ Ξ X A -> forall Θ, Ξ = Γ ,,, Θ -> Raise Σ (Δ ,,, Θ) X A)
    by (intro r; exact (H _ _ _ r Θ eq_refl)).
  clear X A Θ. intros Ξ X A r.
  induction r as [Ξ X A c|Ξ X A a b c c' w l|Ξ X A na sD sX D X' na' sD' sA D' A' c cd c' r IH];
    intros Θ ->.
  - apply raise_chain. exact (chain_transport tr Θ c).
  - exact (raise_sort _ _ _ _ a b (chain_transport tr Θ c) (chain_transport tr Θ c') w l).
  - exact (raise_prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chain_transport tr Θ c)
      (chain_transport tr Θ cd) (chain_transport tr Θ c') (IH (Θ ,, vass na' sD' D') eq_refl)).
Qed.

(** A raise moves to an assumption chained to the original one. *)
Lemma raise_move_vass {Γ na na' s s' D D' X A} :
  wf_local Σ (Γ ,, vass na s D) -> Chain Σ Γ D D' ->
  Raise Σ (Γ ,, vass na' s' D') X A -> Raise Σ (Γ ,, vass na s D) X A.
Proof.
  intros hw ch r.
  exact (raise_transport (normal_ctx_transport_vass_chain wfΣ hw ch) [] r).
Qed.

Lemma lift_core_chain {Γ H s} : typing Σ Γ H (tSort s) -> Chain Σ Γ H (lift_core H).
Proof.
  intros h. destruct H; cbn [lift_core]; try apply chain_nil.
  destruct (inversion_tUp h) as [hR [w l]].
  apply chain_sym. exact (chain_raise hR w l (chain_nil _ _ _)).
Qed.

Lemma lift_core_typing {Γ H s} : typing Σ Γ H (tSort s) ->
  ∑ s', typing Σ Γ (lift_core H) (tSort s').
Proof.
  intros h. destruct H; cbn [lift_core]; try (exists s; exact h).
  destruct (inversion_tUp h) as [hR _]. eexists; exact hR.
Qed.

(** The relevance recorded at a product binder is that of its domain's sort. *)
Lemma prod_binder_relevance {Γ na sD sB D B T} :
  typing Σ Γ (tProd na sD sB D B) T -> relevance_of_sort sD = na.(binder_relevance).
Proof.
  intro h. destruct (inversion_tProd h) as [[_ (s0 & _ & [[e hrel]])] _].
  cbn in e. subst s0. exact hrel.
Qed.

(** The reduction part of a deep type certificate. *)
Lemma deep_red_type_conv {Γ A A0 S} : deep_red_type Σ Γ A A0 S ->
  convSpec0 typing Σ Γ  A A0 (tSort S) × whnf Σ Γ A0.
Proof.
  intro cert. unfold deep_red_type in cert. depelim cert. split; assumption.
Qed.

Lemma strip_up_not_up {H} : not_up H -> strip_up H = H.
Proof. destruct H; cbn; tauto. Qed.

End Transport.

Definition head_class (t : term) : nat :=
  match t with tSort _ => 0 | tProd _ _ _ _ _ => 1 | _ => 2 end.

Section Heads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** Chained product domains carry the same relevance. *)
Lemma prod_chain_relevance {Γ na sD sB D B na' sD' sB' D' B' T T'} :
  typing Σ Γ (tProd na sD sB D B) T -> typing Σ Γ (tProd na' sD' sB' D' B') T' ->
  Chain Σ Γ D D' -> na.(binder_relevance) = na'.(binder_relevance).
Proof.
  intros h h' ch.
  rewrite -(prod_binder_relevance h) -(prod_binder_relevance h').
  exact (chain_sort_relevance wfΣ hNorm hInj ch (conv_boundary_vass_typ (inversion_tProd h).1)
    (conv_boundary_vass_typ (inversion_tProd h').1)).
Qed.
(** A weak head normal type without a lift at its root chained to a sort is
    a sort. *)
Lemma chain_to_sort_head {Γ H s a} :
  typing Σ Γ H (tSort s) -> whnf Σ Γ H -> not_up H -> Chain Σ Γ H (tSort a) ->
  head_class H = 0.
Proof.
  intros h hw nu ch.
  pose proof (chain_lagree wfΣ hNorm hInj h hw ltac:(apply dn_whnf_sort) ch) as la.
  depelim la.
  2:{ match goal with e : lift_core (tSort _) = tInd _ _ _ |- _ =>
        cbn [lift_core] in e; discriminate e end. }
  cbn [lift_core] in c. rewrite (not_up_core nu) in c.
  destruct (whnf_conv_sort wfΣ hInj hw (conv_Sym _ _ _  _ _ _ c)) as [sx [-> _]].
  reflexivity.
Qed.

(** A weak head normal type outside sorts and products raises only by a
    chain. *)
Lemma raise_core_chain {Γ H s A} :
  typing Σ Γ H (tSort s) -> whnf Σ Γ H -> not_up H -> head_class H = 2 ->
  Raise Σ Γ H A -> Chain Σ Γ H A.
Proof.
  intros h hw nu cls r.
  destruct r as [X A c|X A a b c c' w l|X A na sD sX D X' na' sD' sA D' A' c cd c' r].
  - exact c.
  - rewrite (chain_to_sort_head h hw nu c) in cls. discriminate.
  - destruct (raise_prod_target wfΣ hNorm hInj h hw (raise_chain _ _ _ _ c))
      as (? & ? & ? & ? & ? & ->).
    discriminate.
Qed.

(** A sort raises into a type chained from a sort. *)
Lemma raise_sort_head {Γ a A} : wf_local Σ Γ -> wf_sort Σ a ->
  Raise Σ Γ (tSort a) A -> ∑ c, Chain Σ Γ (tSort c) A.
Proof.
  intros wΓ wa r. destruct (raise_from_sort wfΣ hNorm hInj wΓ wa r) as [c [ch _]].
  exists c. exact ch.
Qed.

Lemma raise_heads_ordered {Γ HX HY A sX sY sA} :
  typing Σ Γ HX (tSort sX) -> whnf Σ Γ HX -> not_up HX ->
  typing Σ Γ HY (tSort sY) -> whnf Σ Γ HY -> not_up HY ->
  typing Σ Γ A (tSort sA) ->
  Raise Σ Γ HX A -> Raise Σ Γ HY A ->
  head_class HX < head_class HY -> False.
Proof.
  intros hX wX nX hY wY nY hA rX rY lt.
  assert (bound : head_class HY <= 2) by (destruct HY; cbn; lia).
  destruct HX; cbn [head_class] in lt; try lia.
  - destruct (raise_sort_head (typing_wf_local hX) (conv_boundary_Sort_wf hX) rX) as [c ch].
    destruct (chain_target_sorted_any wfΣ (chain_sym ch) _ hA) as [sc hc].
    assert (cases : head_class HY = 1 \/ head_class HY = 2) by lia.
    destruct cases as [c1|c2].
    + destruct HY; try discriminate c1.
      destruct (raise_prod_source wfΣ hNorm hInj hY hc ltac:(apply dn_whnf_sort)
        (raise_chain_right _ rY (chain_sym ch))) as (? & ? & ? & ? & ? & e).
      discriminate e.
    + pose proof (chain_to_sort_head hY wY nY
        (chain_trans (raise_core_chain hY wY nY c2 rY) (chain_sym ch))) as e.
      rewrite e in c2. discriminate.
  - assert (c2 : head_class HY = 2) by lia.
    destruct (raise_prod_source wfΣ hNorm hInj hX hY wY
      (raise_chain_right _ rX (chain_sym (raise_core_chain hY wY nY c2 rY))))
      as (? & ? & ? & ? & ? & e).
    subst HY. discriminate c2.
Qed.

(** Two heads raised into the same type have the same class. *)
Lemma raise_heads_class {Γ HX HY A sX sY sA} :
  typing Σ Γ HX (tSort sX) -> whnf Σ Γ HX -> not_up HX ->
  typing Σ Γ HY (tSort sY) -> whnf Σ Γ HY -> not_up HY ->
  typing Σ Γ A (tSort sA) ->
  Raise Σ Γ HX A -> Raise Σ Γ HY A -> head_class HX = head_class HY.
Proof.
  intros hX wX nX hY wY nY hA rX rY.
  destruct (Nat.lt_trichotomy (head_class HX) (head_class HY)) as [lt|[eq|gt]].
  - exfalso. exact (raise_heads_ordered hX wX nX hY wY nY hA rX rY lt).
  - exact eq.
  - exfalso. exact (raise_heads_ordered hY wY nY hX wX nX hA rY rX gt).
Qed.
Lemma sort_join_wf {a b j} : wf_sort Σ a -> wf_sort Σ b -> sort_join a b = Some j -> wf_sort Σ j.
Proof.
  destruct a, b; cbn; intros wa wb e; try discriminate; injection e as <-; auto.
  exact (wf_sort_sup (u := sType t) (u' := sType t0) wa wb).
Qed.

(** Two sorts raised into one type join below it. *)
Lemma raise_join_sorts {Γ a b A} : wf_local Σ Γ -> wf_sort Σ a -> wf_sort Σ b ->
  Raise Σ Γ (tSort a) A -> Raise Σ Γ (tSort b) A ->
  ∑ j, (sort_join a b = Some j) × wf_sort Σ j ×
    Raise Σ Γ (tSort a) (tSort j) × Raise Σ Γ (tSort b) (tSort j) × Raise Σ Γ (tSort j) A.
Proof.
  intros wΓ wa wb ra rb.
  destruct (raise_sorts_bound wfΣ hNorm hInj wΓ wa wb ra rb) as [c [ch [wc [la lb]]]].
  destruct (sort_join_lub _ b a c la lb) as [j [e [laj [lbj ljc]]]].
  pose proof (sort_join_wf wa wb e) as wj.
  exists j. split; [exact e|split; [exact wj|split; [|split]]].
  - exact (raise_sort Σ Γ _ _ a j (chain_nil _ _ _) (chain_nil _ _ _) wj laj).
  - exact (raise_sort Σ Γ _ _ b j (chain_nil _ _ _) (chain_nil _ _ _) wj lbj).
  - exact (raise_sort Σ Γ _ _ j c (chain_nil _ _ _) ch wc ljc).
Qed.

(** Two products raised into one product: their domains are related, and
    both codomains raise, under the left binder, into the target's
    codomain. *)
Lemma raise_join_prods {Γ na sD sX D X nb sE sY E Y nA sa sb DA BA s1 s2 s0} :
  typing Σ Γ (tProd na sD sX D X) (tSort s1) ->
  typing Σ Γ (tProd nb sE sY E Y) (tSort s2) ->
  typing Σ Γ (tProd nA sa sb DA BA) (tSort s0) ->
  Raise Σ Γ (tProd na sD sX D X) (tProd nA sa sb DA BA) ->
  Raise Σ Γ (tProd nb sE sY E Y) (tProd nA sa sb DA BA) ->
  Chain Σ Γ D E × (na.(binder_relevance) = nb.(binder_relevance)) × Chain Σ Γ DA D ×
  Raise Σ (Γ ,, vass na sD D) X BA × Raise Σ (Γ ,, vass na sD D) Y BA.
Proof.
  intros hX hY hA rX rY.
  pose proof (typing_wf_local (inversion_tProd hX).2) as wD.
  pose proof (typing_wf_local (inversion_tProd hY).2) as wE.
  destruct (raise_prod_codomain wfΣ hNorm hInj hX hA wD rX) as [cD rX'].
  destruct (raise_prod_codomain wfΣ hNorm hInj hY hA wE rY) as [cE rY'].
  pose proof (chain_trans (chain_sym cD) cE) as cDE.
  split; [exact cDE|split; [exact (prod_chain_relevance hX hY cDE)|split; [exact cD|split]]].
  - exact rX'.
  - exact (raise_move_vass wfΣ wD cDE rY').
Qed.

(** The product of a joined codomain is a join of the two products. *)
Lemma raise_join_prod_build {Γ X Y A na sD sX D X' nb sE sY E Y' nA sa sb DA BA P' sP s1 s0} :
  typing Σ Γ (tProd na sD sX D X') (tSort s1) ->
  typing Σ Γ (tProd nA sa sb DA BA) (tSort s0) ->
  Chain Σ Γ X (tProd na sD sX D X') -> Chain Σ Γ Y (tProd nb sE sY E Y') ->
  Chain Σ Γ (tProd nA sa sb DA BA) A ->
  Chain Σ Γ D E -> Chain Σ Γ DA D ->
  typing Σ (Γ ,, vass na sD D) P' (tSort sP) ->
  Raise Σ (Γ ,, vass na sD D) X' P' -> Raise Σ (Γ ,, vass na sD D) Y' P' ->
  Raise Σ (Γ ,, vass na sD D) P' BA ->
  typing Σ Γ (tProd na sD sP D P') (tSort (Sort.sort_of_product sD sP)) ×
  Raise Σ Γ X (tProd na sD sP D P') × Raise Σ Γ Y (tProd na sD sP D P') ×
  Raise Σ Γ (tProd na sD sP D P') A.
Proof.
  intros hX hA cX cY cA cDE cAD hP rX rY rP.
  pose proof (typing_wf_local (inversion_tProd hA).2) as wA.
  split; [exact (type_Prod Σ Γ na D P' sD sP (inversion_tProd hX).1 hP)|split; [|split]].
  - exact (raise_prod Σ Γ X _ na sD sX D X' na sD sP D P' cX (chain_nil _ _ _) (chain_nil _ _ _) rX).
  - exact (raise_prod Σ Γ Y _ nb sE sY E Y' na sD sP D P' cY cDE (chain_nil _ _ _) rY).
  - exact (raise_prod Σ Γ _ A na sD sP D P' nA sa sb DA BA (chain_nil _ _ _) cAD cA
      (raise_move_vass wfΣ wA cAD rP)).
Qed.

End Heads.
End AbstractPositivity.
