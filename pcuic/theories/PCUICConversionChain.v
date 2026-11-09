(* Distributed under the terms of the MIT license. *)
(** Heterogeneous chains of typed conversion steps. *)

From MetaRocq.Common Require Import config.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec PCUICTyping.

(** Successive steps may use different sort indices. *)
Definition cstep {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (Γ : context) (X Y : term) : Type :=
  ∑ s, @convSpec0 _ _ typing Σ Γ  X Y (tSort s).

Inductive Chain {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
  : term -> term -> Type :=
| chain_nil X : Chain Σ Γ X X
| chain_cons X Y Z : cstep Σ Γ X Y -> Chain Σ Γ Y Z -> Chain Σ Γ X Z
(** Explicit lifts: a type is related to its lift by [type_Raise] and
    [type_Lower]. Both steps carry the side conditions of [type_Up], so that
    a chain can be reversed. *)
| chain_raise X s s' Z :
    typing Σ Γ X (tSort s) -> wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
    Chain Σ Γ (tUp s s' X) Z -> Chain Σ Γ X Z
| chain_lower X s s' Z :
    typing Σ Γ X (tSort s) -> wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
    Chain Σ Γ X Z -> Chain Σ Γ (tUp s s' X) Z.
Derive Signature for Chain.
Arguments chain_cons {cf gc Σ Γ} [X Y Z].
Arguments chain_raise {cf gc Σ Γ} [X s s' Z].
Arguments chain_lower {cf gc Σ Γ} [X s s' Z].

Lemma chain_trans {cf : checker_flags} {gc : GuardChecker} {Σ Γ X Y Z} :
  Chain Σ Γ X Y -> Chain Σ Γ Y Z -> Chain Σ Γ X Z.
Proof.
  intros ch. induction ch as [X|X Y W st ch IH|X s s' W h w l ch IH|X s s' W h w l ch IH];
    intro tail.
  - exact tail.
  - exact (chain_cons st (IH tail)).
  - exact (chain_raise h w l (IH tail)).
  - exact (chain_lower h w l (IH tail)).
Defined.

Lemma chain_snoc {cf : checker_flags} {gc : GuardChecker} {Σ Γ X Y Z} :
  Chain Σ Γ X Y -> cstep Σ Γ Y Z -> Chain Σ Γ X Z.
Proof.
  intros ch st'. exact (chain_trans ch (chain_cons st' (chain_nil _ _ _))).
Qed.

Lemma cstep_sym {cf : checker_flags} {gc : GuardChecker} {Σ Γ X Y} :
  cstep Σ Γ X Y -> cstep Σ Γ Y X.
Proof.
  intros [s h]. exists s. exact (conv_Sym typing Σ Γ  X Y (tSort s) h).
Qed.

Lemma chain_sym {cf : checker_flags} {gc : GuardChecker} {Σ Γ X Y} :
  Chain Σ Γ X Y -> Chain Σ Γ Y X.
Proof.
  induction 1 as [X|X Y Z st ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - exact (chain_snoc IH (cstep_sym st)).
  - exact (chain_trans IH (chain_lower h w l (chain_nil _ _ _))).
  - exact (chain_trans IH (chain_raise h w l (chain_nil _ _ _))).
Qed.

Fixpoint chain_target_sortings {cf : checker_flags} {gc : GuardChecker} {Σ Γ X Y}
    (ch : Chain Σ Γ X Y) : Type :=
  match ch with
  | @chain_nil _ _ _ _ _ => unit
  | @chain_cons _ _ _ _ _ B _ st tail =>
      ((Σ ;;; Γ |- B : tSort st.π1) * chain_target_sortings tail)%type
  | @chain_raise _ _ _ _ _ _ _ _ _ _ _ tail => chain_target_sortings tail
  | @chain_lower _ _ _ _ _ _ _ _ _ _ _ tail => chain_target_sortings tail
  end.

Lemma type_chain_with_sortings {cf : checker_flags} {gc : GuardChecker} {Σ Γ X Y}
    (ch : Chain Σ Γ X Y) :
  chain_target_sortings ch ->
  forall t, Σ ;;; Γ |- t : X -> Σ ;;; Γ |- t : Y.
Proof.
  induction ch as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH]; cbn.
  - intros _ t ht. exact ht.
  - intros [hY hch] t ht. apply (IH hch t).
    eapply type_Conv; eassumption.
  - intros hch t ht. apply (IH hch t). eapply type_Raise; eassumption.
  - intros hch t ht. apply (IH hch t). eapply type_Lower; eassumption.
Qed.

Lemma conv_chain_with_sortings {cf : checker_flags} {gc : GuardChecker} {Σ Γ X Y}
    (ch : Chain Σ Γ X Y) :
  chain_target_sortings ch ->
  forall  t u, convSpec0 typing Σ Γ  t u X ->
    convSpec0 typing Σ Γ  t u Y.
Proof.
  induction ch as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH]; cbn.
  - intros _  t u htu. exact htu.
  - intros [hY hch]  t u htu. apply (IH hch  t u).
    eapply conv_Conv; eassumption.
  - intros hch  t u htu. apply (IH hch  t u). eapply conv_Raise; eassumption.
  - intros hch  t u htu. apply (IH hch  t u). eapply conv_Lower; eassumption.
Qed.

Definition typed_conv_path {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
    (A B : term) : Type :=
  ∑ ch : Chain Σ Γ A B, chain_target_sortings ch.

Definition tcp_refl {cf : checker_flags} {gc : GuardChecker} {Σ Γ} A : typed_conv_path Σ Γ A A :=
  existT _ (chain_nil Σ Γ A) tt.

Definition tcp_cons {cf : checker_flags} {gc : GuardChecker} {Σ Γ A B C s}
    (hB : typing Σ Γ B (tSort s))
    (hc : convSpec0 typing Σ Γ  A B (tSort s))
    (tail : typed_conv_path Σ Γ B C) : typed_conv_path Σ Γ A C :=
  existT _ (chain_cons (existT _ s hc) tail.π1) (hB, tail.π2).

Arguments tcp_refl {cf gc Σ Γ} A.
Arguments tcp_cons {cf gc Σ Γ A B C s} _ _ _.

Section Paths.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Lemma typing_along_conv_path Γ t A B :
  typed_conv_path Σ Γ A B -> typing Σ Γ t A -> typing Σ Γ t B.
Proof.
  intros [ch hch] ht. exact (type_chain_with_sortings ch hch t ht).
Qed.

Lemma conversion_along_conv_path Γ  t u A B :
  typed_conv_path Σ Γ A B ->
  convSpec0 typing Σ Γ  t u A -> convSpec0 typing Σ Γ  t u B.
Proof.
  intros [ch hch] htu. exact (conv_chain_with_sortings ch hch  t u htu).
Qed.

Lemma typed_conv_path_to_chain Γ A B :
  typed_conv_path Σ Γ A B -> Chain Σ Γ A B.
Proof. exact (fun hp => hp.π1). Qed.

End Paths.
