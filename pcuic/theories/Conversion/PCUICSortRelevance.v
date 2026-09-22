(** Sort relevance and conversion chains between types. [Chain] allows
   successive [Conv] steps at different sort indices, matching the changes
   introduced by [type_Cumul]. Longer notes:
   [proof-commentary.md#pcuicsortrelevance]. *)

From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICCumulativitySpec PCUICTyping.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(* ------------------------------------------------------------------ *)
(** ** 1. Elementary sort facts. *)
(* ------------------------------------------------------------------ *)

Lemma relevance_of_sort_Irrelevant (s : sort) :
  relevance_of_sort s = Irrelevant <-> s = Sort.sProp.
Proof.
  split.
  - destruct s; cbn; [reflexivity|discriminate].
  - intros ->. reflexivity.
Qed.

Lemma super_not_sProp (s : sort) : Sort.super s <> Sort.sProp.
Proof. destruct s; cbn; discriminate. Qed.

Lemma relevance_super_Relevant (s : sort) :
  relevance_of_sort (Sort.super s) = Relevant.
Proof. destruct s; reflexivity. Qed.

(** A non-empty application is never a sort; hence neither is [mkApps] of a
    non-sort head. *)
Lemma mkApps_snoc_not_sort t l u s : mkApps t (l ++ [u]) <> tSort s.
Proof.
  revert t. induction l as [|x l IH]; intros t; cbn; [discriminate|]. apply IH.
Qed.

Lemma mkApps_eq_sort f l s : mkApps f l = tSort s -> (l = []) * (f = tSort s).
Proof.
  destruct l as [|x l] using rev_ind.
  - cbn. intros ->. split; reflexivity.
  - intros h. exfalso. exact (mkApps_snoc_not_sort f l x s h).
Qed.

Lemma compare_sort_relevance {cf} (Σ : global_env_ext) pb s s' :
  compare_sort Σ pb s s' -> relevance_of_sort s = relevance_of_sort s'.
Proof. destruct pb, s, s'; cbn; try now idtac. Qed.

(* ------------------------------------------------------------------ *)
(** ** 2. The goal, unfolded. *)
(* ------------------------------------------------------------------ *)

Section Goal.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** [is_irrelevant] at a sort says exactly that some sort is typed by
    [tSort Sort.sProp]. *)
Lemma is_irrelevant_sort_inv {Γ s} :
  is_irrelevant typing Σ Γ (tSort s) -> Σ ;;; Γ |- tSort s : tSort Sort.sProp.
Proof.
  intros [s' [h hr]].
  apply relevance_of_sort_Irrelevant in hr as ->. exact h.
Qed.

Lemma is_irrelevant_sort_intro {Γ s} :
  Σ ;;; Γ |- tSort s : tSort Sort.sProp -> is_irrelevant typing Σ Γ (tSort s).
Proof. intros h. exists Sort.sProp. exact (h, eq_refl). Qed.

(** So the whole content of [sort_not_irrelevant] is: *)
Definition no_sort_at_sProp :=
  forall (Γ : context) s, Σ ;;; Γ |- tSort s : tSort Sort.sProp -> False.

Lemma sort_not_irrelevant_of_no_sort_at_sProp :
  no_sort_at_sProp -> forall (Γ : context) s, is_irrelevant typing Σ Γ (tSort s) -> False.
Proof. intros H Γ s h. exact (H Γ s (is_irrelevant_sort_inv h)). Qed.

(** [type_Sort] on its own can never do it. *)
Lemma type_Sort_not_sProp {s} :
  tSort (Sort.super s) = tSort Sort.sProp -> False.
Proof. intros [=e]. exact (super_not_sProp s e). Qed.

End Goal.

(* ------------------------------------------------------------------ *)
(** ** 3. Inversion of a conversion between two sorts at a sort index.

    Exactly five rules survive: [cumul_Refl] and [cumul_Sort] (which settle
    the relevance outright), [cumul_Trans], [cumul_Sym], [cumul_Cumul], and
    [cumul_PI].  Everything else is excluded syntactically: the congruences
    and the reduction rules by the shape of their left-hand side, the eta
    rules and the case-shaped rules by the shape of their type index.

    Note what the two surviving structural rules cost:
      - [cumul_Trans] introduces an intermediate term [v] about which nothing
        is known: it need not be a sort;
      - [cumul_Cumul] moves the judgement to a type index [A] that need not be
        a sort either.
    Those two are the whole difficulty.  The [cumul_PI] disjunct is literally
    the statement being proved. *)
(* ------------------------------------------------------------------ *)

Section Inversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

Ltac not_a_sort :=
  match goal with
  | hm : mkApps _ _ = tSort _ |- _ =>
      exfalso; apply mkApps_eq_sort in hm as [_ hm]; discriminate
  end.

Abbreviation cS Γ pb t u A := (@cumulSpec0 _ typing Σ Γ pb t u A).

Lemma cumulSpec0_sorts_inv {Γ pb t u T} (H : cS Γ pb t u T) :
  forall sa sb ss, t = tSort sa -> u = tSort sb -> T = tSort ss ->
      (* Refl, Sort *) (relevance_of_sort sa = relevance_of_sort sb)
    + ((* Trans *) (∑ v, (cS Γ pb (tSort sa) v (tSort ss))
                       * (cS Γ pb v (tSort sb) (tSort ss)))
    + ((* Sym *)   (cS Γ Conv (tSort sb) (tSort sa) (tSort ss))
    + ((* Conv *) (∑ A, cS Γ pb (tSort sa) (tSort sb) A)
    +  (* PI *)    (Σ ;;; Γ |- tSort ss : tSort Sort.sProp)))).
Proof.
  destruct H; intros sa sb ss Ea Eb Et;
    try discriminate; try not_a_sort.
  - (* Trans *) noconf Ea. noconf Eb. noconf Et.
    right; left. exists u. exact (H, H0).
  - (* Sym *) noconf Ea. noconf Eb. noconf Et.
    right; right; left. exact H.
  - (* Refl *) noconf Ea. noconf Eb. left. reflexivity.
  - (* Conv *) subst.
    right; right; right; left. exists A. exact H.
  - (* Sort *) noconf Ea. noconf Eb. noconf Et.
    left. eapply compare_sort_relevance; eassumption.
  - (* PI *) subst.
    right; right; right; right.
    apply is_irrelevant_sort_inv. eassumption.
Qed.

End Inversion.

(* Typing a sort can pass through non-sort intermediate types via
   [type_Cumul]. An invariant restricted to syntactic sorts is therefore
   insufficient. *)

From MetaRocq.PCUIC Require Import PCUICWfUniverses.

Section NotAChainOfSorts.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma type_sort_at_beta_redex {Γ na X e a} :
  wf_local Σ Γ ->
  lift_typing typing Σ Γ (j_vass na X) ->
  Σ ;;; Γ |- e : X ->
  wf_sort Σ a ->
  Σ ;;; Γ |- tSort a : tApp (tLambda na X (tSort (Sort.super a))) e.
Proof.
  intros wfΓ hj he wfa.
  assert (wf1 : wf_sort Σ (Sort.super a)) by now apply wf_sort_super.
  assert (wf2 : wf_sort Σ (Sort.super (Sort.super a))) by now apply wf_sort_super.
  assert (wf3 : wf_sort Σ (Sort.super (Sort.super (Sort.super a))))
    by now apply wf_sort_super.
  assert (wfΓX : wf_local Σ (Γ ,, vass na X)) by (constructor; assumption).
  pose (hs1 := type_Sort Σ (Γ ,, vass na X) (Sort.super a) wfΓX wf1).
  pose (hs2 := type_Sort Σ (Γ ,, vass na X) (Sort.super (Sort.super a)) wfΓX wf2).
  (* the lambda *)
  assert (hlam : Σ ;;; Γ |- tLambda na X (tSort (Sort.super a))
                          : tProd na X (tSort (Sort.super (Sort.super a)))).
  { exact (type_Lambda Σ Γ na X _ _ hj hs1). }
  (* its product type is sorted, which is what [type_App] asks for *)
  pose proof hj as hjc. destruct hjc as [_ [s1 [hX [_ hrel]]]].
  assert (hjs : lift_typing typing Σ Γ (j_vass_s na X s1)).
  { exact (tt, existT _ s1 (hX, conj eq_refl hrel)). }
  assert (hprod : Σ ;;; Γ |- tProd na X (tSort (Sort.super (Sort.super a)))
                           : tSort (Sort.sort_of_product s1
                                      (Sort.super (Sort.super (Sort.super a))))).
  { exact (type_Prod Σ Γ na X _ _ _ hjs hs2). }
  assert (happ : Σ ;;; Γ |- tApp (tLambda na X (tSort (Sort.super a))) e
                          : tSort (Sort.super (Sort.super a))).
  { exact (type_App Σ Γ _ na X _ _ e hprod hlam he). }
  (* beta, read backwards *)
  assert (hbeta : @cumulSpec0 _ typing Σ Γ Conv
                    (tSort (Sort.super a))
                    (tApp (tLambda na X (tSort (Sort.super a))) e)
                    (tSort (Sort.super (Sort.super a)))).
  { apply (cumul_Sym typing Σ Γ Conv).
    exact (cumul_beta typing Σ Γ Conv na X (tSort (Sort.super a)) e
             (tSort (Sort.super (Sort.super a))) _ hj hs1 hs2 he). }
  exact (type_Cumul Σ Γ _ _ _ _ (type_Sort Σ Γ a wfΓ wfa) happ hbeta).
Qed.

End NotAChainOfSorts.

(* At a sort index, the outermost function-eta, record-eta, and case rules
   are excluded by syntax. Proof irrelevance additionally requires excluding
   an irrelevant sort. *)

Lemma tProd_not_sort na A B s : tProd na A B <> tSort s.
Proof. discriminate. Qed.

Lemma mkApps_tInd_not_sort ind u args s : mkApps (tInd ind u) args <> tSort s.
Proof. intros h. apply mkApps_eq_sort in h as [_ h]. discriminate. Qed.

(* A conditional sort-irrelevance proof using principality and
   sort-conversion relevance. The chain formulation below combines the
   required transport into one hypothesis. *)

Section Conditional.
Context {cf : checker_flags} {Σ : global_env_ext}.

Theorem sort_not_irrelevant_from
  (principal_sort :
     forall (Γ : context) (a : sort) T, Σ ;;; Γ |- tSort a : T ->
       ∑ s0, @cumulSpec0 _ typing Σ Γ Conv (tSort (Sort.super a)) T (tSort s0))
  (sort_conv_relevance :
     forall (Γ : context) pb (a b : sort) T,
       @cumulSpec0 _ typing Σ Γ pb (tSort a) (tSort b) T ->
       relevance_of_sort a = relevance_of_sort b)
  {Γ : context} {s : sort} :
  is_irrelevant typing Σ Γ (tSort s) -> False.
Proof.
  intros h. apply is_irrelevant_sort_inv in h.
  destruct (principal_sort _ _ _ h) as [s0 hc].
  pose proof (sort_conv_relevance _ _ _ _ _ hc) as e.
  apply (super_not_sProp s).
  apply relevance_of_sort_Irrelevant. rewrite e. reflexivity.
Qed.

End Conditional.

(* [Chain] composes [Conv] steps between types, each at its own sort index.
   This accommodates [type_Cumul] without forcing adjacent conversions to
   share an index. *)
Definition cstep {cf : checker_flags} (Σ : global_env_ext)
  (Γ : context) (X Y : term) : Type :=
  ∑ s, @cumulSpec0 _ typing Σ Γ Conv X Y (tSort s).

Inductive Chain {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  : term -> term -> Type :=
| chain_nil X : Chain Σ Γ X X
| chain_cons X Y Z : cstep Σ Γ X Y -> Chain Σ Γ Y Z -> Chain Σ Γ X Z.
Derive Signature for Chain.
Arguments chain_cons {cf Σ Γ} [X Y Z].

Lemma chain_trans {cf : checker_flags} {Σ Γ X Y Z} :
  Chain Σ Γ X Y -> Chain Σ Γ Y Z -> Chain Σ Γ X Z.
Proof.
  intros ch. induction ch as [X|X Y W st ch IH]; intro tail.
  - exact tail.
  - exact (chain_cons st (IH tail)).
Defined.

Lemma chain_snoc {cf : checker_flags} {Σ Γ X Y Z} :
  Chain Σ Γ X Y -> cstep Σ Γ Y Z -> Chain Σ Γ X Z.
Proof.
  intros ch. revert Z. induction ch as [X|X Y Z st ch IH]; intros W st'.
  - exact (chain_cons st' (chain_nil _ _ _)).
  - exact (chain_cons st (IH _ st')).
Qed.

(** [Chain] already retains each conversion's sort index. The extra data
    needed to use [type_Cumul] or [cumul_Cumul] is the TARGET's typing at
    that very sort. Keep this as a decoration of the existing chain, so
    clients need no second transitive-closure relation. A typing derivation
    supplies these witnesses directly; recovering them from an arbitrary
    chain requires the specification's endpoint-typing theorem. *)
Fixpoint chain_target_sortings {cf : checker_flags} {Σ Γ X Y}
    (ch : Chain Σ Γ X Y) : Type :=
  match ch with
  | @chain_nil _ _ _ _ => unit
  | @chain_cons _ _ _ _ B _ st tail =>
      ((Σ ;;; Γ |- B : tSort st.π1) * chain_target_sortings tail)%type
  end.

Lemma chain_target_sortings_trans {cf : checker_flags} {Σ Γ X Y Z}
    (ch : Chain Σ Γ X Y) (tail : Chain Σ Γ Y Z) :
  chain_target_sortings ch -> chain_target_sortings tail ->
  chain_target_sortings (chain_trans ch tail).
Proof.
  induction ch as [X|X Y W [s st] ch IH]; cbn.
  - intros _ htail. exact htail.
  - intros [hY hch] htail. exact (hY, IH tail hch htail).
Qed.

Lemma type_chain_with_sortings {cf : checker_flags} {Σ Γ X Y}
    (ch : Chain Σ Γ X Y) :
  chain_target_sortings ch ->
  forall t, Σ ;;; Γ |- t : X -> Σ ;;; Γ |- t : Y.
Proof.
  induction ch as [X|X Y Z [s st] ch IH]; cbn.
  - intros _ t ht. exact ht.
  - intros [hY hch] t ht. apply (IH hch t).
    eapply type_Cumul; eassumption.
Qed.

Lemma cumul_chain_with_sortings {cf : checker_flags} {Σ Γ X Y}
    (ch : Chain Σ Γ X Y) :
  chain_target_sortings ch ->
  forall pb t u, cumulSpec0 typing Σ Γ pb t u X ->
    cumulSpec0 typing Σ Γ pb t u Y.
Proof.
  induction ch as [X|X Y Z [s st] ch IH]; cbn.
  - intros _ pb t u htu. exact htu.
  - intros [hY hch] pb t u htu. apply (IH hch pb t u).
    eapply cumul_Cumul; eassumption.
Qed.

(** A chain paired with its decoration. This is the form clients should take
    and return: the decoration is exactly what [type_Cumul] hands out when a
    chain is read off a typing derivation, and carrying it means no consumer
    has to recover the target sortings from the chain alone, which is what
    would need the specification's endpoint-typing theorem.

    The definition and its structural lemmas live here, beside [Chain] and
    [chain_target_sortings] they wrap. The two operations that need
    substitution, and the injectivity statement phrased on these paths, are in
    PCUICTelescopeChain.v, where the corresponding chain lemmas live. *)
Definition typed_cumul_path {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
    (A B : term) : Type :=
  ∑ ch : Chain Σ Γ A B, chain_target_sortings ch.

Definition tcp_refl {cf : checker_flags} {Σ Γ} A : typed_cumul_path Σ Γ A A :=
  existT _ (chain_nil Σ Γ A) tt.

Definition tcp_cons {cf : checker_flags} {Σ Γ A B C s}
    (hB : typing Σ Γ B (tSort s))
    (hc : cumulSpec0 typing Σ Γ Conv A B (tSort s))
    (tail : typed_cumul_path Σ Γ B C) : typed_cumul_path Σ Γ A C :=
  existT _ (chain_cons (existT _ s hc) tail.π1) (hB, tail.π2).

Arguments tcp_refl {cf Σ Γ} A.
Arguments tcp_cons {cf Σ Γ A B C s} _ _ _.

Section Paths.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma typed_cumul_path_trans Γ A B C :
  typed_cumul_path Σ Γ A B -> typed_cumul_path Σ Γ B C ->
  typed_cumul_path Σ Γ A C.
Proof.
  intros [ch hch] [tail htail]. exists (chain_trans ch tail).
  exact (chain_target_sortings_trans ch tail hch htail).
Qed.

Lemma typing_along_cumul_path Γ t A B :
  typed_cumul_path Σ Γ A B -> typing Σ Γ t A -> typing Σ Γ t B.
Proof.
  intros [ch hch] ht. exact (type_chain_with_sortings ch hch t ht).
Qed.

Lemma conversion_along_cumul_path Γ pb t u A B :
  typed_cumul_path Σ Γ A B ->
  cumulSpec0 typing Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u B.
Proof.
  intros [ch hch] htu. exact (cumul_chain_with_sortings ch hch pb t u htu).
Qed.

Lemma typed_cumul_path_to_chain Γ A B :
  typed_cumul_path Σ Γ A B -> Chain Σ Γ A B.
Proof.
  exact (fun hp => hp.π1).
Qed.

End Paths.

(** A sort's type is chain-connected to the sort above it.  Every case but
    [type_Sort] and [type_Cumul] is vacuous, and [type_Cumul] is one
    [chain_snoc]: this is exactly where the type index would otherwise get in
    the way. *)
Lemma sort_typing_chain {cf : checker_flags} {Σ Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall a, t = tSort a -> Chain Σ Γ (tSort (Sort.super a)) T.
Proof.
  induction H; intros sa Ea; try discriminate.
  - (* type_Sort *) noconf Ea. apply chain_nil.
  - (* type_Cumul *)
    eapply chain_snoc; [exact (IHtyping1 sa Ea)|].
    exists s. exact c.
Qed.

(** So this is all that is left of the goal. *)
Definition chain_sorts_statement {cf : checker_flags} (Σ : global_env_ext) :=
  forall (Γ : context) (a b : sort),
    Chain Σ Γ (tSort a) (tSort b) -> relevance_of_sort a = relevance_of_sort b.

Theorem sort_not_irrelevant_from_chain {cf : checker_flags} {Σ : global_env_ext} :
  chain_sorts_statement Σ ->
  forall (Γ : context) (s : sort), is_irrelevant typing Σ Γ (tSort s) -> False.
Proof.
  intros chain_sorts Γ s h.
  apply is_irrelevant_sort_inv in h.
  pose proof (sort_typing_chain h s eq_refl) as ch.
  pose proof (chain_sorts _ _ _ ch) as e.
  apply (super_not_sProp s).
  apply relevance_of_sort_Irrelevant. rewrite e. reflexivity.
Qed.

(* A sort index excludes eta rules at the outermost step, but [cumul_Cumul]
   can expose an arbitrary index underneath. The chain no-confusion result is
   supplied by [PCUICRelevanceUnique.chain_sorts_of_inj]. *)
