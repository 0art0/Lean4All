(* Distributed under the terms of the MIT license. *)
(** M2 (b), explicit route: positivity reductions cannot fire on rigid
    terms (variables, sorts, products, abstractions, inductives and
    constructors). Expansions and abstractions of rigid terms therefore only
    contain stuttering reduction steps, and the contexts of the copy origins
    they produce are made of syntactic subterms of the (instantiated) source
    and container constructor types. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInduction PCUICLiftSubst PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedFaithfulAnnotations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition positivity_rigid (t : term) : bool :=
 match t with
 | tRel _ | tVar _ | tSort _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _
 | tInd _ _ _ | tConstruct _ _ _ _ => true
 | _ => false
 end.

Lemma positivity_rigid_mkApps f args :
 positivity_rigid f = false -> positivity_rigid (mkApps f args) = false.
Proof.
 induction args as [|a args IH] in f |- *; intros h; [exact h|].
 cbn. apply IH. reflexivity.
Qed.

Lemma positivity_step_rigid Σ Γ t u :
 positivity_step Σ Γ t u -> positivity_rigid t = false.
Proof.
 destruct 1; try reflexivity; apply positivity_rigid_mkApps; reflexivity.
Qed.

Lemma positivity_reduction_rigid Σ Γ t v :
 positivity_reduction Σ Γ t v -> positivity_rigid t -> v = t.
Proof.
 destruct 1 as [t|t u v step _]; intros rigid; [reflexivity|].
 now rewrite (positivity_step_rigid _ _ _ _ step) in rigid.
Qed.

(** The production instance, as used by expansions and abstractions. *)
Lemma positivity_red_rigid Σ Γ t v :
 positivity_red Σ Γ t v -> positivity_rigid t -> v = t.
Proof. exact (positivity_reduction_rigid Σ Γ t v). Qed.

(** * Rigid faithful terms

    [rigid_faithful k t]: every node of [t] that is not closed in [k] locals
    is rigid, and its annotations read only locals bound inside [t]. It
    strengthens [faithful_syntax] by excluding open applications (a beta
    redex could fire there). *)
Fixpoint rigid_faithful (k : nat) (t : term) : bool :=
 closedn k t ||
 match t with
 | tRel _ | tVar _ | tSort _ => true
 | tProd _ _ _ A B => rigid_faithful k A && rigid_faithful (S k) B
 | tLambda _ _ _ A C b => rigid_faithful k A && (closedn (S k) C && rigid_faithful (S k) b)
 | tInd _ _ args | tConstruct _ _ _ args => forallb (rigid_faithful k) args
 | _ => false
 end.

Lemma rigid_faithful_closed k t : closedn k t -> rigid_faithful k t.
Proof. intros h. destruct t; cbn -[closedn]; rewrite h; reflexivity. Qed.

Lemma rigid_faithful_open k t : rigid_faithful k t -> closedn k t = false -> positivity_rigid t.
Proof. destruct t; cbn -[closedn]; intros h e; rewrite ?e in h; try discriminate h; reflexivity. Qed.

Lemma rigid_faithful_syntax t : forall k, rigid_faithful k t -> faithful_syntax k t.
Proof.
 induction t using term_forall_list_ind; intros k; cbn [rigid_faithful faithful_syntax];
   move=> /orP [cl|h]; try (apply/orP; left; exact cl); apply/orP; right;
   try exact h; try discriminate h.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ hA)|exact (IHt2 _ hB)].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ hA)|].
   apply/andP; split; [exact hC|exact (IHt3 _ hb)].
 - induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
 - induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ hx)|exact (IHX hl)].
Qed.

Lemma rigid_faithful_reduction Σ Γ t v k :
 positivity_reduction Σ Γ t v -> rigid_faithful k t -> rigid_faithful k v.
Proof.
 intros red rf. destruct (closedn k t) eqn:cl.
 - apply rigid_faithful_closed. exact (positivity_reduction_closed Σ Γ t v red k cl).
 - pose proof (rigid_faithful_open k t rf cl) as rigid.
   now rewrite (positivity_reduction_rigid Σ Γ t v red rigid).
Qed.

Lemma rigid_faithful_red Σ Γ t v k :
 positivity_red Σ Γ t v -> rigid_faithful k t -> rigid_faithful k v.
Proof. exact (rigid_faithful_reduction Σ Γ t v k). Qed.

Lemma rigid_faithful_mono t : forall k k', k <= k' -> rigid_faithful k t -> rigid_faithful k' t.
Proof.
 induction t using term_forall_list_ind; intros k k' hle; cbn [rigid_faithful];
   move=> /orP [cl|h]; try (apply/orP; left; exact (cu cl hle)); apply/orP; right;
   try exact h; try discriminate h.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ _ hle hA)|apply (IHt2 (S k)); [lia|exact hB]].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ _ hle hA)|].
   apply/andP; split; [exact (cuS hC hle)|apply (IHt3 (S k)); [lia|exact hb]].
 - induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ hle hx)|exact (IHX hl)].
 - induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ hle hx)|exact (IHX hl)].
Qed.

Lemma rigid_faithful_lift t : forall n k j, k <= j -> rigid_faithful k t -> rigid_faithful k (lift n j t).
Proof.
 induction t using term_forall_list_ind; intros nl k j hle; cbn [rigid_faithful];
   move=> /orP [cl|h];
   try (rewrite (lift_closed nl j _ (cu cl hle)); apply rigid_faithful_closed, cl);
   try discriminate h; cbn [lift]; apply/orP; right; try exact h.
 - move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ _ _ hle hA)|apply IHt2; [lia|exact hB]].
 - move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ _ _ hle hA)|].
   rewrite (lift_closed nl (S j) _ (cuS hC hle)).
   apply/andP; split; [exact hC|apply IHt3; [lia|exact hb]].
 - rewrite forallb_map. induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ _ hle hx)|exact (IHX hl)].
 - rewrite forallb_map. induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ _ hle hx)|exact (IHX hl)].
Qed.

Lemma rigid_faithful_subst σ t : forallb (rigid_faithful 0) σ ->
 forall k j, k <= j -> rigid_faithful k t -> rigid_faithful k (subst σ j t).
Proof.
 intros hσ. induction t using term_forall_list_ind; intros k j hle; cbn [rigid_faithful];
   move=> /orP [cl|h];
   try (rewrite (subst_closedn σ j _ (cu cl hle)); apply rigid_faithful_closed, cl);
   try discriminate h; cbn [subst].
 - destruct Nat.leb; [|apply/orP; right; reflexivity].
   destruct nth_error eqn:e; [|apply/orP; right; reflexivity].
   apply (rigid_faithful_mono _ 0); [lia|]. apply rigid_faithful_lift; [lia|].
   exact (proj1 (forallb_forall _ _) hσ _ (nth_error_In _ _ e)).
 - apply/orP; right; reflexivity.
 - apply/orP; right; reflexivity.
 - apply/orP; right. move/andP: h=> [hA hB]. apply/andP; split; [exact (IHt1 _ _ hle hA)|apply IHt2; [lia|exact hB]].
 - apply/orP; right. move/andP: h=> [hA /andP [hC hb]]. apply/andP; split; [exact (IHt1 _ _ hle hA)|].
   rewrite (subst_closedn σ (S j) _ (cuS hC hle)).
   apply/andP; split; [exact hC|apply IHt3; [lia|exact hb]].
 - apply/orP; right. rewrite forallb_map. induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ hle hx)|exact (IHX hl)].
 - apply/orP; right. rewrite forallb_map. induction X; cbn in *; [reflexivity|]. move/andP: h=> [hx hl].
   apply/andP; split; [exact (p _ _ hle hx)|exact (IHX hl)].
Qed.
