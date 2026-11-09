(* Distributed under the terms of the MIT license. *)
(** Eliminate a pair of specialized families from an actual completed mutual
    model. Other families are frozen at their completed interpretations. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint NestedFiniteTarget ModelNestedPolynomialRealization.
Module ModelNestedFinitePair (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedPolynomialRealization.ModelNestedPolynomialRealization Z C.
Import L.
Set Default Goal Selector "!".
Section Pair.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 (main copy : nat) (different : main <> copy).
Definition finite_pair_members (X Y : nested_pred ZFSet) j a :=
 if Nat.eqb j main then X a else if Nat.eqb j copy then Y a
 else a ∈ finite_completed Σ target v j.
Definition finite_pair_main X Y := finite_algebra families (finite_pair_members X Y) main.
Definition finite_pair_copy X Y := finite_algebra families (finite_pair_members X Y) copy.
Lemma finite_pair_members_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 forall j, nested_le (finite_pair_members X Y j) (finite_pair_members X' Y' j).
Proof. intros hx hy j a. unfold finite_pair_members. destruct (Nat.eqb j main); [apply hx|].
 destruct (Nat.eqb j copy); [apply hy|exact (fun h => h)]. Qed.
Lemma finite_pair_main_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (finite_pair_main X Y) (finite_pair_main X' Y').
Proof. intros hx hy x step. refine (finite_algebra_mono families _ _ _ _ x step). now apply finite_pair_members_mono. Qed.
Lemma finite_pair_copy_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (finite_pair_copy X Y) (finite_pair_copy X' Y').
Proof. intros hx hy x step. refine (finite_algebra_mono families _ _ _ _ x step). now apply finite_pair_members_mono. Qed.
Lemma finite_pair_included : forall ix,
 mutual_carrier finite_pair_main finite_pair_copy ix ->
 match ix with inl a => a ∈ finite_completed Σ target v main
 | inr a => a ∈ finite_completed Σ target v copy end.
Proof.
 apply nested_lfp_least. intros [a|a] step;
 apply (finite_completed_closed Σ modeled target families declared v valid).
 all: refine (finite_algebra_mono families _ _ _ _ a step).
 all: intros j x; unfold finite_pair_members; destruct (Nat.eqb_spec j main); [subst j; exact (fun h => h)|];
 destruct (Nat.eqb_spec j copy); [subst j; exact (fun h => h)|exact (fun h => h)].
Qed.
Lemma finite_pair_completed : forall j a, a ∈ finite_completed Σ target v j ->
 finite_pair_members (mutual_main finite_pair_main finite_pair_copy)
   (mutual_container finite_pair_main finite_pair_copy) j a.
Proof.
 apply (finite_completed_induction Σ modeled target families declared v).
 intros j a step. unfold finite_pair_members at 1.
 destruct (Nat.eqb_spec j main) as [same|other]; [subst j|].
 - exact (nested_lfp_closed _ (mutual_operator_mono _ _ finite_pair_main_mono finite_pair_copy_mono) (inl a) step).
 - destruct (Nat.eqb_spec j copy) as [same|outside]; [subst j|].
   + exact (nested_lfp_closed _ (mutual_operator_mono _ _ finite_pair_main_mono finite_pair_copy_mono) (inr a) step).
   + apply (finite_completed_closed Σ modeled target families declared v valid).
     refine (finite_algebra_mono families _ _ _ j a step). intros i x.
     unfold finite_pair_members. destruct (Nat.eqb_spec i main); [subst i; apply (finite_pair_included (inl x))|].
     destruct (Nat.eqb_spec i copy); [subst i; apply (finite_pair_included (inr x))|exact (fun h => h)].
Qed.
Theorem finite_pair_main_exact a : a ∈ finite_completed Σ target v main ↔
 mutual_main finite_pair_main finite_pair_copy a.
Proof.
 split; [|apply (finite_pair_included (inl a))]. intro member.
 have result := finite_pair_completed main a member.
 unfold finite_pair_members in result. now rw Nat.eqb_refl in result.
Qed.
Theorem finite_pair_copy_exact a : a ∈ finite_completed Σ target v copy ↔
 mutual_container finite_pair_main finite_pair_copy a.
Proof.
 split; [|apply (finite_pair_included (inr a))]. intro member.
 have result := finite_pair_completed copy a member.
 unfold finite_pair_members in result. destruct (Nat.eqb_spec copy main); [congruence|].
 now rw Nat.eqb_refl in result.
Qed.
Theorem finite_pair_nested_main a : a ∈ finite_completed Σ target v main ↔
 nested_main finite_pair_main finite_pair_copy a.
Proof.
 have same := nested_mutual_main finite_pair_main finite_pair_copy finite_pair_main_mono finite_pair_copy_mono a.
 split; intro member.
 - exact (sndS same (fstS (finite_pair_main_exact a) member)).
 - exact (sndS (finite_pair_main_exact a) (fstS same member)).
Qed.
Theorem finite_pair_at_completed a : a ∈ finite_completed Σ target v copy ↔
 nested_lfp (finite_pair_copy (fun x => x ∈ finite_completed Σ target v main)) a.
Proof.
 have same := mutual_container_at_completed_main finite_pair_main finite_pair_copy finite_pair_main_mono finite_pair_copy_mono a.
 split.
 - intro member. have least := sndS same (fstS (finite_pair_copy_exact a) member).
   apply (least _). intros x step. apply nested_lfp_closed.
   + intros P Q grow. apply finite_pair_copy_mono; [exact (fun _ h => h)|exact grow].
   + refine (finite_pair_copy_mono _ _ _ _ _ (fun _ h => h) x step).
     intros y inside. exact (sndS (finite_pair_main_exact y) inside).
 - intro member. apply (sndS (finite_pair_copy_exact a)), (fstS same).
   apply (member _). intros x step. apply nested_lfp_closed.
   + intros P Q grow. apply finite_pair_copy_mono; [exact (fun _ h => h)|exact grow].
   + refine (finite_pair_copy_mono _ _ _ _ _ (fun _ h => h) x step).
     intros y inside. exact (fstS (finite_pair_main_exact y) inside).
Qed.
End Pair.
End ModelNestedFinitePair.
