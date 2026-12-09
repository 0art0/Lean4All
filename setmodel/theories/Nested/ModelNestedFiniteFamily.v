(* Distributed under the terms of the MIT license. *)
(** N-ary generalization of [ModelNestedFinitePair.v] (milestone M5).

    In an actual completed finite target, one [main] family and an arbitrary
    selection [copies] of other families (finitely many, e.g. given by a list
    [nth]-indexed copies, see [finite_copy_list]) are decomposed into the
    nested least fixed point of [NestedFixedPoint]: the copies form one joint
    least fixed point on [nat * ZFSet] (family index, value), every other
    family is frozen at its completed membership.  Both the nested
    fixed-point equation of the main family and the copy fixed points at the
    completed main family are derived from ordinary constructor closure and
    target induction; nothing is supplied as a realization premise. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint NestedFiniteTarget ModelNestedPolynomialRealization.
Import MetaRocq.SetModel.Nested.ModelNestedPolynomialRealization.ModelNestedFinitePair.
Module ModelNestedFiniteFamily (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedFinitePair.ModelNestedFinitePair Z C.
Import L.
Set Default Goal Selector "!".

(** The selection of the families listed in [copies] ([nth]-indexed). *)
Definition finite_copy_list (copies : list nat) (j : nat) : bool := existsb (Nat.eqb j) copies.
Lemma finite_copy_list_nth copies b j : nth_error copies b = Some j -> finite_copy_list copies j = true.
Proof.
 intro found. apply existsb_exists. exists j. split; [exact (nth_error_In _ _ found)|apply Nat.eqb_refl].
Qed.
Lemma finite_copy_list_spec copies j : finite_copy_list copies j = true -> In j copies.
Proof. intro chosen. apply existsb_exists in chosen as [i [inside same]]. apply Nat.eqb_eq in same. now subst i. Qed.

Section Family.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 (main : nat) (copies : nat -> bool) (main_free : copies main = false).
Let completed := finite_completed Σ target v.
Definition finite_family_members (X : nested_pred ZFSet) (Y : nested_pred (nat * ZFSet)) j a :=
 if Nat.eqb j main then X a else if copies j then Y (j,a) else a ∈ completed j.
Definition finite_family_main X Y := finite_algebra families (finite_family_members X Y) main.
Definition finite_family_copy X Y (ja : nat * ZFSet) :=
 if copies ja.1 then finite_algebra families (finite_family_members X Y) ja.1 ja.2 else FalseS.
Lemma finite_family_members_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 forall j, nested_le (finite_family_members X Y j) (finite_family_members X' Y' j).
Proof. intros hx hy j a. unfold finite_family_members. destruct (Nat.eqb j main); [apply hx|].
 destruct (copies j); [apply hy|exact (fun h => h)]. Qed.
Lemma finite_family_main_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (finite_family_main X Y) (finite_family_main X' Y').
Proof. intros hx hy x step. refine (finite_algebra_mono families _ _ _ _ x step). now apply finite_family_members_mono. Qed.
Lemma finite_family_copy_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (finite_family_copy X Y) (finite_family_copy X' Y').
Proof.
 intros hx hy [j x] step. unfold finite_family_copy in *; cbn in *. destruct (copies j); [|exact step].
 refine (finite_algebra_mono families _ _ _ _ x step). now apply finite_family_members_mono.
Qed.
Let mono_main := finite_family_main_mono.
Let mono_copy := finite_family_copy_mono.
Lemma finite_family_included : forall ix,
 mutual_carrier finite_family_main finite_family_copy ix ->
 match ix with inl a => a ∈ completed main
 | inr ja => ja.2 ∈ completed ja.1 end.
Proof.
 apply nested_lfp_least. intros [a|[j a]] step.
 - apply (finite_completed_closed Σ modeled target families declared v valid).
   refine (finite_algebra_mono families _ _ _ _ a step).
   intros i x; unfold finite_family_members; destruct (Nat.eqb_spec i main); [subst i; exact (fun h => h)|].
   destruct (copies i); exact (fun h => h).
 - cbn in step. unfold finite_family_copy in step; cbn in step. destruct (copies j); [|destruct step].
   apply (finite_completed_closed Σ modeled target families declared v valid).
   refine (finite_algebra_mono families _ _ _ _ a step).
   intros i x; unfold finite_family_members; destruct (Nat.eqb_spec i main); [subst i; exact (fun h => h)|].
   destruct (copies i); exact (fun h => h).
Qed.
Lemma finite_family_completed : forall j a, a ∈ completed j ->
 finite_family_members (mutual_main finite_family_main finite_family_copy)
   (mutual_container finite_family_main finite_family_copy) j a.
Proof.
 apply (finite_completed_induction Σ modeled target families declared v).
 intros j a step. unfold finite_family_members at 1.
 destruct (Nat.eqb_spec j main) as [same|other]; [subst j|].
 - exact (nested_lfp_closed _ (mutual_operator_mono _ _ mono_main mono_copy) (inl a) step).
 - destruct (copies j) eqn:chosen.
   + apply (nested_lfp_closed _ (mutual_operator_mono _ _ mono_main mono_copy) (inr (j,a))).
     cbn. unfold finite_family_copy; cbn. rw chosen. exact step.
   + apply (finite_completed_closed Σ modeled target families declared v valid).
     refine (finite_algebra_mono families _ _ _ j a step). intros i x.
     unfold finite_family_members. destruct (Nat.eqb_spec i main); [subst i; apply (finite_family_included (inl x))|].
     destruct (copies i); [apply (finite_family_included (inr (i,x)))|exact (fun h => h)].
Qed.
Theorem finite_family_main_exact a : a ∈ completed main ↔
 mutual_main finite_family_main finite_family_copy a.
Proof.
 split; [|apply (finite_family_included (inl a))]. intro member.
 have result := finite_family_completed main a member.
 unfold finite_family_members in result. now rw Nat.eqb_refl in result.
Qed.
Theorem finite_family_copy_exact j a : copies j = true -> a ∈ completed j ↔
 mutual_container finite_family_main finite_family_copy (j,a).
Proof.
 intro chosen. split; [|apply (finite_family_included (inr (j,a)))]. intro member.
 have result := finite_family_completed j a member.
 unfold finite_family_members in result. destruct (Nat.eqb_spec j main) as [same|_].
 - subst j. rw main_free in chosen. discriminate chosen.
 - now rw chosen in result.
Qed.
(** The nested fixed-point equation of the main family. *)
Theorem finite_family_nested_main a : a ∈ completed main ↔
 nested_main finite_family_main finite_family_copy a.
Proof.
 have same := nested_mutual_main finite_family_main finite_family_copy mono_main mono_copy a.
 split; intro member.
 - exact (sndS same (fstS (finite_family_main_exact a) member)).
 - exact (sndS (finite_family_main_exact a) (fstS same member)).
Qed.
(** The joint copy fixed point at the completed main family. *)
Theorem finite_family_at_completed j a : copies j = true -> a ∈ completed j ↔
 nested_lfp (finite_family_copy (fun x => x ∈ completed main)) (j,a).
Proof.
 intro chosen.
 have same := mutual_container_at_completed_main finite_family_main finite_family_copy mono_main mono_copy (j,a).
 assert (copy_mono : forall X, nested_mono (finite_family_copy X)).
 { intros X P Q grow. apply finite_family_copy_mono; [exact (fun _ h => h)|exact grow]. }
 split.
 - intro member. have least := sndS same (fstS (finite_family_copy_exact j a chosen) member).
   apply (least _). intros x step. apply (nested_lfp_closed _ (copy_mono _)).
   refine (finite_family_copy_mono _ _ _ _ _ (fun _ h => h) x step).
   intros y inside. exact (sndS (finite_family_main_exact y) inside).
 - intro member. apply (sndS (finite_family_copy_exact j a chosen)), (fstS same).
   apply (member _). intros x step. apply (nested_lfp_closed _ (copy_mono _)).
   refine (finite_family_copy_mono _ _ _ _ _ (fun _ h => h) x step).
   intros y inside. exact (fstS (finite_family_main_exact y) inside).
Qed.
(** Nested induction for the main family: a predicate closed under the main
    algebra, the copies being their joint least fixed point at the predicate. *)
Theorem finite_family_nested_induction (P : nested_pred ZFSet) :
 nested_le (nested_operator finite_family_main finite_family_copy P) P ->
 forall a, a ∈ completed main -> P a.
Proof. intros closed a member. exact (fstS (finite_family_nested_main a) member P closed). Qed.
End Family.

(** [nth]-indexed copies. *)
Section Listed.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 (main : nat) (copies : list nat) (main_free : ~ In main copies).
Lemma finite_copy_list_main_free : finite_copy_list copies main = false.
Proof.
 destruct (finite_copy_list copies main) eqn:chosen; [|reflexivity].
 destruct (main_free (finite_copy_list_spec _ _ chosen)).
Qed.
Theorem finite_family_list_nested_main a : a ∈ finite_completed Σ target v main ↔
 nested_main (finite_family_main Σ target families v main (finite_copy_list copies))
   (finite_family_copy Σ target families v main (finite_copy_list copies)) a.
Proof. exact (finite_family_nested_main Σ modeled target families declared v valid main _ a). Qed.
Theorem finite_family_list_at_completed b j a : nth_error copies b = Some j ->
 a ∈ finite_completed Σ target v j ↔
 nested_lfp (finite_family_copy Σ target families v main (finite_copy_list copies)
   (fun x => x ∈ finite_completed Σ target v main)) (j,a).
Proof.
 intro found. exact (finite_family_at_completed Σ modeled target families declared v valid main _
   finite_copy_list_main_free j a (finite_copy_list_nth _ _ _ found)).
Qed.
End Listed.

(** The pair decomposition is the instance [copies := Nat.eqb copy]. *)
Section PairInstance.
Context {cf : checker_flags} (Σ : global_env) (target : kername) (families : list finite_family) (v : valuation) (main copy : nat).
Lemma finite_family_pair_members X Y j a :
 finite_family_members Σ target v main (Nat.eqb copy) X Y j a ↔
 finite_pair_members Σ target v main copy X (fun b => Y (copy,b)) j a.
Proof.
 unfold finite_family_members,finite_pair_members. destruct (Nat.eqb j main); [split; exact (fun h => h)|].
 rw (Nat.eqb_sym copy j). destruct (Nat.eqb_spec j copy); [subst j|]; split; exact (fun h => h).
Qed.
Lemma finite_family_pair_main X Y x :
 finite_family_main Σ target families v main (Nat.eqb copy) X Y x ↔
 finite_pair_main Σ target families v main copy X (fun b => Y (copy,b)) x.
Proof.
 split; apply finite_algebra_mono; intros j a; apply finite_family_pair_members.
Qed.
Lemma finite_family_pair_copy X Y x :
 finite_family_copy Σ target families v main (Nat.eqb copy) X Y (copy,x) ↔
 finite_pair_copy Σ target families v main copy X (fun b => Y (copy,b)) x.
Proof.
 unfold finite_family_copy; cbn. rw Nat.eqb_refl.
 split; apply finite_algebra_mono; intros j a; apply finite_family_pair_members.
Qed.
End PairInstance.

Theorem finite_family_pair_nested_main {cf : checker_flags} Σ (modeled : env_model Σ) target families
 (declared : declared_minductive Σ target (finite_target target families)) v
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))) main copy (different : main <> copy) a :
 nested_main (finite_family_main Σ target families v main (Nat.eqb copy))
   (finite_family_copy Σ target families v main (Nat.eqb copy)) a ↔
 nested_main (finite_pair_main Σ target families v main copy) (finite_pair_copy Σ target families v main copy) a.
Proof.
 have family := finite_family_nested_main Σ modeled target families declared v valid main (Nat.eqb copy) a.
 have pair := finite_pair_nested_main Σ modeled target families declared v valid main copy a.
 split; intro member; [exact (fstS pair (sndS family member))|exact (fstS family (sndS pair member))].
Qed.

(** Smallness: every family of an actual completed finite target, in
    particular the main family and each copy, belongs to the universe at
    the target's declared sort [Type0]. *)
Theorem finite_family_main_small {cf : checker_flags} Σ (wellformed : wf Σ) (modeled : env_model Σ)
 target families (declared : declared_minductive Σ target (finite_target target families))
 main b (found : nth_error families main = Some b) v
 (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))) :
 finite_completed Σ target v main ∈ 𝕍 (lvl (subst_instance_valuation [] v) Sort.type0).
Proof. exact (finite_completed_family_small Σ wellformed modeled target families declared main b found v valid). Qed.
End ModelNestedFiniteFamily.
