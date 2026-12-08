From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICLiftSubst.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy NestedMvpInfer NestedMvpXOracle NestedMvpTarget ModelNestedBornRealBwd.

Module ModelNestedBornPk (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornRealBwd.ModelNestedBornRealBwd Z C.
Import L Tau TauCopy TauGenv TauCorr TauSource.

(** * Run 145: key arguments with an extra argument predicate

    The born chain ([BornDen] ... [BornCert]) states [hk_args] with the
    TauSource argument arms [tau_arg_g]. Run 145 generalises it over an
    extra per-key argument predicate [P] (the born arities arm
    [born_aopen_arg] in [ModelNestedBornPkAr]), with the semantic property
    [born_pk_ok] it needs: bodyless parameters and membership of the
    argument, read in the key capture environment.  [P := born_pk_none]
    gives back the old statements ([born_kargs_of_key_args]). *)
Module BornPk.
Section BornPk.
Context {cf : checker_flags} {orc : mvp_orc}.

Definition born_pk_none (ui : Instance.t) (a : term) (p : context_decl) : Prop := False.

Definition born_kargs (Σt : global_env) (tg : kername) (mt : mutual_inductive_body) φ m capTs ue
  (P : Instance.t -> term -> context_decl -> Prop) ui args ps : Prop :=
  tau_key_argsg tg (fun ui a p => tau_arg_g Σt tg mt φ m capTs ue ui a p \/ P ui a p) ui args ps.

Definition born_pk_ok (gt : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  (v : valuation) (ut : Instance.t) (Bs : list ZFSet) (m : nat) (capTs : list term)
  (P : Instance.t -> term -> context_decl -> Prop) : SProp :=
  (forall cs, #|cs| = m ->
   (forall p B, nth_error capTs p = Some B -> nth p cs ∅ ∈ interp gt (subst_instance_valuation ut v) junk B) ->
   forall ui a p γ, P ui a p ->
   interp (tau_target_genv_at gt tg mt caps) (subst_instance_valuation ut v) (tau_cap_env gt mt v ut m Bs cs) a
   ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type)).

Definition born_pk_nb (P : Instance.t -> term -> context_decl -> Prop) : Prop :=
  forall ui a p, P ui a p -> p.(decl_body) = None.

Lemma born_pk_none_nb : born_pk_nb born_pk_none.
Proof. intros ? ? ? []. Qed.

Lemma born_pk_none_ok gt tg mt caps v ut Bs m capTs : born_pk_ok gt tg mt caps v ut Bs m capTs born_pk_none.
Proof. intros ? ? ? ? ? ? ? []. Qed.

Lemma tau_dargsf_impl tg (P Q : Instance.t -> term -> context_decl -> Prop) (hPQ : forall ui a p, P ui a p -> Q ui a p)
  ui prev args ps : tau_dargsf tg P ui prev args ps -> tau_dargsf tg Q ui prev args ps.
Proof.
  induction args as [|a args IH] in prev, ps |- *; destruct ps as [|p ps]; cbn; try (intros []; fail); [trivial|].
  intros (hb & ha & hs & h). exact (conj hb (conj (hPQ _ _ _ ha) (conj hs (IH _ _ h)))).
Qed.

Lemma born_kargs_impl Σt tg mt φ m capTs ue (P Q : Instance.t -> term -> context_decl -> Prop)
  (hPQ : forall ui a p, P ui a p -> Q ui a p) ui args ps :
  born_kargs Σt tg mt φ m capTs ue P ui args ps -> born_kargs Σt tg mt φ m capTs ue Q ui args ps.
Proof.
  have h : forall ui a p, tau_arg_g Σt tg mt φ m capTs ue ui a p \/ P ui a p -> tau_arg_g Σt tg mt φ m capTs ue ui a p \/ Q ui a p.
  { intros ui' a p [x|x]; [left; exact x|right; exact (hPQ _ _ _ x)]. }
  intros [x|x]; [left; exact (Forall2_impl x (h ui))|right; exact (tau_dargsf_impl tg _ _ h _ _ _ _ x)].
Qed.

Lemma born_kargs_of_key_args Σt tg mt φ m capTs ue P ui args ps :
  tau_key_args Σt tg mt φ m capTs ue ui args ps -> born_kargs Σt tg mt φ m capTs ue P ui args ps.
Proof.
  intros [x|x].
  - left. exact (Forall2_impl x (fun a p h => or_introl h)).
  - right. exact (tau_dargsf_impl tg _ _ (fun ui a p h => or_introl h) _ _ _ _ (tau_dargs_f _ _ _ _ _ _ _ _ _ _ _ x)).
Qed.
End BornPk.
End BornPk.
End ModelNestedBornPk.
