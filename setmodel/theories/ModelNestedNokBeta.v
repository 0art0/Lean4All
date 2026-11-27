From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import ModelSets ModelInterp.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpCompile NestedMvpInferX NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedTauCorr ModelNestedBornSelf.

(** * Run 143 (T1): the β-alternative of the reduct check, at any head

    Keys 5 and 8 of convSpec0 (Probe143e/i): the failing fields are
    β-redexes [(fun xs => I ...) as] whose lambda body is a container (not
    target) inductive; the reduct [rdf] is exactly the β-reduct, but
    [mvp_beta_leaf] only fires on target heads.  The generic β fact
    [GR.interp_mvp_beta_leaf] holds at any [target], so [mvp_betahd]
    takes the head of the stripped body as target.  It is used as a last,
    lazy disjunct of [born_rdalt] ([ModelNestedBornDen.v]).
    No axiom, no admitted statement. *)

Definition mvp_betahd (xk : list term -> term -> term -> term -> bool) (D : list term) (t t' : term) : bool :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some b => match mvp_strip_up b with
     | tInd ind _ _ =>
       if mvp_is_app t then
         if mvp_beta_okb (mvp_wfu 0) (xk D t) D t then Some t' == mvp_beta ind.(inductive_mind) t
         else false else false
     | _ => false end
  | None => false end.

Module ModelNestedNokBeta (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornSelf.ModelNestedBornSelf Z C.
Import L TauCorr.

Lemma mvp_betahd_app xk D t t' : mvp_betahd xk D t t' = true -> mvp_is_app t = true.
Proof.
  rw /mvp_betahd. destruct (mvp_lam_body _ _); [|discriminate].
  destruct (mvp_strip_up _); try discriminate. by destruct (mvp_is_app t).
Qed.

Lemma mvp_betahd_sound xk g v junk D γ t t' :
  (forall x A, xk D t x A = true -> interp g v γ x ∈ interp g v γ A) ->
  (forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g v junk B) ->
  mvp_betahd xk D t t' = true -> interp g v γ t ≡ interp g v γ t'.
Proof.
  intros hx mem. rw /mvp_betahd.
  destruct (mvp_lam_body _ _) as [b|]; [|discriminate].
  destruct (mvp_strip_up b); try discriminate.
  destruct (mvp_is_app t) eqn:ea; [|discriminate].
  destruct (mvp_beta_okb _ _ _ _) eqn:okb; [|discriminate].
  intros e; apply eqb_eq in e.
  refine (GR.interp_mvp_beta_leaf g v _ (mvp_wfu 0) (xk D t) (fun A hA => mvp_wfu_wfm 0 A hA)
    t t' D γ _ hx (eq_sym e) okb _).
  - destruct t; try discriminate. reflexivity.
  - intros i B hn hB. refine (transpS (fun X => γ i ∈ X) _ (mem i B hn hB)).
    apply (interp_closed g v 0 B _ _ _ (mvp_wfu_wfm 0 B hB)). intros n0 h0. lia.
Qed.

End ModelNestedNokBeta.
