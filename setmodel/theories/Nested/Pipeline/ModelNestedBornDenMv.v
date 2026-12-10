(* Distributed under the terms of the MIT license. *)
(** * Run 163 (keys 9/10 of typing's top): keys with moved arguments

    [mvp_bixn_key_b] (NestedMvpBornNu.v, branch 3) moves the varying
    parameters it cannot capture: the key reads them as the last binders
    [ms] of its capture telescope ([tRel (p - 1 - r)]) and the kept ones
    lifted over them.  The occurrence denotes the original container
    block at the key arguments read over the captures followed by the
    values of the moved arguments ([born_tau_bixn_den_mv]); the moved
    values fit their binders when these are closed, target-free and the
    open oracle accepts each moved argument ([born_bky0m], read by
    [BornDen.born_bky] after [born_bky0]; soundness [born_bky0m_den]).
    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICClosed.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer.NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import ModelNestedTauSource NestedMvpShare NestedMvpBorn NestedMvpBornDenIn.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornDenIn.NestedMvpBornDen.
From MetaRocq.SetModel Require Import ModelNestedTauNewIndG.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2 NestedMvpBornDenIn ModelNestedBornTau ModelNestedBornCorrR ModelNestedBornSelf ModelNestedBetaInst.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedBetaInst.ModelNestedNokBeta.


Module ModelNestedBornDenMv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBetaInst.ModelNestedBetaInst Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.
Import TauSource.
Import BornTau.
Import BornCorrR.

(** ** β/zeta development under binders (key 16 of typing's top)

    [mvp_bzdev xk D t] develops every let and every β-redex present in
    [t] once (a complete development, structural in [t]).  A β-step
    needs relevant sorts and the open oracle accepting the developed
    argument against the developed domain; the binder domains extend
    [D], a let binder is pushed with its type when the oracle accepts
    the body and with a non-closed filler otherwise. *)
Module BornBz.

Definition mvp_bz_X : term :=
  tApp (mkBindAnn nAnon Relevant) sProp sProp (tRel 0) (tRel 0) (tRel 0) (tRel 0).

(** [ua] (run 176, BZUA): also develop under [tUpA] and see through a
    [tUpA] wrapping the developed head λ of a β-redex ([tUpA] is
    transparent in the model).  [ua = false] is the run 163 development. *)
Definition mvp_ua_head (ua : bool) (f : term) : term :=
  if ua then match f with tUpA _ _ l => l | _ => f end else f.

(** [dl] (run 180, key 31): a local delta lookup, [tConst c u] is
    replaced by [b] when [dl c u = Some b] ([dl] must preserve the
    denotation, see [mvp_bzdevd_sound]).  [mvp_bzdevg] is the instance at
    the lookup that never fires. *)
Fixpoint mvp_bzdevd (dl : kername -> Instance.t -> option term) (ua : bool) (xk : list term -> term -> term -> term -> bool) (D : list term) (t : term)
  {struct t} : option term :=
  match t with
  | tLetIn na s b B u T =>
    match mvp_bzdevd dl ua xk D b, mvp_bzdevd dl ua xk D B with
    | Some b', Some B' =>
      match mvp_bzdevd dl ua xk ((if xk D mvp_bz_X b' B' then B' else tRel 0) :: D) u with
      | Some u' => Some (subst1 b' 0 u')
      | None => None
      end
    | _, _ => None
    end
  | tUpA T s' f =>
    if ua then match mvp_bzdevd dl ua xk D f with Some f' => Some (tUpA T s' f') | None => None end
    else Some t
  | tUp s s' x =>
    match mvp_bzdevd dl ua xk D x with Some x' => Some (tUp s s' x') | None => None end
  | tInd ind u args =>
    match (fix go (l : list term) : option (list term) :=
             match l with
             | [] => Some []
             | a :: l => match mvp_bzdevd dl ua xk D a, go l with
                         | Some a', Some l' => Some (a' :: l')
                         | _, _ => None
                         end
             end) args with
    | Some args' => Some (tInd ind u args')
    | None => None
    end
  | tProd na s1 s2 A B =>
    match mvp_bzdevd dl ua xk D A with
    | Some A' => match mvp_bzdevd dl ua xk (A' :: D) B with
                 | Some B' => Some (tProd na s1 s2 A' B')
                 | None => None
                 end
    | None => None
    end
  | tLambda na s1 s2 A B b =>
    match mvp_bzdevd dl ua xk D A with
    | Some A' => match mvp_bzdevd dl ua xk (A' :: D) b with
                 | Some b' => Some (tLambda na s1 s2 A' B b')
                 | None => None
                 end
    | None => None
    end
  | tApp na sA sB A B f x =>
    match mvp_bzdevd dl ua xk D f, mvp_bzdevd dl ua xk D x with
    | Some f', Some x' =>
      match mvp_ua_head ua f' with
      | tLambda _ _ s2 A1 _ body =>
        if Sort.is_propositional sB then None
        else if Sort.is_propositional s2 then None
        else if xk D (tApp na sA sB A B f' x') x' A1 then Some (subst1 x' 0 body)
        else None
      | _ => Some (tApp na sA sB A B f' x')
      end
    | _, _ => None
    end
  | tConst c u => match dl c u with Some b => Some b | None => Some t end
  | _ => Some t
  end.

Abbreviation mvp_bzdevg := (mvp_bzdevd (fun _ _ => None)).
Abbreviation mvp_bzdev := (mvp_bzdevg false).

(** [n] rounds of the development (run 180): a constant unfolded by [dl]
    or a λ substituted into a head variable can create new redexes. *)
Fixpoint mvp_bzdevn dl ua xk (n : nat) (D : list term) (t : term) : option term :=
  match n with
  | 0 => Some t
  | S n => match mvp_bzdevd dl ua xk D t with Some t' => mvp_bzdevn dl ua xk n D t' | None => None end
  end.

(** Both sides developed agree up to the outer lifts. *)
(** Run 180: the final comparison [eqf] of the developed sides is a
    parameter ([mvp_bzeq], equality up to the outer lifts, is the old one). *)
Definition mvp_bzeq (D : list term) (a b : term) : bool :=
  NestedMvpIContainer.mvp_strip_up a == NestedMvpIContainer.mvp_strip_up b.
Definition mvp_bzcmpw (eqf : list term -> term -> term -> bool) dl n ua xk (D : list term) (t t' : term) : bool :=
  match mvp_bzdevn dl ua xk n D t, mvp_bzdevn dl ua xk n D t' with
  | Some a, Some b => eqf D a b
  | _, _ => false
  end.
Abbreviation mvp_bzcmpg := (mvp_bzcmpw mvp_bzeq (fun _ _ => None) 1).
Abbreviation mvp_bzcmp := (mvp_bzcmpg false).

(** Run 180: the deep normal form forgetting what the model ignores (the
    lifts [tUp]/[tUpA] everywhere and the binder names). *)
Abbreviation bz_anon na := (mkBindAnn nAnon na.(binder_relevance)).
Fixpoint mvp_dnorm (t : term) : term :=
  match t with
  | tUp _ _ a => mvp_dnorm a
  | tUpA _ _ a => mvp_dnorm a
  | tProd na s1 s2 A B => tProd (bz_anon na) s1 s2 (mvp_dnorm A) (mvp_dnorm B)
  | tLambda na s1 s2 A B b => tLambda (bz_anon na) s1 s2 (mvp_dnorm A) (mvp_dnorm B) (mvp_dnorm b)
  | tLetIn na s b B u T => tLetIn (bz_anon na) s (mvp_dnorm b) (mvp_dnorm B) (mvp_dnorm u) (mvp_dnorm T)
  | tApp na sA sB A B f x => tApp (bz_anon na) sA sB (mvp_dnorm A) (mvp_dnorm B) (mvp_dnorm f) (mvp_dnorm x)
  | tInd ind u args => tInd ind u (map mvp_dnorm args)
  | tConstruct ind k u args => tConstruct ind k u (map mvp_dnorm args)
  | _ => t
  end.

(** Run 180: closed type comparison: equal up to the outer lifts, or equal
    in deep normal form after [n] closed developments with the delta
    lookup [dl] (no β: the open oracle is empty). *)
Definition mvp_dteq dl (n : nat) (B A : term) : bool :=
  if NestedMvpIContainer.mvp_strip_up B == NestedMvpIContainer.mvp_strip_up A then true else
  match mvp_bzdevn dl true (fun _ _ _ _ => false) n [] B, mvp_bzdevn dl true (fun _ _ _ _ => false) n [] A with
  | Some b, Some a => mvp_dnorm b == mvp_dnorm a
  | _, _ => false
  end.


Section Sound.
Context (g : genv) (v : valuation) (junk : nat -> ZFSet).
Definition bz_mem (D : list term) (γ : nat -> ZFSet) : SProp :=
  forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g v junk B.

Lemma bz_mem_cons D γ A a : bz_mem D γ -> a ∈ interp g v γ A -> bz_mem (A :: D) (scons a γ).
Proof.
  intros m ha [|i] B h hB; cbn in h.
  - injection h as <-. exact (GR.interp_closed0_mem g v _ γ junk a (mvp_wfu_wfm 0 _ hB) ha).
  - exact (m i B h hB).
Qed.

Lemma bz_mem_fill D γ a : bz_mem D γ -> bz_mem (tRel 0 :: D) (scons a γ).
Proof.
  intros m [|i] B h hB; cbn in h.
  - injection h as <-. discriminate.
  - exact (m i B h hB).
Qed.

Lemma interp_subst1_scons γ x b :
  interp g v γ (subst1 x 0 b) ≡ interp g v (scons (interp g v γ x) γ) b.
Proof.
  refine (trans (interp_subst g v [x] 0 b γ) _). apply interp_ext. intros [|i]; rw /subst_env /=; [reflexivity|]. destruct i; reflexivity.
Qed.

Lemma interp_ua_head γ ua f : interp g v γ (mvp_ua_head ua f) ≡ interp g v γ f.
Proof. destruct ua; [destruct f; reflexivity|reflexivity]. Qed.

(** Run 180: the invariant [M] on the context and the environment, kept
    by the binders the development goes under ([bz_mem] is the old one;
    run 180 adds the parameter part of the environment). *)
Section Inv.
Context (M : list term -> (nat -> ZFSet) -> SProp)
  (hMcons : forall D γ A a, M D γ -> a ∈ interp g v γ A -> M (A :: D) (scons a γ))
  (hMfill : forall D γ a, M D γ -> M (tRel 0 :: D) (scons a γ)).
Context (xk : list term -> term -> term -> term -> bool).

Hypothesis hx : forall D γ X x A, (mvp_is_app X = true -> M D γ) ->
  xk D X x A = true -> interp g v γ x ∈ interp g v γ A.

(** Run 180: the development with a delta lookup [dl] and its rounds. *)
Section Dl.
Context (dl : kername -> Instance.t -> option term).
Hypothesis hdl : forall c u b γ, dl c u = Some b -> interp g v γ (tConst c u) ≡ interp g v γ b.

Lemma mvp_bzdevd_upa ua D T s f t' : mvp_bzdevd dl ua xk D (tUpA T s f) = Some t' ->
  sum (sigT (fun f' => prod (mvp_bzdevd dl ua xk D f = Some f') (t' = tUpA T s f'))) (t' = tUpA T s f).
Proof.
  cbn [mvp_bzdevd]. destruct ua.
  - destruct (mvp_bzdevd dl true xk D f) as [f'|]; [|intros hh; discriminate hh].
    intros hh; injection hh as <-. left. exists f'. split; reflexivity.
  - intros hh; injection hh as <-. right. reflexivity.
Qed.

Lemma mvp_bzdevd_sound (ua : bool) : forall t D γ t', M D γ -> mvp_bzdevd dl ua xk D t = Some t' ->
  interp g v γ t ≡ interp g v γ t'.
Proof.
  fix IH 1. intros t; destruct t; intros D γ t' m h;
    try (cbn [mvp_bzdevd] in h; injection h as <-; reflexivity).
  - (* tUp *)
    cbn [mvp_bzdevd] in h. move: h. destruct (mvp_bzdevd dl ua xk D t) as [x'|] eqn:e; [|intros hh; discriminate hh]. intros hh; injection hh as <-.
    exact (IH t D γ x' m e).
  - (* tProd *)
    cbn [mvp_bzdevd] in h. move: h. destruct (mvp_bzdevd dl ua xk D t1) as [A'|] eqn:e1; [|intros hh; discriminate hh].
    destruct (mvp_bzdevd dl ua xk (A' :: D) t2) as [B'|] eqn:e2; [|intros hh; discriminate hh]. intros hh; injection hh as <-.
    have eA := IH t1 D γ A' m e1.
    cbn [interp]. destruct (Sort.is_propositional sB).
    + apply propPi_ext; [exact eA|]. intros a ha.
      exact (IH t2 _ _ B' (hMcons D γ A' a m (transpS (fun X => a ∈ X) eA ha)) e2).
    + apply setPi_ext; [exact eA|]. intros a ha.
      exact (IH t2 _ _ B' (hMcons D γ A' a m (transpS (fun X => a ∈ X) eA ha)) e2).
  - (* tLambda *)
    cbn [mvp_bzdevd] in h. move: h. destruct (mvp_bzdevd dl ua xk D t1) as [A'|] eqn:e1; [|intros hh; discriminate hh].
    destruct (mvp_bzdevd dl ua xk (A' :: D) t3) as [b'|] eqn:e2; [|intros hh; discriminate hh]. intros hh; injection hh as <-.
    have eA := IH t1 D γ A' m e1.
    cbn [interp]. destruct (Sort.is_propositional sB); [reflexivity|].
    apply lam_ext; [exact eA|]. intros a ha.
    exact (IH t3 _ _ b' (hMcons D γ A' a m (transpS (fun X => a ∈ X) eA ha)) e2).
  - (* tLetIn *)
    cbn [mvp_bzdevd] in h. move: h. destruct (mvp_bzdevd dl ua xk D t1) as [b'|] eqn:e1; [|intros hh; discriminate hh].
    destruct (mvp_bzdevd dl ua xk D t2) as [B'|] eqn:e2; [|intros hh; discriminate hh].
    have eb := IH t1 D γ b' m e1.
    destruct (mvp_bzdevd dl ua xk _ t3) as [u'|] eqn:e3; [|intros hh; discriminate hh]. intros hh; injection hh as <-.
    cbn [interp]. refine (trans _ (sym (interp_subst1_scons γ b' u'))).
    assert (m3 : M ((if xk D mvp_bz_X b' B' then B' else tRel 0) :: D) (scons (interp g v γ t1) γ)).
    { destruct (xk D mvp_bz_X b' B') eqn:hk.
      + apply hMcons; [exact m|].
        exact (transpS (fun X => X ∈ interp g v γ B') (sym eb) (hx D γ mvp_bz_X b' B' (fun _ => m) hk)).
      + exact (hMfill D γ _ m). }
    refine (trans (IH t3 _ (scons (interp g v γ t1) γ) u' m3 e3) _).
    apply interp_ext. intros [|i]; [exact eb|reflexivity].
  - (* tApp *)
    cbn [mvp_bzdevd] in h. move: h. destruct (mvp_bzdevd dl ua xk D t3) as [f'|] eqn:e1; [|intros hh; discriminate hh].
    destruct (mvp_bzdevd dl ua xk D t4) as [x'|] eqn:e2; [|intros hh; discriminate hh].
    have ef := IH t3 D γ f' m e1. have ex := IH t4 D γ x' m e2.
    have eu := interp_ua_head γ ua f'.
    destruct (mvp_ua_head ua f') as [| | | | | |na1 s1 s2 A1 B1 body| | | | | | | | | | | | |] eqn:hf';
      try (intros hh; injection hh as <-; cbn [interp]; destruct (Sort.is_propositional sB); [reflexivity|];
           apply fequal2; [exact ef|exact ex]).
    destruct (Sort.is_propositional sB) eqn:hsB; [discriminate|].
    destruct (Sort.is_propositional s2) eqn:hs2; [discriminate|].
    destruct (xk D _ x' A1) eqn:hk; [|intros hh; discriminate hh]. intros hh; injection hh as <-.
    have hm := hx D γ _ x' A1 (fun _ => m) hk.
    cbn [interp]. rw hsB. refine (trans (fequal2 app (trans ef (sym eu)) ex) _). cbn [interp]. rw hs2.
    refine (trans (app_lam _ _ _ hm) _). exact (sym (interp_subst1_scons γ x' body)).
  - (* tConst *)
    cbn [mvp_bzdevd] in h. move: h. destruct (dl k ui) as [b|] eqn:e; intros hh; injection hh as <-;
      [exact (hdl k ui b γ e)|reflexivity].
  - (* tInd *)
    cbn [mvp_bzdevd] in h. move: h.
    match goal with |- context [match ?F with Some _ => _ | None => _ end] => destruct F as [l'|] eqn:e; [|intros hh; discriminate hh] end.
    intros hh; injection hh as <-. cbn [interp]. apply fequal.
    revert l' e. revert args. fix IHl 1. intros [|a l] l' e; cbn in e.
    + injection e as <-. reflexivity.
    + move: e. destruct (mvp_bzdevd dl ua xk D a) as [a'|] eqn:ea; [|intros hh; discriminate hh].
      match goal with |- context [match ?F with Some _ => _ | None => _ end] => destruct F as [l1|] eqn:el; [|intros hh; discriminate hh] end.
      intros hh; injection hh as <-. cbn [map]. apply fequal2; [exact (IH a D γ a' m ea)|exact (IHl l l1 el)].
  - (* tUpA *)
    match type of h with mvp_bzdevd _ _ _ _ (tUpA ?T ?s1 ?f) = _ =>
      destruct (mvp_bzdevd_upa ua D T s1 f t' h) as [[f' [e ->]]| ->]; [|reflexivity];
      exact (IH f D γ f' m e) end.
Qed.

Lemma mvp_bzdevn_sound ua : forall n t D γ t', M D γ -> mvp_bzdevn dl ua xk n D t = Some t' ->
  interp g v γ t ≡ interp g v γ t'.
Proof.
  intros n; induction n as [|n IHn]; intros t D γ t' m h; cbn [mvp_bzdevn] in h.
  - injection h as <-. reflexivity.
  - move: h. destruct (mvp_bzdevd dl ua xk D t) as [t1|] eqn:e; [|intros hh; discriminate hh]. intros h.
    exact (trans (mvp_bzdevd_sound ua t D γ t1 m e) (IHn t1 D γ t' m h)).
Qed.

Lemma mvp_bzcmpw_sound eqf n ua D γ t t' : M D γ ->
  (forall a b, eqf D a b = true -> interp g v γ a ≡ interp g v γ b) ->
  mvp_bzcmpw eqf dl n ua xk D t t' = true -> interp g v γ t ≡ interp g v γ t'.
Proof.
  intros m heq. rw /mvp_bzcmpw.
  destruct (mvp_bzdevn dl ua xk n D t) as [a|] eqn:e1; [|intros hh; discriminate hh].
  destruct (mvp_bzdevn dl ua xk n D t') as [b|] eqn:e2; [|intros hh; discriminate hh]. intros h.
  exact (trans (mvp_bzdevn_sound ua n t D γ a m e1) (trans (heq a b h) (sym (mvp_bzdevn_sound ua n t' D γ b m e2)))).
Qed.

End Dl.
End Inv.

Lemma bz_nodl c u b γ : (fun (_ : kername) (_ : Instance.t) => @None term) c u = Some b ->
  interp g v γ (tConst c u) ≡ interp g v γ b.
Proof. intros h; discriminate h. Qed.

Lemma mvp_bzeq_sound D γ a b : mvp_bzeq D a b = true -> interp g v γ a ≡ interp g v γ b.
Proof.
  rw /mvp_bzeq. destruct (eqb_spec (NestedMvpIContainer.mvp_strip_up a) (NestedMvpIContainer.mvp_strip_up b)) as [he|];
    [|discriminate]. intros _.
  rw -(GR.interp_strip_up g v γ a) -(GR.interp_strip_up g v γ b) he. reflexivity.
Qed.

Lemma interp_dnorm : forall t γ, interp g v γ (mvp_dnorm t) ≡ interp g v γ t.
Proof.
  fix IH 1. intros t; destruct t as [| | | |s1 s1' y|na s1 s2 A B|na s1 s2 A B b|na s b B u T|na sA sB A B f x| |ind u args|ind k u args| | | | | |T s1 y| |];
    intros γ; try reflexivity; cbn [mvp_dnorm interp].
  - exact (IH y γ).
  - destruct (Sort.is_propositional s2).
    + apply propPi_ext; [exact (IH A γ)|]. intros a _. exact (IH B _).
    + apply setPi_ext; [exact (IH A γ)|]. intros a _. exact (IH B _).
  - destruct (Sort.is_propositional s2); [reflexivity|].
    apply lam_ext; [exact (IH A γ)|]. intros a _. exact (IH b _).
  - refine (trans (IH u _) _). apply interp_ext. intros [|i]; [exact (IH b γ)|reflexivity].
  - destruct (Sort.is_propositional sB); [reflexivity|]. apply fequal2; [exact (IH f γ)|exact (IH x γ)].
  - apply fequal. induction args as [|a l IHl]; [reflexivity|]. cbn [map]. apply fequal2; [exact (IH a γ)|exact IHl].
  - apply fequal. induction args as [|a l IHl]; [reflexivity|]. cbn [map]. apply fequal2; [exact (IH a γ)|exact IHl].
  - exact (IH y γ).
Qed.

Lemma mvp_dteq_sound dl (hdl : forall c u b γ, dl c u = Some b -> interp g v γ (tConst c u) ≡ interp g v γ b)
  n B A γ : mvp_dteq dl n B A = true -> interp g v γ B ≡ interp g v γ A.
Proof.
  rw /mvp_dteq. destruct (eqb_spec (NestedMvpIContainer.mvp_strip_up B) (NestedMvpIContainer.mvp_strip_up A)) as [he|_].
  { intros _. rw -(GR.interp_strip_up g v γ B) -(GR.interp_strip_up g v γ A) he. reflexivity. }
  assert (m0 : bz_mem [] γ) by (intros [|i] T hT; discriminate hT).
  assert (hx0 : forall D γ X x A, (mvp_is_app X = true -> bz_mem D γ) ->
    (fun _ _ _ _ => false) D X x A = true -> interp g v γ x ∈ interp g v γ A) by (intros ? ? ? ? ? _ hh; discriminate hh).
  destruct (mvp_bzdevn dl true _ n [] B) as [b|] eqn:eb; [|intros hh; discriminate hh].
  destruct (mvp_bzdevn dl true _ n [] A) as [a|] eqn:ea; [|intros hh; discriminate hh].
  destruct (eqb_spec (mvp_dnorm b) (mvp_dnorm a)) as [he|_]; [intros _|intros hh; discriminate hh].
  refine (trans (mvp_bzdevn_sound _ bz_mem_cons bz_mem_fill _ hx0 dl hdl true n B [] γ b m0 eb) _).
  refine (trans (sym (interp_dnorm b γ)) _). rw he. refine (trans (interp_dnorm a γ) _).
  exact (sym (mvp_bzdevn_sound _ bz_mem_cons bz_mem_fill _ hx0 dl hdl true n A [] γ a m0 ea)).
Qed.

Section Old.
Context (xk : list term -> term -> term -> term -> bool).
Hypothesis hx : forall D γ X x A, (mvp_is_app X = true -> bz_mem D γ) ->
  xk D X x A = true -> interp g v γ x ∈ interp g v γ A.

Lemma mvp_bzdevg_sound (ua : bool) : forall t D γ t', bz_mem D γ -> mvp_bzdevg ua xk D t = Some t' ->
  interp g v γ t ≡ interp g v γ t'.
Proof. exact (mvp_bzdevd_sound _ bz_mem_cons bz_mem_fill _ hx _ bz_nodl ua). Qed.

Lemma mvp_bzdev_sound : forall t D γ t', bz_mem D γ -> mvp_bzdev xk D t = Some t' ->
  interp g v γ t ≡ interp g v γ t'.
Proof. exact (mvp_bzdevg_sound false). Qed.

Lemma mvp_bzcmpg_sound ua D γ t t' : bz_mem D γ -> mvp_bzcmpg ua xk D t t' = true ->
  interp g v γ t ≡ interp g v γ t'.
Proof. intros m. exact (mvp_bzcmpw_sound _ bz_mem_cons bz_mem_fill _ hx _ bz_nodl mvp_bzeq 1 ua D γ t t' m (mvp_bzeq_sound D γ)). Qed.

Lemma mvp_bzcmp_sound D γ t t' : bz_mem D γ -> mvp_bzcmp xk D t t' = true ->
  interp g v γ t ≡ interp g v γ t'.
Proof. exact (mvp_bzcmpg_sound false D γ t t'). Qed.
End Old.
End Sound.

(** ** Semantic membership for the β guard (run 177, R171 membership class)

    [mvp_memg mo k D x A] checks [x ∈ A] structurally in [x], on top of
    a lower checker [k]: transparent [tUp]/[tUpA] on [x] (an up-sort
    [tUp s1 s2 y] against [Sort s] goes through [Sort s1] when
    [mo_sk s1 s]), outer ups of [A] stripped, a sort in a larger sort,
    a variable whose (closed) [D] entry transfers to [A] ([mo_teq]),
    a λ against a Π with equal domains ([mo_deq]; the codomain is in
    its sort by [k]), and an inductive in a sort whose arguments are
    checked recursively against the types given by [mo_ik].  The
    oracles are abstract; their soundness is a hypothesis of
    [MemSound].  [mvp_memn n] stacks [n] rounds over the open oracle. *)
Record mvp_memo := {
  mo_sk : sort -> sort -> bool;
  mo_teq : term -> term -> bool;
  mo_deq : term -> term -> bool;
  mo_ik : inductive -> Instance.t -> list term -> option (list term × sort);
  (** run 180: an inductive in a sort read off the context [D] (the
      target at its parameters, sound under the invariant of [MemSound]) *)
  mo_ar : list term -> inductive -> Instance.t -> list term -> sort -> bool }.

Fixpoint mvp_memg (mo : mvp_memo) (k : list term -> term -> term -> bool) (D : list term) (x A : term)
  {struct x} : bool :=
  if k D x A then true else
  match x with
  | tUp s1 _ y =>
    match NestedMvpIContainer.mvp_strip_up A with
    | tSort s => if mo.(mo_sk) s1 s then
                   (if mvp_memg mo k D y (tSort s1) then true
                    else mvp_memg mo k D y (NestedMvpIContainer.mvp_strip_up A))
                 else mvp_memg mo k D y (NestedMvpIContainer.mvp_strip_up A)
    | A0 => mvp_memg mo k D y A0
    end
  | tUpA _ _ y => mvp_memg mo k D y (NestedMvpIContainer.mvp_strip_up A)
  | tSort sy =>
    match NestedMvpIContainer.mvp_strip_up A with
    | tSort s => mo.(mo_sk) (Sort.super sy) s
    | _ => false
    end
  | tRel i =>
    match nth_error D i with
    | Some B => if mvp_wfu 0 B then mo.(mo_teq) B (NestedMvpIContainer.mvp_strip_up A) else false
    | None => false
    end
  | tLambda _ _ s2 A1 _ b =>
    match NestedMvpIContainer.mvp_strip_up A with
    | tProd _ _ t2 A2 B2 =>
      if Sort.is_propositional s2 then false
      else if Sort.is_propositional t2 then false
      else if mo.(mo_deq) A1 A2 then
        (if k (A1 :: D) B2 (tSort t2) then mvp_memg mo k (A1 :: D) b B2 else false)
      else false
    | _ => false
    end
  | tInd ind u args =>
    match NestedMvpIContainer.mvp_strip_up A with
    | tSort s =>
      if match mo.(mo_ik) ind u args with
      | Some (Ts, s0) =>
        if mo.(mo_sk) s0 s then
          (fix go (l Ts : list term) : bool :=
             match l, Ts with
             | [], [] => true
             | a :: l, T :: Ts => if mvp_memg mo k D a T then go l Ts else false
             | _, _ => true (* run 178: [Ts] may stop before the indices *)
             end) args Ts
        else false
      | None => false
      end then true else mo.(mo_ar) D ind u args s
    | _ => false
    end
  | _ => false
  end.

Definition mvp_mem_base (xk : list term -> term -> term -> term -> bool) (D : list term) (x A : term) : bool :=
  xk D mvp_bz_X x A.

Fixpoint mvp_memn (mo : mvp_memo) (xk : list term -> term -> term -> term -> bool) (n : nat)
  : list term -> term -> term -> bool :=
  match n with
  | 0 => mvp_mem_base xk
  | S n => mvp_memg mo (mvp_memn mo xk n)
  end.

(** The open oracle extended by [n] membership rounds on β/let queries. *)
Definition mvp_xkm (mo : mvp_memo) (n : nat) (xk : list term -> term -> term -> term -> bool)
  (D : list term) (X x A : term) : bool :=
  if xk D X x A then true
  else if mvp_is_app X then mvp_memn mo xk n D x A else false.

Lemma interp_sort_in_super v s : interp_sort v s ∈ interp_sort v (Sort.super s).
Proof.
  unfold interp_sort. rw to_csort_super.
  destruct (Sort.to_csort v s); [apply prop_in_univ|apply prop_in_univ|apply ZFuniv_hierarchy].
Qed.

Lemma bz_if_tf (b : bool) : (if b then true else false) = true -> b = true.
Proof. destruct b; intros h; [reflexivity|discriminate h]. Qed.

Section MemSound.
Context (g : genv) (v : valuation) (junk : nat -> ZFSet) (mo : mvp_memo).
(** Run 180: the invariant [M] ([bz_mem] for the old oracles). *)
Context (M : list term -> (nat -> ZFSet) -> SProp)
  (hMcons : forall D γ A a, M D γ -> a ∈ interp g v γ A -> M (A :: D) (scons a γ))
  (hMlook : forall D γ i B, M D γ -> nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g v junk B).

Hypothesis hsk : forall s s' X, mo.(mo_sk) s s' = true -> X ∈ interp_sort v s -> X ∈ interp_sort v s'.
Hypothesis hteq : forall B A γ X, mo.(mo_teq) B A = true -> mvp_wfu 0 B = true ->
  X ∈ interp g v junk B -> X ∈ interp g v γ A.
Hypothesis hdeq : forall A A' γ, mo.(mo_deq) A A' = true -> interp g v γ A ≡ interp g v γ A'.
Hypothesis hik : forall ind u args Ts s0 γ, mo.(mo_ik) ind u args = Some (Ts, s0) ->
  (forall n a T, nth_error args n = Some a -> nth_error Ts n = Some T -> interp g v γ a ∈ interp g v γ T) ->
  interp g v γ (tInd ind u args) ∈ interp_sort v s0.
Hypothesis har : forall D γ ind u args s, M D γ -> mo.(mo_ar) D ind u args s = true ->
  interp g v γ (tInd ind u args) ∈ interp_sort v s.

Lemma mvp_memg_sound (k : list term -> term -> term -> bool)
  (hk : forall D γ x A, M D γ -> k D x A = true -> interp g v γ x ∈ interp g v γ A) :
  forall x D γ A, M D γ -> mvp_memg mo k D x A = true -> interp g v γ x ∈ interp g v γ A.
Proof.
  fix IH 1. intros x D γ A m.
  assert (hs : forall Y, Y ∈ interp g v γ (NestedMvpIContainer.mvp_strip_up A) -> Y ∈ interp g v γ A).
  { intros Y. rw (GR.interp_strip_up g v γ A). exact (fun h => h). }
  cbn [mvp_memg]. destruct (k D x A) eqn:ek; [intros _; exact (hk D γ x A m ek)|].
  destruct x as [n| | |sy|s1 s1' y| |na s1 s2 A1 B1 b| | | |ind ui args | | | | | | |T sA y| |]; cbn [mvp_memg]; rw ?ek; cbv beta iota; try (intros hh; cbv beta iota in hh; discriminate hh).
  - (* tRel *)
    destruct (nth_error D n) as [B|] eqn:eB; [|intros hh; cbv beta iota in hh; discriminate hh].
    destruct (mvp_wfu 0 B) eqn:wB; [|intros hh; cbv beta iota in hh; discriminate hh].
    intros hh. apply hs. exact (hteq _ _ γ _ hh wB (hMlook D γ n B m eB wB)).
  - (* tSort *)
    destruct (NestedMvpIContainer.mvp_strip_up A) eqn:eA; try (intros hh; cbv beta iota in hh; discriminate hh).
    intros hh. apply hs. exact (hsk _ _ _ hh (interp_sort_in_super v _)).
  - (* tUp *)
    destruct (NestedMvpIContainer.mvp_strip_up A) as [| | |s | | | | | | | | | | | | | | | |] eqn:eA;
      try (intros hh; apply hs; exact (IH y D γ _ m hh)).
    destruct (mo_sk mo s1 s) eqn:es; [|intros hh; apply hs; exact (IH y D γ _ m hh)].
    destruct (mvp_memg mo k D y (tSort s1)) eqn:ey; [|intros hh; apply hs; exact (IH y D γ _ m hh)].
    intros _. apply hs. exact (hsk _ _ _ es (IH y D γ _ m ey)).
  - (* tLambda *)
    destruct (NestedMvpIContainer.mvp_strip_up A) as [| | | | |na' t1 t2 A2 B2 | | | | | | | | | | | | | |] eqn:eA;
      try (intros hh; cbv beta iota in hh; discriminate hh).
    destruct (Sort.is_propositional s2) eqn:p2; [intros hh; cbv beta iota in hh; discriminate hh|].
    destruct (Sort.is_propositional t2) eqn:q2; [intros hh; cbv beta iota in hh; discriminate hh|].
    destruct (mo_deq mo A1 A2) eqn:ed; [|intros hh; cbv beta iota in hh; discriminate hh].
    destruct (k (A1 :: D) B2 (tSort t2)) eqn:kB; [|intros hh; cbv beta iota in hh; discriminate hh].
    intros hh. apply hs. cbn. rw p2 q2.
    have eD := hdeq _ _ γ ed. destruct eD.
    apply lam_in_pi.
    + intros a ha. apply lvl_product_cod; [exact q2|].
      exact (hk _ _ _ _ (hMcons D γ A1 a m ha) kB).
    + intros a ha. exact (IH b _ _ _ (hMcons D γ A1 a m ha) hh).
  - (* tInd *)
    destruct (NestedMvpIContainer.mvp_strip_up A) as [| | |s | | | | | | | | | | | | | | | |] eqn:eA; try (intros hh; cbv beta iota in hh; discriminate hh).
    destruct (mo_ar mo D ind ui args s) eqn:ear; [intros _; apply hs; exact (har D γ ind ui args s m ear)|].
    destruct (mo_ik mo ind ui args) as [[Ts s0]|] eqn:ei; [|intros hh; cbv beta iota in hh; discriminate hh].
    destruct (mo_sk mo s0 s) eqn:es; [|intros hh; cbv beta iota in hh; discriminate hh].
    intros hh. apply bz_if_tf in hh. apply hs. refine (hsk _ _ _ es (hik _ _ _ _ _ γ ei _)).
    clear ei es eA hs ek ear. revert Ts hh. induction args as [|a args IHa]; intros [|T Ts] hh.
    1,2: intros [|n] ? ? h; discriminate h.
    + intros n ? ? _ h; destruct n; discriminate h.
    + destruct (mvp_memg mo k D a T) eqn:ea; [|discriminate hh].
      intros [|n] a' T' h1 h2.
      * injection h1 as <-; injection h2 as <-. exact (IH a D γ T m ea).
      * exact (IHa Ts hh n a' T' h1 h2).
  - (* tUpA *)
    intros hh. apply hs. exact (IH y D γ _ m hh).
Qed.

Lemma mvp_memn_sound (xk : list term -> term -> term -> term -> bool)
  (hx : forall D γ X x A, (mvp_is_app X = true -> M D γ) ->
     xk D X x A = true -> interp g v γ x ∈ interp g v γ A) :
  forall n D γ x A, M D γ -> mvp_memn mo xk n D x A = true -> interp g v γ x ∈ interp g v γ A.
Proof.
  induction n as [|n IHn]; intros D γ x A m.
  - exact (hx D γ mvp_bz_X x A (fun _ => m)).
  - exact (mvp_memg_sound _ IHn x D γ A m).
Qed.

Lemma mvp_xkm_sound (n : nat) (xk : list term -> term -> term -> term -> bool)
  (hx : forall D γ X x A, (mvp_is_app X = true -> M D γ) ->
     xk D X x A = true -> interp g v γ x ∈ interp g v γ A) :
  forall D γ X x A, (mvp_is_app X = true -> M D γ) ->
     mvp_xkm mo n xk D X x A = true -> interp g v γ x ∈ interp g v γ A.
Proof.
  intros D γ X x A m. rw /mvp_xkm. destruct (xk D X x A) eqn:e; [intros _; exact (hx D γ X x A m e)|].
  destruct (mvp_is_app X) eqn:ea; [|intros hh; cbv beta iota in hh; discriminate hh].
  exact (mvp_memn_sound xk hx n D γ x A (m eq_refl)).
Qed.
End MemSound.
End BornBz.

(** ** The run 177 membership oracles of the born keys

    Sort cumulativity: equal sorts, or closed sorts certified by the
    universe oracle; a variable's closed type and a λ's domain compared
    up to outer ups; no inductive telescope yet ([mo_ik] is [None]). *)
Definition born_memogw {orc : NestedMvpInfer.mvp_orc} (teq : term -> term -> bool)
  (ar : list term -> inductive -> Instance.t -> list term -> sort -> bool)
  (ik : inductive -> Instance.t -> list term -> option (list term × sort)) : BornBz.mvp_memo := {|
  BornBz.mo_sk := fun s s' => if s == s' then true
                  else if closedu_sort 0 s then (if closedu_sort 0 s' then NestedMvpInfer.mvp_upb s s' else false)
                  else false;
  BornBz.mo_teq := teq;
  BornBz.mo_deq := teq;
  BornBz.mo_ik := ik;
  BornBz.mo_ar := ar |}.

(** Run 180: [born_memogw] takes the type comparison [teq] and the
    context-reading arm [ar]; [born_memog] is the run 178 instance. *)
Abbreviation born_memog := (born_memogw
  (fun B A => NestedMvpIContainer.mvp_strip_up B == NestedMvpIContainer.mvp_strip_up A)
  (fun _ _ _ _ _ => false)).

Abbreviation born_memo := (born_memog (fun _ _ _ => None)).

Lemma interp_sort_closedu_nil v s : closedu_sort 0 s ->
  interp_sort (subst_instance_valuation [] v) s = interp_sort v s.
Proof.
  intros hc. rw /interp_sort -subst_instance_sort_val' (closedu_subst_instance_univ [] s hc). reflexivity.
Qed.

Section BornMemo.
Context {cf : checker_flags} {orc : NestedMvpInfer.mvp_orc} (Σt : global_env)
  (hup : NestedMvpInfer.mvp_up_sound (global_constraints Σt))
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ))) (g : genv) (junk : nat -> ZFSet).

Lemma born_memo_sk teq ar ik s s' X : BornBz.mo_sk (born_memogw teq ar ik) s s' = true ->
  X ∈ interp_sort (subst_instance_valuation [] v) s -> X ∈ interp_sort (subst_instance_valuation [] v) s'.
Proof.
  cbn. destruct (eqb_spec s s') as [<-|_]; [intros _ h; exact h|].
  destruct (closedu_sort 0 s) eqn:c1; [|intros hh; discriminate hh].
  destruct (closedu_sort 0 s') eqn:c2; [|intros hh; discriminate hh].
  intros e. rw (interp_sort_closedu_nil v s c1) (interp_sort_closedu_nil v s' c2).
  exact (interp_sort_leq _ v s s' X valid (NestedMvpInfer.mvp_up_sound_ext (Σt, φ) hup s s' e)).
Qed.

(** Run 180: the type comparisons of [born_memogw teq] are sound once
    [teq] preserves denotations. *)
Section Teq.
Context (teq : term -> term -> bool)
  (ht : forall B A γ, teq B A = true -> interp g (subst_instance_valuation [] v) γ B ≡ interp g (subst_instance_valuation [] v) γ A)
  (ar : list term -> inductive -> Instance.t -> list term -> sort -> bool)
  (ik : inductive -> Instance.t -> list term -> option (list term × sort)).

Lemma born_memo_teqw B A γ X : BornBz.mo_teq (born_memogw teq ar ik) B A = true -> mvp_wfu 0 B = true ->
  X ∈ interp g (subst_instance_valuation [] v) junk B -> X ∈ interp g (subst_instance_valuation [] v) γ A.
Proof.
  cbn. intros e hB h.
  have h1 := GR.interp_closed0_mem g _ _ junk γ X (mvp_wfu_wfm 0 _ hB) h.
  exact (transpS (fun S => X ∈ S) (ht B A γ e) h1).
Qed.

Lemma born_memo_deqw A A' γ : BornBz.mo_deq (born_memogw teq ar ik) A A' = true ->
  interp g (subst_instance_valuation [] v) γ A ≡ interp g (subst_instance_valuation [] v) γ A'.
Proof. cbn. exact (ht A A' γ). Qed.
End Teq.

Lemma born_strip_teq B A γ : (NestedMvpIContainer.mvp_strip_up B == NestedMvpIContainer.mvp_strip_up A) = true ->
  interp g (subst_instance_valuation [] v) γ B ≡ interp g (subst_instance_valuation [] v) γ A.
Proof.
  intros e. rw -(GR.interp_strip_up g _ γ A) -(GR.interp_strip_up g _ γ B).
  apply eqb_eq in e. rw e. reflexivity.
Qed.

Lemma born_memo_teq B A γ X : BornBz.mo_teq born_memo B A = true -> mvp_wfu 0 B = true ->
  X ∈ interp g (subst_instance_valuation [] v) junk B -> X ∈ interp g (subst_instance_valuation [] v) γ A.
Proof. exact (born_memo_teqw _ born_strip_teq _ _ B A γ X). Qed.

Lemma born_memo_deq A A' γ : BornBz.mo_deq born_memo A A' = true ->
  interp g (subst_instance_valuation [] v) γ A ≡ interp g (subst_instance_valuation [] v) γ A'.
Proof. exact (born_memo_deqw _ born_strip_teq _ _ A A' γ). Qed.

Lemma born_memo_ik ind u args Ts s0 γ : BornBz.mo_ik born_memo ind u args = Some (Ts, s0) ->
  (forall n a T, nth_error args n = Some a -> nth_error Ts n = Some T ->
     interp g (subst_instance_valuation [] v) γ a ∈ interp g (subst_instance_valuation [] v) γ T) ->
  interp g (subst_instance_valuation [] v) γ (tInd ind u args) ∈ interp_sort (subst_instance_valuation [] v) s0.
Proof. intros hh; discriminate hh. Qed.

(** The open oracle extended by [n] sound membership rounds, for any
    sound inductive oracle [ik] (run 178). *)
Lemma born_xkmg_sound ik
  (hik : forall ind u args Ts s0 γ, ik ind u args = Some (Ts, s0) ->
     (forall n a T, nth_error args n = Some a -> nth_error Ts n = Some T ->
        interp g (subst_instance_valuation [] v) γ a ∈ interp g (subst_instance_valuation [] v) γ T) ->
     interp g (subst_instance_valuation [] v) γ (tInd ind u args) ∈ interp_sort (subst_instance_valuation [] v) s0)
  n (xk : list term -> term -> term -> term -> bool)
  (hx : forall D γ X x A, (mvp_is_app X = true -> BornBz.bz_mem g (subst_instance_valuation [] v) junk D γ) ->
     xk D X x A = true -> interp g (subst_instance_valuation [] v) γ x ∈ interp g (subst_instance_valuation [] v) γ A) :
  forall D γ X x A, (mvp_is_app X = true -> BornBz.bz_mem g (subst_instance_valuation [] v) junk D γ) ->
     BornBz.mvp_xkm (born_memog ik) n xk D X x A = true ->
     interp g (subst_instance_valuation [] v) γ x ∈ interp g (subst_instance_valuation [] v) γ A.
Proof.
  exact (BornBz.mvp_xkm_sound g _ junk (born_memog ik) (BornBz.bz_mem g _ junk) (BornBz.bz_mem_cons g _ junk)
    (fun D γ i B m e w => m i B e w) (born_memo_sk _ _ ik) born_memo_teq born_memo_deq hik
    (fun D γ ind u args s _ e => match diff_false_true e with end) n xk hx).
Qed.

Lemma born_xkm_sound n (xk : list term -> term -> term -> term -> bool)
  (hx : forall D γ X x A, (mvp_is_app X = true -> BornBz.bz_mem g (subst_instance_valuation [] v) junk D γ) ->
     xk D X x A = true -> interp g (subst_instance_valuation [] v) γ x ∈ interp g (subst_instance_valuation [] v) γ A) :
  forall D γ X x A, (mvp_is_app X = true -> BornBz.bz_mem g (subst_instance_valuation [] v) junk D γ) ->
     BornBz.mvp_xkm born_memo n xk D X x A = true ->
     interp g (subst_instance_valuation [] v) γ x ∈ interp g (subst_instance_valuation [] v) γ A.
Proof.
  exact (born_xkmg_sound _ born_memo_ik n xk hx).
Qed.
End BornMemo.

(** ** Run 178 (a'): the concrete inductive-in-a-sort oracle

    A monomorphic inductive other than the target, at the empty instance,
    whose parameters are assumptions with closed, target-free types: its
    parameter types instantiated by the preceding arguments ([born_pts])
    are checked by the membership rounds; the indices are not needed
    ([ind_sem_sorted] reads the parameters only). *)
Fixpoint born_pts (T : list context_decl) (args pre : list term) : list term :=
  match T, args with
  | d :: T, a :: args => subst0 pre d.(decl_type) :: born_pts T args (a :: pre)
  | _, _ => []
  end.

Fixpoint born_ptsb (tg : kername) (k : nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match d.(decl_body) with
    | Some _ => false
    | None => if wfm (fun _ => true) k d.(decl_type) then
                (if TauCorr.tau_free tg k d.(decl_type) then born_ptsb tg (S k) T else false)
              else false
    end
  end.

Definition born_ik (Σt : global_env) (tg : kername) (ind : inductive) (u : Instance.t) (args : list term)
  : option (list term × sort) :=
  if ind.(inductive_mind) == tg then None else
  match u with
  | [] =>
    match lookup_inductive Σt ind with
    | Some (mdecl, idecl) =>
      match mdecl.(ind_universes) with
      | Monomorphic_ctx =>
        if #|mdecl.(ind_params)| == mdecl.(ind_npars) then
          (if mdecl.(ind_npars) <=? #|args| then
             (if closedu_sort 0 idecl.(ind_sort) then
                (if born_ptsb tg 0 (ptel mdecl) then Some (born_pts (ptel mdecl) args [], idecl.(ind_sort))
                 else None)
              else None)
           else None)
        else None
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.

Lemma born_ptsb_ca tg : forall T k, born_ptsb tg k T = true -> context_assumptions T = #|T|.
Proof.
  induction T as [|d T IH]; intros k hb; [reflexivity|]. cbn in hb |- *.
  destruct (decl_body d); [discriminate hb|].
  destruct (wfm _ _ _); [|discriminate hb]. destruct (TauCorr.tau_free _ _ _); [|discriminate hb].
  rw (IH _ hb). reflexivity.
Qed.

Section BornIk.
Context {cf : checker_flags} {orc : NestedMvpInfer.mvp_orc} (Σt : global_env) {Σ0 : global_env} (wfr : wf Σ0)
  (heq0 : Σ0.(universes) = Σt.(universes)) (gt : genv) (modeled : realized_env_model Σt gt)
  (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ))).

Let g' := tau_target_genv_at gt tg mt caps.
Let w := subst_instance_valuation [] v.

Lemma born_pts_tsat γ : forall T args pre E, born_ptsb tg #|pre| T = true -> #|T| <= #|args| ->
  (forall n, n < #|pre| -> E n ≡ nth n (map (interp g' w γ) pre) ∅) ->
  (forall n a A, nth_error args n = Some a -> nth_error (born_pts T args pre) n = Some A ->
     interp g' w γ a ∈ interp g' w γ A) ->
  tsat gt w T E (map (interp g' w γ) (firstn #|T| args)).
Proof.
  induction T as [|d T IH]; intros args pre E hb hl hE hm; [constructor|].
  destruct args as [|a args]; [cbn in hl; lia|].
  cbn in hb. destruct (decl_body d) eqn:ed; [discriminate hb|].
  destruct (wfm _ _ _) eqn:hw; [|discriminate hb].
  destruct (TauCorr.tau_free _ _ _) eqn:hf; [|discriminate hb].
  cbn [tsat]. rw ed. cbn [firstn map hd tl length]. split.
  - have h0 := hm 0 a _ eq_refl eq_refl.
    refine (transpS (fun Y => _ ∈ Y) _ h0).
    refine (trans (interp_subst_list g' w pre _ γ) _).
    refine (trans (tau_free_interp gt tg mt caps [] v #|pre| _ _ hf) _).
    refine (interp_closed gt w #|pre| _ _ _ (fun _ => true) hw _).
    intros n hn. rw /ctx_env (proj2 (Nat.ltb_lt _ _) hn). exact (sym (hE n hn)).
  - refine (IH args (a :: pre) _ hb ltac:(cbn in hl; lia) _ _).
    + intros [|n] hn; cbn; [reflexivity|]. apply hE. cbn in hn; lia.
    + intros n a' A h1 h2. exact (hm (S n) a' A h1 h2).
Qed.

Lemma born_ik_sound ind u args Ts s0 γ : born_ik Σt tg ind u args = Some (Ts, s0) ->
  (forall n a T, nth_error args n = Some a -> nth_error Ts n = Some T -> interp g' w γ a ∈ interp g' w γ T) ->
  interp g' w γ (tInd ind u args) ∈ interp_sort w s0.
Proof.
  rw /born_ik. destruct (eqb_spec (inductive_mind ind) tg) as [_|hne]; [intros hh; discriminate hh|].
  destruct u as [|l u]; [|intros hh; discriminate hh].
  destruct (lookup_inductive Σt ind) as [[mdecl idecl]|] eqn:el; [|intros hh; discriminate hh].
  destruct (ind_universes mdecl) eqn:eu; [|intros hh; discriminate hh].
  destruct (eqb_spec #|ind_params mdecl| (ind_npars mdecl)) as [hnp|_]; [|intros hh; discriminate hh].
  destruct (Nat.leb_spec (ind_npars mdecl) #|args|) as [hle|_]; [|intros hh; discriminate hh].
  destruct (closedu_sort 0 (ind_sort idecl)) eqn:hcs; [|intros hh; discriminate hh].
  destruct (born_ptsb tg 0 (ptel mdecl)) eqn:hpb; [|intros hh; discriminate hh].
  intros hh. injection hh as <- <-. intros hm.
  have hd : declared_inductive Σt ind mdecl idecl := declared_inductive_from_gen (lookup_inductive_declared _ _ _ _ el).
  have hg := rm_ok _ _ modeled. destruct hg as [_ [hgi _]].
  have hlp : #|ptel mdecl| = ind_npars mdecl by (rw /ptel; rw List.length_rev; exact hnp).
  have hts := born_pts_tsat γ (ptel mdecl) args [] junk hpb ltac:(lia)
    (fun n hn => match Nat.nlt_0_r n hn with end) hm.
  rw hlp -firstn_map in hts.
  set vals := map (interp g' w γ) args.
  have hca : context_assumptions (ind_params mdecl) = ind_npars mdecl.
  { rw -context_assumptions_rev (born_ptsb_ca tg _ 0 hpb). exact hlp. }
  have hpv : #|firstn (ind_npars mdecl) vals| = context_assumptions (ind_params mdecl).
  { rw hca length_firstn /vals length_map. lia. }
  assert (hpf : pars_fit gt mdecl (subst_instance_valuation [] v) vals).
  { rw -(firstn_skipn (ind_npars mdecl) vals). apply pars_fit_intro; [rw hpv; exact hca|exact hts]. }
  have hinst : consistent_instance_ext (Σt, φ) (ind_universes mdecl) [] by (rw eu; reflexivity).
  have e0 : interp g' w γ (tInd ind [] args) = g_ind gt ind [] w vals.
  { cbn [interp]. rw /g' /tau_target_genv_at. cbn [g_ind].
    destruct (eqb_spec (inductive_mind ind) tg) as [x|_]; [contradiction|reflexivity]. }
  rw e0 /w (interp_sort_closedu_nil v _ hcs).
  rw -(closedu_subst_instance_univ [] _ hcs).
  refine (transpS (fun X => X ∈ _) (sym (hgi ind [] [] _ v vals (inst_agree_closed [] v eq_refl))) _).
  destruct (ind_informative_dec idecl) as [inf|ninf].
  - destruct (rm_ind _ _ modeled φ ind mdecl idecl [] v vals hd inf hinst valid hpf) as [e].
    refine (transpS (fun X => X ∈ _) (sym e) _).
    rw -(firstn_skipn (ind_npars mdecl) vals).
    refine (ind_sem_sorted (Σt, φ) gt (rm_closed _ _ modeled) _ mdecl idecl ind [] v _ _ hd hinst valid hpv hts).
    intros ind' mdecl' idecl' k cdecl u' v' pv hd' hk hu hv hps hpv' hf.
    pose proof (instance_valuation_satisfies Σt Σ0 φ _ u' v' wfr heq0 (rm_udecl _ _ modeled _ _ (proj1 hd')) hu hv) as hv'.
    destruct (rm_small _ _ modeled ind' mdecl' idecl' k cdecl _ pv hd' hk hv' hps hpv' hf) as [h]. exact h.
  - destruct (rm_empty _ _ modeled ind mdecl idecl [] v vals hd ninf hpf) as [h]. exact h.
Qed.

Lemma born_xkm_ik_sound junk n (xk : list term -> term -> term -> term -> bool)
  (hup : NestedMvpInfer.mvp_up_sound (global_constraints Σt))
  (hx : forall D γ X x A, (mvp_is_app X = true -> BornBz.bz_mem g' w junk D γ) ->
     xk D X x A = true -> interp g' w γ x ∈ interp g' w γ A) :
  forall D γ X x A, (mvp_is_app X = true -> BornBz.bz_mem g' w junk D γ) ->
     BornBz.mvp_xkm (born_memog (born_ik Σt tg)) n xk D X x A = true -> interp g' w γ x ∈ interp g' w γ A.
Proof.
  exact (born_xkmg_sound Σt hup φ v valid g' junk (born_ik Σt tg) born_ik_sound n xk hx).
Qed.
End BornIk.

Module BornDenMv.

Lemma mvp_bix_order_in d ps cs i : In i cs -> In i (mvp_bix_order d ps cs).
Proof.
  rw /mvp_bix_order. case: (_ <=? _) => //. intros h. apply in_app_iff.
  set (fo := filter _ _). destruct (existsb (Nat.eqb i) fo) eqn:e.
  - left. apply existsb_exists in e as [x [hx ex]]. by apply Nat.eqb_eq in ex as ->.
  - right. apply filter_In. by rw e.
Qed.

Lemma forallb2_nb_type l l' : forallb2 (fun b b' : nested_binder => b.(nb_type) == b'.(nb_type)) l l' ->
  map nb_type l = map nb_type l'.
Proof.
  induction l as [|a l IH] in l' |- *; destruct l' as [|a' l']; cbn; intros h; try discriminate; [reflexivity|].
  move/andP: h => [e h]. destruct (eqb_spec (nb_type a) (nb_type a')) as [ea|]; [|discriminate]. rw ea. f_equal. exact (IH _ h).
Qed.

Section Syn.
Context (tg : kername) (cty : nat -> option nested_binder) (pars : context) (nr d : nat).
Lemma mvp_bixn_kept_length j ps : #|mvp_bixn_kept_b tg cty pars nr d j ps| = #|ps|.
Proof. induction ps as [|a ps IH] in j |- *; cbn; [reflexivity|]. by rw IH. Qed.
Lemma mvp_bixn_binders_length u cs r j prev ps pars' ms :
  mvp_bixn_binders_b tg cty pars nr d u cs r j prev ps pars' = Some ms -> #|ms| = #|mvp_bixn_mvs_b tg cty pars nr d j ps|.
Proof.
  induction ps as [|a ps IH] in j, r, prev, pars', ms |- *; destruct pars' as [|dc pars']; cbn; try congruence;
    try (intros hh; injection hh as <-; reflexivity).
  match goal with |- context [mvp_bixn_mvb_b ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7] => destruct (mvp_bixn_mvb_b a1 a2 a3 a4 a5 a6 a7) end.
  - case e: (mvp_bixn_binders_b _ _ _ _ _ _ _ _ _ _ _ _) => [ms1|]; [|discriminate]. intros hh; injection hh as <-. cbn. f_equal. exact (IH _ _ _ _ _ e).
  - exact (IH _ _ _ _ _).
Qed.
End Syn.

Section BornDenMv.
Context {cf : checker_flags} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context {orc : NestedMvpInfer.mvp_orc}.
(** The model of the target block. *)
Context (Σt : global_env) {Σ0 : global_env} (wfr : wf Σ0) (heq0 : Σ0.(universes) = Σt.(universes))
  {hup : NestedMvpInfer.mvp_up_sound (global_constraints Σt)}
  (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT) (blk : tau_block_okb tg mt = true)
  (modeled : realized_env_model Σt gt) (dt : declared_minductive Σt tg mt)
  φ (instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [])
  v (valid : satisfies v (global_ext_constraints (Σt, φ))).
(** The born block over the source declarations [Σ] at the final table [Tf]. *)
Context (Σ : global_declarations) (md : mutual_inductive_body) (Tf : mvp_btab)
  (hinst : (abstract_instance mt.(ind_universes) : Instance.t) = mvp_instance md)
  (hnp : mt.(ind_npars) = mvp_npars md)
  (hnd : NoDup (mvp_bkeys Tf)).
Let g' := tau_target_genv_at gt tg mt caps.
Let w := subst_instance_valuation [] v.

(** The target indices of the copies of a key of the table. *)
Definition mvp_bcopy_idx (k : mvp_key) (cmd : mutual_inductive_body) : list nat :=
  map (fun b => #|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys Tf) k + b)) (seq 0 #|cmd.(ind_bodies)|).

(** The per-key facts, for every key of the table with its container. *)
Context (xokf : mvp_key -> list term -> term -> term -> term -> bool)
  (nokf : mvp_key -> list term -> term -> term -> bool).
Context (Bs : list ZFSet) (Bsl : #|Bs| = mt.(ind_npars)) (fit : pars_fit gt mt w Bs).
Hypothesis hk_xok : forall k D X γ x A,
  (mvp_is_app X = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g' w junk B) ->
  xokf k D X x A = true -> interp g' w γ x ∈ interp g' w γ A.
Hypothesis hk_nok : forall k D γ t t',
  (forall i B, nth_error D i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  (forall i, γ (#|D| + i) ≡ penv gt w mt Bs i) ->
  nokf k D t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Hypothesis hk_decl : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  container_decl_z Σt k.1.1 cmd.
Hypothesis hk_cu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd -> closedu_instance 0 k.1.2.
Hypothesis hk_inst : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  consistent_instance_ext (Σt, φ) cmd.(ind_universes) k.1.2.
Hypothesis hk_free : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) = true.
(** Run 145: extra per-key argument predicate [Pk] (see [BornPk]). *)
Context (Pk : mvp_key -> Instance.t -> term -> context_decl -> Prop).
Hypothesis hk_pnb : forall k, BornPk.born_pk_nb (Pk k).
Hypothesis hk_pm : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  BornPk.born_pk_ok gt tg mt caps v [] Bs #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) (Pk k).
Hypothesis hk_args : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  exists ue, mvp_ue_ok ue (global_ext_levels (Σt, φ)) /\
    BornPk.born_kargs Σt tg mt φ #|mvp_bcaps Tf k| (map nb_type (mvp_bcaps Tf k)) ue (Pk k) k.1.2 k.2 (List.rev cmd.(ind_params)).
Hypothesis hk_cert : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_bcopy_idx k cmd) #|mvp_bcaps Tf k| k.2
    (map nb_type (mvp_bcaps Tf k)) (xokf k) (nokf k) = true.
Hypothesis hk_caps : forall k cmd b j, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  nth_error (mvp_bcopy_idx k cmd) b = Some j -> caps j = #|mvp_bcaps Tf k|.


Section LocalEnv.
Context (d : nat) (cty : nat -> option nested_binder) (E : nat -> ZFSet).
Hypothesis hγ : forall i, E (d + i) ≡ penv gt w mt Bs i.
Hypothesis hcty : forall i b p, cty i = Some b -> E i ∈ interp gt w junk (lift0 p b.(nb_type)).

(** The parameters of the occurrence read as the key arguments: a moved
    argument at its value, a kept one through its abstraction. *)
Lemma born_mv_args_eq (pars : context) (nr p : nat) (cs : list nat) (M : list term) (Ec : nat -> ZFSet) ps :
  forall j r, mvp_bixn_mvs_b tg cty pars nr d j ps = skipn r M ->
  (forall r' a, nth_error M r' = Some a -> Ec (p - 1 - r') ≡ interp g' w E a) ->
  (forall a, In a (mvp_bixn_kept_b tg cty pars nr d j ps) -> interp g' w E a ≡ interp g' w Ec (lift0 p (mvp_abstract cs d a))) ->
  map (interp g' w E) ps ≡ map (interp g' w Ec) (mvp_bixn_args_b tg cty pars nr d p cs r j ps).
Proof.
  induction ps as [|a ps IH]; intros j r hmv hM hk; cbn; [reflexivity|].
  move: hmv hk. cbn. match goal with |- context [mvp_bixn_mvb_b ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7] => destruct (mvp_bixn_mvb_b a1 a2 a3 a4 a5 a6 a7) end; cbn; intros hmv hk.
  - have hn : nth_error M r = Some a by rw -(Nat.add_0_r r) -nth_error_skipn -hmv.
    have hmv' : mvp_bixn_mvs_b tg cty pars nr d (S j) ps = skipn (S r) M.
    { replace (S r) with (r + 1) by lia. rw -skipn_skipn -hmv. reflexivity. }
    exact (fequal2 (fun x y => x :: y) (sym (hM r a hn)) (IH _ _ hmv' hM (fun b hb => hk b (or_intror hb)))).
  - exact (fequal2 (fun x y => x :: y) (hk a (or_introl eq_refl)) (IH _ _ hmv hM (fun b hb => hk b (or_intror hb)))).
Qed.

(** Run 163 (keys 9/10): the reading of [born_tau_bixn_den] when
    arguments move, the moved values given as fitting their binders. *)
Lemma born_tau_bixn_den_mv ind u args ind' k' cs bs mvs c b0 :
  mvp_bixn_key_b Σ tg d cty (tInd ind u args) = Some (ind', k', cs, bs, mvs) -> mvs <> [] ->
  mvp_bcontainer Σ ind' = Some (c, b0) -> In k' (mvp_bkeys Tf) ->
  (forall r a B, nth_error mvs r = Some a -> nth_error (map nb_type (skipn (#|bs| - #|mvs|) bs)) r = Some B ->
     Box (interp g' w E a ∈ interp gt w junk B)) ->
  #|map E (List.rev cs) ++ map (interp g' w E) mvs| = #|bs| /\
  (forall p B, nth_error (map nb_type bs) p = Some B ->
     Box (nth p (map E (List.rev cs) ++ map (interp g' w E) mvs) ∅ ∈ interp gt w junk B)) /\
  Box (interp g' w E (tInd ind u args) ≡
    iblock_original gt ind'.(inductive_mind) ind'.(inductive_ind) k'.1.2 v
      (map (interp g' w (tau_cap_env gt mt v [] #|bs| Bs (map E (List.rev cs) ++ map (interp g' w E) mvs))) k'.2)
      (map (interp g' w E) (skipn c.(ind_npars) args))).
Proof.
  intros hbk hne hbc hinp hmf. move: hbk. rw /mvp_bixn_key_b.
  destruct (eqb_spec ind.(inductive_mind) tg) as [_|hCt']; [discriminate|].
  destruct (mvp_bcontainer Σ ind) as [[c1 b1]|] eqn:hbc1; [|discriminate].
  have hnpa : forall l, mvp_ind_npars Σ ind l = ind_npars c1.
  { intros l.
    exact (mvp_bcontainer_npars _ _ _ _ _ hbc1). }
  destruct (forallb _ _ && (ind_npars_rec c1 =? ind_npars c1)) eqn:h1.
  { rw /mvp_bix_key. destruct (eqb_spec ind.(inductive_mind) tg) as [|_]; [contradiction|]. rw hbc1.
    move/andP: h1 => [h1 _]. rw h1.
    destruct mvp_born_key as [[[[i1 k1] cs0] bs0]|]; [|discriminate]. destruct (_ <=? _).
    - intros e. injection e. intros; subst. contradiction.
    - destruct mvp_born_binders; [|discriminate]. intros e. injection e. intros; subst. contradiction. }
  destruct (forallb _ (combine _ _) && _) eqn:h2.
  { destruct mvp_born_key as [[[[i1 k1] cs0] bs0]|]; [|discriminate]. destruct (_ <=? _).
    - intros e. injection e. intros; subst. contradiction.
    - destruct mvp_born_binders; [|discriminate]. intros e. injection e. intros; subst. contradiction. }
  clear h1 h2.
  destruct (_ && _ && _ && _) eqn:h3; [|discriminate].
  destruct mvp_born_binders as [bs2|] eqn:hbb; [|discriminate].
  destruct mvp_bixn_binders_b as [ms|] eqn:hms; [|discriminate].
  destruct (forallb (fun nb => no_ind_occ tg nb.(nb_type)) ms); [|discriminate].
  intros e. injection e as <- <- <- <- <-.
  rw hbc1 in hbc. injection hbc as -> ->.
  move: h3 => /andP [/andP [/andP [_ hlen0] _] _]. apply Nat.eqb_eq in hlen0.
  set (n := ind_npars c) in *. set (ps := firstn n args) in *.
  set (pars := List.rev (ind_params c)) in *. set (nr := ind_npars_rec c) in *.
  set (kept := mvp_bixn_kept_b tg cty pars nr d 0 ps) in *.
  set (M := mvp_bixn_mvs_b tg cty pars nr d 0 ps) in *.
  set (cs := mvp_bix_order d kept (mvp_occ_captures Σ d (tInd ind u (kept ++ skipn n args)))) in *.
  set (p := #|M|) in *.
  destruct (mvp_born_binders_nth _ _ _ _ hbb) as [hbl hbn]. rw List.length_rev in hbl.
  have hmsl : #|ms| = p := mvp_bixn_binders_length tg cty pars nr d u cs 0 0 [] ps pars ms hms.
  have hpsl : #|ps| = n by rw /ps length_firstn; lia.
  have hkl : #|kept| = n by rw /kept mvp_bixn_kept_length.
  set (csv := map E (List.rev cs) ++ map (interp g' w E) M).
  have hcsl : #|map E (List.rev cs)| = #|cs| by rw length_map List.length_rev.
  have csl : #|csv| = #|bs2 ++ ms| by rw /csv !length_app hcsl length_map hbl hmsl.
  split; [exact csl|split].
  { intros p0 B hp. constructor. rw nth_error_map in hp.
    destruct (Nat.ltb_spec p0 #|bs2|) as [lt|ge].
    - rw nth_error_app1 in hp; [exact lt|].
      destruct (nth_error bs2 p0) as [bp|] eqn:hbp; [|discriminate]. injection hp as <-.
      destruct (hbn p0 bp hbp) as (i & b' & hi & hc & ht). rw ht.
      rw /csv app_nth1; [rw hcsl -hbl; exact lt|].
      rw (nth_indep _ ∅ (E 0)); [rw length_map; apply nth_error_Some_length in hi; exact hi|].
      rw map_nth. erewrite nth_error_nth; [|exact hi]. exact (hcty i b' (0 + p0) hc).
    - rw nth_error_app2 in hp; [exact ge|].
      destruct (nth_error ms (p0 - #|bs2|)) as [bp|] eqn:hbp; [|discriminate]. injection hp as <-.
      have hlt : p0 - #|bs2| < #|ms| by apply nth_error_Some; rw hbp.
      destruct (nth_error M (p0 - #|bs2|)) as [a|] eqn:ha; [|apply nth_error_None in ha; lia].
      have hB : nth_error (map nb_type (skipn (#|bs2 ++ ms| - #|M|) (bs2 ++ ms))) (p0 - #|bs2|) = Some bp.(nb_type).
      { replace (#|bs2 ++ ms| - #|M|) with #|bs2| by (rw length_app hmsl; unfold p; lia).
        rw skipn_all_app nth_error_map hbp. reflexivity. }
      destruct (hmf _ _ _ ha hB) as [h].
      rw /csv app_nth2; [rw hcsl -hbl; exact ge|]. rw hcsl -hbl.
      erewrite nth_error_nth; [exact h|]. by rw nth_error_map ha. }
  set (m := #|bs2 ++ ms|).
  have hm : m = #|cs| + p by rw /m length_app hbl hmsl.
  apply (born_tau_key_den_gK Σt gt tg mt caps modeled v Σ Tf hk_cu E ind u args c _ _
    (tau_cap_env gt mt v [] m Bs csv) hCt' hbc1 hinp).
  apply (born_mv_args_eq pars nr p cs M _ ps 0 0); [reflexivity| |].
  - intros r' a ha. have hr : r' < #|M| by apply nth_error_Some; rw ha.
    unfold tau_cap_env. destruct (Nat.ltb_spec (p - 1 - r') m); [|lia].
    rw /csv rev_app_distr app_nth1; [rw List.length_rev length_map; lia|].
    rw rev_nth; [rw length_map; lia|]. rw length_map. replace (#|M| - S (p - 1 - r')) with r' by (unfold p in *; lia).
    erewrite nth_error_nth; [reflexivity|]. by rw nth_error_map ha.
  - intros a ha. refine (trans _ (sym (interp_lift0 g' w p _ _))).
    apply interp_abstract.
    + intros i hi hni. destruct (noccur_between i 1 a) eqn:hna; [reflexivity|].
      exfalso. apply hni. apply mvp_bix_order_in. apply (proj2 (mvp_occ_captures_spec Σ d ind u _ i)).
      split; [exact hi|]. exists a. rw hnpa firstn_app_left; [by rw hkl|split; [exact ha|exact hna]].
    + intros i hin' hi. unfold tau_cap_env. have hlt := mvp_cap_index_lt cs i hin'.
      destruct (Nat.ltb_spec (p + mvp_cap_index cs i) m); [|lia].
      rw /csv rev_app_distr app_nth2; [rw List.length_rev length_map; lia|].
      rw List.length_rev length_map. replace (p + mvp_cap_index cs i - #|M|) with (mvp_cap_index cs i) by (unfold p; lia).
      rw -map_rev List.rev_involutive.
      rw (nth_indep _ ∅ (E 0)); [rw length_map; lia|].
      rw (map_nth E). rw mvp_cap_index_nth; [exact hin'|]. reflexivity.
    + intros i. unfold tau_cap_env. destruct (Nat.ltb_spec (p + (#|cs| + i)) m); [lia|].
      replace (p + (#|cs| + i) - m) with i by lia. exact (sym (hγ i)).
Qed.
End LocalEnv.

(** The moved values fit their binders: closed, target-free binder types
    and the open oracle at each moved argument ([BornSelf.born_sX] makes
    it read the domains [D]). *)
Definition born_mv_fitb (k : mvp_key) (D : list term) (mvs : list term) (ms : list nested_binder) : bool :=
  forallb2 (fun a b => if closedn 0 b.(nb_type) then if tau_free tg 0 b.(nb_type) then
    xokf k D BornSelf.born_sX a b.(nb_type) else false else false) mvs ms.

(** The moved-argument key oracle (after the container reduct [t] of a
    field at depth [q] of a copy of [k], [cty] the capture types). *)
Definition born_bky0m (k : mvp_key) (fd : list term) (q : nat) (cty : nat -> option nested_binder) (t : term)
  : option (mvp_key * nat * list term) :=
  let kc := mvp_bcaps Tf k in
  match t with
  | tInd ind u args =>
    match mvp_bixn_key_b Σ tg (q + #|kc|) cty (tInd ind u args) with
    | Some (ind', k', cs, bs, a :: l) =>
      match mvp_bcontainer Σ ind' with
      | Some (c, _) =>
        if existsb (fun p => (p.1 == k') && forallb2 (fun b b' : nested_binder => b.(nb_type) == b'.(nb_type)) p.2 bs) Tf then
        if k'.1.1 == ind'.(inductive_mind) then
        if forallb (tau_free tg (q + #|kc| + mt.(ind_npars))) ((a :: l) ++ skipn c.(ind_npars) args) then
        if forallb (tau_free tg 0) (map nb_type kc) then
        if born_mv_fitb k (fd ++ List.rev (map nb_type kc)) (a :: l) (skipn (#|bs| - #|a :: l|) bs) then
          Some (k', ind'.(inductive_ind), mvp_bix_idx cs (a :: l) c args)
        else None else None else None else None else None
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

Lemma born_bky0m_den k fd q cty E t k' b' itx
  (hγ : forall i, E (q + #|mvp_bcaps Tf k| + i) ≡ penv gt w mt Bs i)
  (hcty : forall i b p, cty i = Some b -> E i ∈ interp gt w junk (lift0 p b.(nb_type)))
  (hmem : forallb (tau_free tg 0) (map nb_type (mvp_bcaps Tf k)) = true -> forall i B,
     nth_error (fd ++ List.rev (map nb_type (mvp_bcaps Tf k))) i = Some B -> mvp_wfu 0 B = true -> E i ∈ interp g' w junk B)
  (hb : born_bky0m k fd q cty t = Some (k', b', itx)) :
  exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
   ((#|cs'| ≡ #|mvp_bcaps Tf k'|) ∧
    (forall p B, nth_error (map nb_type (mvp_bcaps Tf k')) p = Some B -> nth p cs' ∅ ∈ interp gt w junk B)) ∧
   (map (interp gt w E) itx ≡ cs' ++ Is' ∧
    interp g' w E t ≡ iblock_original gt k'.1.1 b' k'.1.2 v
      (map (interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k'| Bs cs')) k'.2) Is'))).
Proof.
  move: hb. rw /born_bky0m. set (kc := mvp_bcaps Tf k) in *.
  destruct t; try discriminate.
  match goal with |- context [tInd ?i ?x ?y] => rename i into ind; rename x into u; rename y into args end.
  destruct (mvp_bixn_key_b Σ tg (q + #|kc|) cty (tInd ind u args)) as [[[[[ind' k0] cs] bs] mvs]|] eqn:hbk;
    [|discriminate].
  destruct mvs as [|a0 l0]; [discriminate|].
  destruct (mvp_bcontainer Σ ind') as [[c b0]|] eqn:hbc; [|discriminate].
  destruct (existsb _ Tf) eqn:hin; [|discriminate].
  destruct (eqb_spec k0.1.1 ind'.(inductive_mind)) as [ek|]; [|discriminate].
  destruct (forallb (tau_free tg _) (_ ++ _)) eqn:hfr; [|discriminate].
  destruct (forallb (tau_free tg 0) (map nb_type kc)) eqn:hkf; [|discriminate].
  destruct (born_mv_fitb _ _ _ _) eqn:hft; [|discriminate].
  intros e; injection e as <- <- <-.
  apply existsb_exists in hin as [[k1 bs1] [hin1 h2]]. apply andb_prop in h2 as [ek1 e2]. cbn in ek1, e2.
  destruct (eqb_spec k1 k0); [subst k1|discriminate].
  have hin' : In k0 (mvp_bkeys Tf) := in_map fst _ _ hin1.
  have ebc : mvp_bcaps Tf k0 = bs1 := mvp_bcaps_nodup Tf k0 bs1 hnd hin1.
  have etys := forallb2_nb_type _ _ e2.
  have elen : #|bs1| = #|bs| by rw -(length_map nb_type bs1) etys length_map.
  have hfa := forallb2_All2 hft.
  assert (hmf : forall r a B, nth_error (a0 :: l0) r = Some a ->
     nth_error (map nb_type (skipn (#|bs| - #|a0 :: l0|) bs)) r = Some B -> Box (interp g' w E a ∈ interp gt w junk B)).
  { intros r a B ha hB. rw nth_error_map in hB.
    destruct (nth_error (skipn _ bs) r) as [bb|] eqn:hbb; [|discriminate]. injection hB as <-.
    move: (All2_nth_error _ _ _ hfa ha hbb) => [hf0]. move: hf0. cbv beta.
    case: (closedn 0 (nb_type bb)) => //. case hfB: (tau_free tg 0 (nb_type bb)) => // hf.
    have hx := hk_xok k _ BornSelf.born_sX E a (nb_type bb) (fun _ => hmem eq_refl) hf.
    constructor. refine (transpS (fun y => interp g' w E a ∈ y) _ hx).
    refine (trans (tau_free_interp gt tg mt caps [] v 0 (nb_type bb) E hfB) _).
    exact (interp_closed gt w 0 (nb_type bb) E junk _ hfB (fun n0 h0 => match Nat.nlt_0_r n0 h0 with end)). }
  destruct (born_tau_bixn_den_mv (q + #|kc|) cty E hγ hcty ind u args ind' k0 cs bs (a0 :: l0) c b0 hbk
    ltac:(discriminate) hbc hin' hmf) as [hl [hfit [heq]]].
  exists (map E (List.rev cs) ++ map (interp g' w E) (a0 :: l0)).
  exists (map (interp g' w E) (skipn c.(ind_npars) args)).
  rw ebc etys elen ek. split; [split|split].
  - rw hl. reflexivity.
  - intros p B hp. destruct (hfit p B hp) as [h]. exact h.
  - rw /mvp_bix_idx !map_app map_map -app_assoc. cbn [interp]. apply fequal.
    rw -!map_app. exact (sym (tau_free_interp_map gt tg mt caps [] v _ _ E hfr)).
  - exact heq.
Qed.

End BornDenMv.
End BornDenMv.
End ModelNestedBornDenMv.
