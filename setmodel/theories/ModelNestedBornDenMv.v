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
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import ModelNestedTauSource NestedMvpShare NestedMvpBorn NestedMvpBornDen NestedMvpBornDenIn.
From MetaRocq.SetModel Require Import ModelNestedTauNewIndG.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2 NestedMvpBornDenIn ModelNestedBornTau ModelNestedBornCorrR ModelNestedBornSelf ModelNestedNokBeta ModelNestedBetaInst.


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

Fixpoint mvp_bzdevg (ua : bool) (xk : list term -> term -> term -> term -> bool) (D : list term) (t : term)
  {struct t} : option term :=
  match t with
  | tLetIn na s b B u T =>
    match mvp_bzdevg ua xk D b, mvp_bzdevg ua xk D B with
    | Some b', Some B' =>
      match mvp_bzdevg ua xk ((if xk D mvp_bz_X b' B' then B' else tRel 0) :: D) u with
      | Some u' => Some (subst1 b' 0 u')
      | None => None
      end
    | _, _ => None
    end
  | tUpA T s' f =>
    if ua then match mvp_bzdevg ua xk D f with Some f' => Some (tUpA T s' f') | None => None end
    else Some t
  | tUp s s' x =>
    match mvp_bzdevg ua xk D x with Some x' => Some (tUp s s' x') | None => None end
  | tInd ind u args =>
    match (fix go (l : list term) : option (list term) :=
             match l with
             | [] => Some []
             | a :: l => match mvp_bzdevg ua xk D a, go l with
                         | Some a', Some l' => Some (a' :: l')
                         | _, _ => None
                         end
             end) args with
    | Some args' => Some (tInd ind u args')
    | None => None
    end
  | tProd na s1 s2 A B =>
    match mvp_bzdevg ua xk D A with
    | Some A' => match mvp_bzdevg ua xk (A' :: D) B with
                 | Some B' => Some (tProd na s1 s2 A' B')
                 | None => None
                 end
    | None => None
    end
  | tLambda na s1 s2 A B b =>
    match mvp_bzdevg ua xk D A with
    | Some A' => match mvp_bzdevg ua xk (A' :: D) b with
                 | Some b' => Some (tLambda na s1 s2 A' B b')
                 | None => None
                 end
    | None => None
    end
  | tApp na sA sB A B f x =>
    match mvp_bzdevg ua xk D f, mvp_bzdevg ua xk D x with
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
  | _ => Some t
  end.

Abbreviation mvp_bzdev := (mvp_bzdevg false).

(** Both sides developed agree up to the outer lifts. *)
Definition mvp_bzcmpg ua xk (D : list term) (t t' : term) : bool :=
  match mvp_bzdevg ua xk D t, mvp_bzdevg ua xk D t' with
  | Some a, Some b => NestedMvpIContainer.mvp_strip_up a == NestedMvpIContainer.mvp_strip_up b
  | _, _ => false
  end.
Abbreviation mvp_bzcmp := (mvp_bzcmpg false).


Section Sound.
Context (g : genv) (v : valuation) (junk : nat -> ZFSet).
Context (xk : list term -> term -> term -> term -> bool).

Definition bz_mem (D : list term) (γ : nat -> ZFSet) : SProp :=
  forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g v junk B.

Hypothesis hx : forall D γ X x A, (mvp_is_app X = true -> bz_mem D γ) ->
  xk D X x A = true -> interp g v γ x ∈ interp g v γ A.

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

Lemma mvp_bzdevg_upa ua D T s f t' : mvp_bzdevg ua xk D (tUpA T s f) = Some t' ->
  sum (sigT (fun f' => prod (mvp_bzdevg ua xk D f = Some f') (t' = tUpA T s f'))) (t' = tUpA T s f).
Proof.
  cbn [mvp_bzdevg]. destruct ua.
  - destruct (mvp_bzdevg true xk D f) as [f'|]; [|intros hh; discriminate hh].
    intros hh; injection hh as <-. left. exists f'. split; reflexivity.
  - intros hh; injection hh as <-. right. reflexivity.
Qed.

Lemma mvp_bzdevg_sound (ua : bool) : forall t D γ t', bz_mem D γ -> mvp_bzdevg ua xk D t = Some t' ->
  interp g v γ t ≡ interp g v γ t'.
Proof.
  fix IH 1. intros t; destruct t; intros D γ t' m h;
    try (cbn [mvp_bzdevg] in h; injection h as <-; reflexivity).
  - (* tUp *)
    cbn [mvp_bzdevg] in h. move: h. destruct (mvp_bzdevg ua xk D t) as [x'|] eqn:e; [|intros hh; discriminate hh]. intros hh; injection hh as <-.
    exact (IH t D γ x' m e).
  - (* tProd *)
    cbn [mvp_bzdevg] in h. move: h. destruct (mvp_bzdevg ua xk D t1) as [A'|] eqn:e1; [|intros hh; discriminate hh].
    destruct (mvp_bzdevg ua xk (A' :: D) t2) as [B'|] eqn:e2; [|intros hh; discriminate hh]. intros hh; injection hh as <-.
    have eA := IH t1 D γ A' m e1.
    cbn [interp]. destruct (Sort.is_propositional sB).
    + apply propPi_ext; [exact eA|]. intros a ha.
      exact (IH t2 _ _ B' (bz_mem_cons D γ A' a m (transpS (fun X => a ∈ X) eA ha)) e2).
    + apply setPi_ext; [exact eA|]. intros a ha.
      exact (IH t2 _ _ B' (bz_mem_cons D γ A' a m (transpS (fun X => a ∈ X) eA ha)) e2).
  - (* tLambda *)
    cbn [mvp_bzdevg] in h. move: h. destruct (mvp_bzdevg ua xk D t1) as [A'|] eqn:e1; [|intros hh; discriminate hh].
    destruct (mvp_bzdevg ua xk (A' :: D) t3) as [b'|] eqn:e2; [|intros hh; discriminate hh]. intros hh; injection hh as <-.
    have eA := IH t1 D γ A' m e1.
    cbn [interp]. destruct (Sort.is_propositional sB); [reflexivity|].
    apply lam_ext; [exact eA|]. intros a ha.
    exact (IH t3 _ _ b' (bz_mem_cons D γ A' a m (transpS (fun X => a ∈ X) eA ha)) e2).
  - (* tLetIn *)
    cbn [mvp_bzdevg] in h. move: h. destruct (mvp_bzdevg ua xk D t1) as [b'|] eqn:e1; [|intros hh; discriminate hh].
    destruct (mvp_bzdevg ua xk D t2) as [B'|] eqn:e2; [|intros hh; discriminate hh].
    have eb := IH t1 D γ b' m e1.
    destruct (mvp_bzdevg ua xk _ t3) as [u'|] eqn:e3; [|intros hh; discriminate hh]. intros hh; injection hh as <-.
    cbn [interp]. refine (trans _ (sym (interp_subst1_scons γ b' u'))).
    assert (m3 : bz_mem ((if xk D mvp_bz_X b' B' then B' else tRel 0) :: D) (scons (interp g v γ t1) γ)).
    { destruct (xk D mvp_bz_X b' B') eqn:hk.
      + apply bz_mem_cons; [exact m|].
        exact (transpS (fun X => X ∈ interp g v γ B') (sym eb) (hx D γ mvp_bz_X b' B' (fun _ => m) hk)).
      + exact (bz_mem_fill D γ _ m). }
    refine (trans (IH t3 _ (scons (interp g v γ t1) γ) u' m3 e3) _).
    apply interp_ext. intros [|i]; [exact eb|reflexivity].
  - (* tApp *)
    cbn [mvp_bzdevg] in h. move: h. destruct (mvp_bzdevg ua xk D t3) as [f'|] eqn:e1; [|intros hh; discriminate hh].
    destruct (mvp_bzdevg ua xk D t4) as [x'|] eqn:e2; [|intros hh; discriminate hh].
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
  - (* tInd *)
    cbn [mvp_bzdevg] in h. move: h.
    match goal with |- context [match ?F with Some _ => _ | None => _ end] => destruct F as [l'|] eqn:e; [|intros hh; discriminate hh] end.
    intros hh; injection hh as <-. cbn [interp]. apply fequal.
    revert l' e. revert args. fix IHl 1. intros [|a l] l' e; cbn in e.
    + injection e as <-. reflexivity.
    + move: e. destruct (mvp_bzdevg ua xk D a) as [a'|] eqn:ea; [|intros hh; discriminate hh].
      match goal with |- context [match ?F with Some _ => _ | None => _ end] => destruct F as [l1|] eqn:el; [|intros hh; discriminate hh] end.
      intros hh; injection hh as <-. cbn [map]. apply fequal2; [exact (IH a D γ a' m ea)|exact (IHl l l1 el)].
  - (* tUpA *)
    match type of h with mvp_bzdevg _ _ _ (tUpA ?T ?s1 ?f) = _ =>
      destruct (mvp_bzdevg_upa ua D T s1 f t' h) as [[f' [e ->]]| ->]; [|reflexivity];
      exact (IH f D γ f' m e) end.
Qed.

Lemma mvp_bzdev_sound : forall t D γ t', bz_mem D γ -> mvp_bzdev xk D t = Some t' ->
  interp g v γ t ≡ interp g v γ t'.
Proof. exact (mvp_bzdevg_sound false). Qed.

Lemma mvp_bzcmpg_sound ua D γ t t' : bz_mem D γ -> mvp_bzcmpg ua xk D t t' = true ->
  interp g v γ t ≡ interp g v γ t'.
Proof.
  intros m. rw /mvp_bzcmpg.
  destruct (mvp_bzdevg ua xk D t) as [a|] eqn:e1; [|intros hh; discriminate hh].
  destruct (mvp_bzdevg ua xk D t') as [b|] eqn:e2; [|intros hh; discriminate hh].
  destruct (eqb_spec (NestedMvpIContainer.mvp_strip_up a) (NestedMvpIContainer.mvp_strip_up b)) as [he|];
    [|discriminate]. intros _.
  refine (trans (mvp_bzdevg_sound ua t D γ a m e1) _).
  refine (trans _ (sym (mvp_bzdevg_sound ua t' D γ b m e2))).
  rw -(GR.interp_strip_up g v γ a) -(GR.interp_strip_up g v γ b) he. reflexivity.
Qed.

Lemma mvp_bzcmp_sound D γ t t' : bz_mem D γ -> mvp_bzcmp xk D t t' = true ->
  interp g v γ t ≡ interp g v γ t'.
Proof. exact (mvp_bzcmpg_sound false D γ t t'). Qed.

End Sound.
End BornBz.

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
  declared_minductive Σt k.1.1 cmd.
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
    move: hbc1. rw /mvp_bcontainer /mvp_ind_npars. destruct lookup_global as [[|cd]|]; try discriminate.
    destruct nth_error; [|discriminate]. by intros e; injection e as -> _. }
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
