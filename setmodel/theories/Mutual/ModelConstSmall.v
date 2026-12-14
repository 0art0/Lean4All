(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto.

(** * Run 261: small applied constants, from their types

    A free field [c a1 .. ak] whose constant has type
    [Π x1 .. xk, Sort s'] (relevant codomains) with [s'] below the block's
    sort, or propositional, is small: the constant's value is in its type
    ([gm_type]), and each application stays in the codomain, or is [∅]
    off the domain.  [Sm n k X] says every [k]-fold application of [X] is
    in [𝕍 n]; it holds of [∅], and of a set whose inhabitation implies a
    proposition under which it holds ([Sm_guard], the union over
    [{y ∈ oneS | P}]).  No excluded middle on the domain is needed. *)

Module ModelConstSmall (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContAuto.ModelContAuto Z C.
Import L.

Fixpoint Sm (n k : nat) (X : ZFSet) : SProp :=
  match k with
  | 0 => X ∈ 𝕍 n
  | S k => forall a, Sm n k (app X a)
  end.

Lemma app_inv X a z : z ∈ app X a -> exS ZFSet (fun b => ⟨ a ; b ⟩ ∈ X).
Proof.
  intros hz. apply ZFinunion in hz. destruct hz as [b [hb _]].
  apply ZFincomp in hb. exists b. exact (sndS hb).
Qed.

Lemma Sm_guard n k : forall Y (P : SProp), (P -> Sm n k Y) -> (forall z, z ∈ Y -> P) -> Sm n k Y.
Proof.
  induction k as [|k IH]; intros Y P hP hY; cbn.
  - set (R := repl (ZFcomp oneS (fun _ => P)) (fun _ => Y)).
    assert (hR : R ∈ 𝕍 n).
    { apply repl_in_univ; [apply setComp_sorting, oneS_in_univ|].
      intros y hy. apply ZFincomp in hy. exact (hP (sndS hy)). }
    assert (hU : ⋃ R ∈ 𝕍 n) by (apply union_in_univ; [exact hR|intros a ha; exact (ZFuniv_trans _ _ _ ha hR)]).
    apply (ZFuniv_trans _ _ (𝒫 (⋃ R))); [apply ZFinpower|exact (ZFuniv_power _ _ hU)].
    intros z hz. apply ZFinunion. exists Y. split; [|exact hz].
    apply (repl_in _ (fun _ => _) ∅). apply ZFincomp. split; [exact empty_in_oneS|exact (hY z hz)].
  - intros a. apply (IH _ P); [intros p; exact (hP p a)|].
    intros z hz. destruct (app_inv Y a z hz) as [b hb]. exact (hY _ hb).
Qed.

Lemma Sm_empty n k : Sm n k ∅.
Proof. apply (Sm_guard n k ∅ FalseS); [intros []|intros z hz; exact (ZFinempty _ hz)]. Qed.

(** The constant's type: [k] relevant products ending in a sort below
    [s0] (under [φ]), or propositional. *)
Fixpoint ctyb (φ : UnivConstraintSet.t) (s0 : sort) (k : nat) (T : term) : bool :=
  match k, T with
  | 0, tSort s => if Sort.is_propositional s then true else lvl_leqcb φ s s0
  | S k, tProd _ _ s2 _ B => if negb (Sort.is_propositional s2) then ctyb φ s0 k B else false
  | _, _ => false
  end.

Lemma sort_small w φ s0 (hw : satisfies w φ) s X :
  Sort.is_propositional s || lvl_leqcb φ s s0 -> X ∈ interp_sort w s -> X ∈ 𝕍 (lvl w s0).
Proof.
  intros h hX. unfold interp_sort in hX. apply orb_prop in h as [h|h].
  - destruct s; try discriminate h; cbn in hX; exact (ZFuniv_trans _ _ _ hX (prop_in_univ _)).
  - have hl := lvl_leqcb_spec φ _ _ h w hw. unfold lvl in hl.
    destruct (Sort.to_csort w s) eqn:e.
    + exact (ZFuniv_trans _ _ _ hX (prop_in_univ _)).
    + exact (ZFuniv_trans _ _ _ hX (prop_in_univ _)).
    + exact (univ_le_incl hl _ hX).
Qed.

Lemma ctyb_sound g w φ s0 (hw : satisfies w φ) : forall k T γ X,
  ctyb φ s0 k T -> X ∈ interp g w γ T -> Sm (lvl w s0) k X.
Proof.
  induction k as [|k IH]; intros T γ X h hX; destruct T; try discriminate h; cbn in h, hX |- *.
  - exact (sort_small _ _ _ hw _ _ h hX).
  - apply andb_prop in h as [hs h]. lazymatch type of hs with context [Sort.is_propositional ?x] =>
      destruct (Sort.is_propositional x); [discriminate hs|] end.
    lazymatch type of hX with _ ∈ setPi _ ?A _ => intros a; apply (Sm_guard _ _ _ (a ∈ A)) end.
    + intros ha. exact (IH _ _ _ h (app_in_pi _ _ _ _ _ hX ha)).
    + intros z hz. destruct (app_inv X a z hz) as [b hb].
      apply ZFincomp in hX. destruct hX as [harr _]. apply ZFincomp in harr. destruct harr as [hp _].
      apply ZFinpower in hp. exact (fstS (setMkPair_detyping (hp _ hb))).
Qed.

(** The head constant of an application spine and its number of
    arguments. *)
Fixpoint chead (k : nat) (t : term) : option (kername * Instance.t * nat) :=
  match t with
  | tConst c u => Some (c, u, k)
  | tApp _ _ _ _ _ f _ => chead (S k) f
  | _ => None
  end.

Lemma chead_sound g w γ n : forall t j c ui k, chead j t = Some (c, ui, k) ->
  Sm n k (g.(g_const) c ui w) -> Sm n j (interp g w γ t).
Proof.
  induction t; intros ? ? ? ? e hc; cbn in e; try discriminate e.
  - cbn. lazymatch goal with |- context [Sort.is_propositional ?x] =>
      destruct (Sort.is_propositional x); [exact (Sm_empty _ _)|] end.
    lazymatch goal with IH : forall j c ui k, chead j ?f = _ -> _, e : chead _ ?f = _ |- _ =>
      exact (IH _ _ _ _ e hc _) end.
  - injection e as -> -> ->. exact hc.
Qed.

(** * Run 265: small products and head beta-redexes

    A subset of a small set is small; a product of small sets is small
    whatever its level; and a head beta-redex [(λ x. b) a ..] denotes a
    SUBSET of its reduct [b{0 := a} ..] ([app_lam_dom]: an element of
    [app (lam A f) a] puts [a] in [A]), so no domain side condition is
    needed for smallness. *)

Lemma sub_small n X Y : X ⊂ Y -> Y ∈ 𝕍 n -> X ∈ 𝕍 n.
Proof.
  intros h hY. apply (ZFuniv_trans _ _ (𝒫 Y)); [apply ZFinpower; exact h|exact (ZFuniv_power _ _ hY)].
Qed.

Lemma setPi_small m n A B : A ∈ 𝕍 n -> (∀ a ∈ A, B a ∈ 𝕍 n) -> setPi m A B ∈ 𝕍 n.
Proof.
  intros hA hB. apply (sub_small _ _ (setPi n A B)); [|exact (setPi_typing n hA hB)].
  pose proof (@univ_le_incl m (Nat.max m n) (Nat.le_max_l m n)) as hV.
  pose proof (setPi_level n (Nat.max m n) A B (Nat.le_max_r m n)
    (fun a ha z hz => ZFuniv_trans _ _ _ hz (hB a ha))) as e.
  intros f hf. refine (transpS (fun X => f ∈ X) (sym e) _).
  apply ZFincomp in hf. destruct hf as [hf hb]. apply ZFincomp. split.
  - exact (setArr_cod_mono hV hf).
  - intros a ha. exact (transpS (fun X => X ∈ B a) (setAppArr_cod_mono hV hf ha) (hb a ha)).
Qed.

Lemma propPi_small n A B : propPi A B ∈ 𝕍 n.
Proof. exact (sub_small _ _ _ (propPi_sub A B) (oneS_in_univ n)). Qed.

Lemma app_mono F F' a : F ⊂ F' -> app F a ⊂ app F' a.
Proof.
  intros h z hz. apply ZFinunion in hz. destruct hz as [b [hb hz]].
  apply ZFincomp in hb. destruct hb as [hb1 hb2].
  apply ZFinunion. exists b. split; [|exact hz]. apply ZFincomp. split; [|exact (h _ hb2)].
  apply ZFinunion in hb1. destruct hb1 as [c [hc hbc]]. apply ZFinunion in hc. destruct hc as [d [hd hcd]].
  apply ZFinunion. exists c. split; [|exact hbc]. apply ZFinunion. exists d. split; [exact (h _ hd)|exact hcd].
Qed.

Lemma app_lam_sub A f a : app (lam A f) a ⊂ f a.
Proof.
  intros z hz. have ha := app_lam_dom A f a z hz.
  exact (transpS (fun X => z ∈ X) (app_lam A f a ha) hz).
Qed.

Lemma app_empty_sub a Y : app ∅ a ⊂ Y.
Proof. intros z hz. destruct (app_inv ∅ a z hz) as [b hb]. destruct (ZFinempty _ hb). Qed.

(** The application nodes of a spine, innermost first. *)
Definition stkn := (aname * sort * sort * term * term * term)%type.

Fixpoint mkst (h : term) (stk : list stkn) : term :=
  match stk with
  | [] => h
  | (na, sA, sB, A, B, a) :: stk => mkst (tApp na sA sB A B h a) stk
  end.

(** Head beta-reduction of [subst σ 0 h] applied to [stk], with the
    pending substitution [σ] (structural on [h]). *)
Fixpoint betar (h : term) (σ : list term) (stk : list stkn) : term :=
  match h with
  | tApp na sA sB A B f a => betar f σ ((na, sA, sB, subst σ 0 A, subst σ 1 B, subst σ 0 a) :: stk)
  | tLambda _ _ _ _ _ b =>
    match stk with
    | (_, _, _, _, _, a) :: stk' => betar b (a :: σ) stk'
    | [] => subst σ 0 h
    end
  | _ => mkst (subst σ 0 h) stk
  end.

Section Beta.
Context (g : genv) (w : valuation).

Lemma mkst_mono γ X Y : interp g w γ X ⊂ interp g w γ Y ->
  forall stk, interp g w γ (mkst X stk) ⊂ interp g w γ (mkst Y stk).
Proof.
  intros h stk. revert X Y h. induction stk as [|[[[[[na sA] sB] A] B] a] stk IH]; intros X Y h; [exact h|].
  cbn [mkst]. apply IH. cbn [interp]. destruct (Sort.is_propositional sB); [intros z hz; exact hz|].
  exact (app_mono _ _ _ h).
Qed.

Lemma beta_env_eq σ a γ i :
  subst_env g w σ 1 (scons (interp g w γ a) γ) i ≡ subst_env g w (a :: σ) 0 γ i.
Proof.
  unfold subst_env. destruct i as [|i]; [cbn; reflexivity|].
  change (S i <? 1) with false. change (S i <? 0) with false. cbv iota.
  replace (S i - 1) with i by lia. replace (S i - 0) with (S i) by lia.
  change #|a :: σ| with (S #|σ|). change (nth (S i) (a :: σ) (tRel 0)) with (nth i σ (tRel 0)).
  destruct (i <? #|σ|) eqn:e.
  - have e' : (S i <? S #|σ|) = true by (apply Nat.ltb_lt; apply Nat.ltb_lt in e; lia).
    rw e'. apply interp_ext. intros n. cbn. reflexivity.
  - have e' : (S i <? S #|σ|) = false by (apply Nat.ltb_ge; apply Nat.ltb_ge in e; lia).
    rw e'. apply Nat.ltb_ge in e. replace (S i - #|σ|) with (S (i - #|σ|)) by lia.
    replace (S i - S #|σ|) with (i - #|σ|) by lia. cbn. reflexivity.
Qed.

Lemma betar_sub h : forall σ stk γ, interp g w γ (mkst (subst σ 0 h) stk) ⊂ interp g w γ (betar h σ stk).
Proof.
  induction h; intros σ stk γ; try (intros z hz; exact hz).
  - (* tLambda *)
    destruct stk as [|[[[[[na' sA'] sB'] A'] B'] a] stk]; [intros z hz; exact hz|].
    cbn [betar]. refine (fun z hz => IHh3 (a :: σ) stk γ z _). revert z hz.
    cbn [mkst]. apply mkst_mono. cbn [subst interp].
    destruct (Sort.is_propositional sB'); [intros z hz; destruct (ZFinempty _ hz)|].
    destruct (Sort.is_propositional sB); [apply app_empty_sub|].
    intros z hz. have hz' := app_lam_sub _ _ _ z hz. cbv beta in hz'.
    refine (transpS (fun X => z ∈ X) (sym (interp_subst g w _ 0 _ _)) _).
    refine (transpS (fun X => z ∈ X) (interp_ext g w _ _ _ (beta_env_eq σ a γ)) _).
    exact (transpS (fun X => z ∈ X) (interp_subst g w _ 1 _ _) hz').
  - (* tApp *)
    cbn [betar]. exact (IHh3 σ ((na, sA, sB, subst0 σ h1, subst σ 1 h2, subst0 σ h4) :: stk) γ).
Qed.

Lemma betar_sub0 γ t : interp g w γ t ⊂ interp g w γ (betar t [] []).
Proof. have h := betar_sub t [] [] γ. rw subst_empty in h. exact h. Qed.

End Beta.


(** ** Run 265: one guarded delta-beta step on an application spine

    [dspine] reads [c a1 .. ak] (all application sorts relevant); [dbody]
    consumes [k] lambdas of the body whose domains are sorts, substituting
    the arguments, provided the argument check [ab] accepts each one.  The
    semantic side condition ([dguard]) is that each argument lies in its
    sort; it is all that [app (lam D f) a ≡ f a] needs. *)
Fixpoint dspine (t : term) (args : list term) : option (kername * Instance.t * list term) :=
  match t with
  | tApp _ _ sB _ _ f a => if Sort.is_propositional sB then None else dspine f (a :: args)
  | tConst c u => Some (c, u, args)
  | _ => None
  end.

Fixpoint dbody (ab : sort -> term -> bool) (args : list term) (b : term) (σ : list term) : option term :=
  match args with
  | [] => Some (subst σ 0 b)
  | a :: args' =>
    match b with
    | tLambda _ _ sB (tSort s) _ b' =>
      if Sort.is_propositional sB then None else if ab s a then dbody ab args' b' (a :: σ) else None
    | _ => None
    end
  end.

Section Delta.
Context (w : valuation).

Fixpoint qapps (g : genv) (γ : nat -> ZFSet) (F : ZFSet) (l : list term) : ZFSet :=
  match l with
  | [] => F
  | a :: l => qapps g γ (app F (interp g w γ a)) l
  end.

Fixpoint dguard (g : genv) (γ : nat -> ZFSet) (args : list term) (b : term) : SProp :=
  match args with
  | [] => TrueS
  | a :: args' =>
    match b with
    | tLambda _ _ _ (tSort s) _ b' => interp g w γ a ∈ interp_sort w s ∧ dguard g γ args' b'
    | _ => TrueS
    end
  end.

Lemma dspine_sound g γ t : forall acc c u args, dspine t acc = Some (c, u, args) ->
  qapps g γ (interp g w γ t) acc ≡ qapps g γ (g.(g_const) c u w) args.
Proof.
  induction t; intros acc c' u' args' e; cbn [dspine] in e; try discriminate e.
  all: lazymatch type of e with
  | Some _ = _ => injection e as <- <- <-; cbn [interp]; reflexivity
  | _ => destruct (Sort.is_propositional sB) eqn:hs; [discriminate e|];
    refine (trans _ (IHt3 _ _ _ _ e)); cbn [interp qapps]; rw hs; reflexivity
  end.
Qed.

Lemma qapps_elem g γ : forall l F x, x ∈ qapps g γ F l -> exS ZFSet (fun y => y ∈ F).
Proof.
  induction l as [|a l IH]; intros F x hx; [exact (exS_intro _ _ x hx)|].
  cbn [qapps] in hx. destruct (IH _ _ hx) as [y hy]. exact (app_elem _ _ _ hy).
Qed.

Lemma dbody_step g γ na sA sB s B' b' σ a F :
  Sort.is_propositional sB = false -> F ≡ interp g w γ (subst σ 0 (tLambda na sA sB (tSort s) B' b')) ->
  interp g w γ a ∈ interp_sort w s -> app F (interp g w γ a) ≡ interp g w γ (subst (a :: σ) 0 b').
Proof.
  intros hs eF ha. refine (trans (fequal (fun F => app F _) eF) _).
  cbn [subst interp]. rw hs. refine (trans (app_lam _ _ _ ha) _).
  refine (trans (interp_subst g w _ 1 _ _) _).
  refine (trans (interp_ext g w _ _ _ (beta_env_eq g w σ a γ)) _).
  exact (sym (interp_subst g w _ 0 _ _)).
Qed.

Lemma dbody_eq ab g γ : forall args b σ t' F, dbody ab args b σ = Some t' -> dguard g γ args b ->
  F ≡ interp g w γ (subst σ 0 b) -> qapps g γ F args ≡ interp g w γ t'.
Proof.
  induction args as [|a args IH]; intros b σ t' F e hg eF.
  - injection e as <-. exact eF.
  - cbn [dbody] in e. destruct b; try discriminate e. destruct b1; try discriminate e.
    destruct (Sort.is_propositional sB) eqn:hs; [discriminate e|]. lazymatch type of e with context [ab ?s' a] => rename s' into s end; destruct (ab s a); [|discriminate e].
    destruct hg as [ha hg]. cbn [qapps]. exact (IH _ _ _ _ e hg (dbody_step g γ _ _ _ _ _ _ _ _ _ hs eF ha)).
Qed.

Lemma dbody_guard ab g γ : forall args b σ t' F x, dbody ab args b σ = Some t' ->
  F ≡ interp g w γ (subst σ 0 b) -> x ∈ qapps g γ F args -> dguard g γ args b.
Proof.
  induction args as [|a args IH]; intros b σ t' F x e eF hx; [exact ttS|].
  cbn [dbody] in e. destruct b; try discriminate e. destruct b1; try discriminate e.
  destruct (Sort.is_propositional sB) eqn:hs; [discriminate e|]. lazymatch type of e with context [ab ?s' a] => rename s' into s end; destruct (ab s a); [|discriminate e].
  cbn [qapps] in hx. destruct (qapps_elem g γ _ _ _ hx) as [y hy].
  assert (ha : interp g w γ a ∈ interp_sort w s).
  { refine (app_lam_dom (interp_sort w s) (fun x => interp g w (scons x γ) (subst σ 1 b3)) _ y _).
    have hy' := transpS (fun F => y ∈ app F _) eF hy. cbn [subst interp] in hy'. rw hs in hy'. exact hy'. }
  cbn [dguard]. split; [exact ha|].
  exact (IH _ _ _ _ _ e (dbody_step g γ _ _ _ _ _ _ _ _ _ hs eF ha) hx).
Qed.

Lemma dguard_transp ab g g' γ : forall args b σ t', dbody ab args b σ = Some t' ->
  (forall s a, ab s a -> interp g w γ a ∈ interp_sort w s -> interp g' w γ a ∈ interp_sort w s) ->
  dguard g γ args b -> dguard g' γ args b.
Proof.
  induction args as [|a args IH]; intros b σ t' e hab hg; [exact ttS|].
  cbn [dbody] in e. destruct b; try discriminate e. destruct b1; try discriminate e.
  destruct (Sort.is_propositional sB); [discriminate e|]. lazymatch type of e with context [ab ?s' a] => rename s' into s end; destruct (ab s a) eqn:ha; [|discriminate e].
  destruct hg as [h1 h2]. split; [exact (hab s a ha h1)|exact (IH _ _ _ e hab h2)].
Qed.

Lemma univ_in_sort φ s0 s (hw : satisfies w φ) X : Sort.is_propositional s = false -> lvl_leqcb φ s0 s ->
  X ∈ 𝕍 (lvl w s0) -> X ∈ interp_sort w s.
Proof.
  intros hp hl hX. have h := lvl_leqcb_spec φ _ _ hl w hw.
  destruct s; try discriminate hp. unfold interp_sort. unfold lvl in h |- *. cbn in h |- *.
  exact (univ_le_incl h _ hX).
Qed.

End Delta.

End ModelConstSmall.
