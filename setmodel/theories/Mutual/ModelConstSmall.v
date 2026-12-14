(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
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

End ModelConstSmall.
