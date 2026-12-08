(* Distributed under the terms of the MIT license. *)
(** * Run 44 (B'): the open-argument oracle of the β-fields

    A β-field of a container, [(fun (x : A) .. => I ..) a ..], is replaced
    by its reduct when every argument [a] is a field variable at its domain
    or is accepted by the closed-argument oracle [mvp_xokb] of
    [NestedMvpTarget.v] (the argument and its domain are closed and typed
    in the empty context).  This file defines the oracle for an argument
    that mentions earlier fields or captures:

    - [doms] lists the types of the variables in scope, innermost first
      (the field accumulator followed by the capture types); an entry is
      usable when it is closed, in the sense of [mvp_wfu 0] ([mvp_wfc] of
      [NestedMvpTarget.v] with one more case, a lift [tUp s s' A]);
    - [mvp_xo_drop doms] is the number [n] of leading entries to drop so
      that all the remaining ones are usable; [Γ0] is the context of these
      remaining entries ([mvp_xo_ctx], each sort read by the
      conversion-aware inference at the empty context);
    - the argument [x] must be [x0] with its variables shifted by [n]
      ([subst (mvp_xo_rels n #|Γ0|) 0 x0 == x], with [x0 := mvp_lower n x]),
      i.e. it mentions none of the dropped entries, and [x0] must be typed
      at the (closed) domain [A] in [Γ0] by the conversion-aware inference
      at the copy-side oracle ([mvp_check_cvi], [mvp_copy_cv]) -- the
      checks of the open key arguments ([mvp_open_arg_ib]).

    [mvp_xoko_typed] is its soundness for typing in the environment the
    gate reads; [mvp_xo_subst_typed] moves the typing of [x0] in [Γ0] to
    the typing of [x] in any context where the variables [n ..] have the
    types of [Γ0].  The oracle reads no switch; it is evaluated by the gate
    only behind the switch [mvp_bx] and only when the closed oracle has
    refused the argument. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead NestedMvpConvD.
Set Default Goal Selector "!".

(** [mvp_wfc] with the lift case (run 52 form: no application). *)
Fixpoint mvp_wfu_r52 (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => mvp_wfu_r52 k A && mvp_wfu_r52 (S k) B
  | tInd _ _ args => forallb (mvp_wfu_r52 k) args
  | tConst _ _ => true
  | tUp _ _ A => mvp_wfu_r52 k A
  | _ => false
  end.

(** Run 53 (fix 2): [mvp_wfu] also has the application case, so that a
    domain such as [mfixpoint Up t Up term] (a constant applied to
    arguments) is a closed entry of the domain list. *)
Fixpoint mvp_wfu (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => mvp_wfu k A && mvp_wfu (S k) B
  | tInd _ _ args => forallb (mvp_wfu k) args
  | tConst _ _ => true
  | tUp _ _ A => mvp_wfu k A
  | tApp _ _ _ A B u w => mvp_wfu k A && mvp_wfu (S k) B && mvp_wfu k u && mvp_wfu k w
  | _ => false
  end.

Lemma mvp_wfu_of_r52 k t : mvp_wfu_r52 k t = true -> mvp_wfu k t = true.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h.
  - move/andP: h => [h1 h2]. apply/andP; split; auto.
  - match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in h |- *; [reflexivity|].
    move/andP: h => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
  - auto.
Qed.

Lemma mvp_wfu_closed k t : mvp_wfu k t = true -> closedn k t = true.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try reflexivity.
  - exact h.
  - move/andP: h => [h1 h2]. apply/andP; split; auto.
  - move/andP: h => [/andP [/andP [h1 h2] h3] h4]. rw (IHt1 _ h1) (IHt2 _ h2) (IHt3 _ h3) (IHt4 _ h4). reflexivity.
  - match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in h |- *; [reflexivity|].
    move/andP: h => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
  - auto.
Qed.

(** The β-fields whose arguments may be open are the leaves: the field is
    itself the application (its domain list is the one of the field). *)
Definition mvp_is_app (t : term) : bool :=
  match t with tApp _ _ _ _ _ _ _ => true | _ => false end.

Fixpoint mvp_xo_drop_g (wf : nat -> term -> bool) (doms : list term) : nat :=
  match doms with
  | [] => 0
  | B :: l => match mvp_xo_drop_g wf l with 0 => if wf 0 B then 0 else 1 | S n => S (S n) end
  end.

Definition mvp_xo_drop (doms : list term) : nat := mvp_xo_drop_g mvp_wfu doms.

Fixpoint mvp_xo_rels (n k : nat) : list term :=
  match k with 0 => [] | S k => tRel n :: mvp_xo_rels (S n) k end.

(** Run 189 (T1): the strengthening of the domain list.  An entry that is
    not usable ([wf 0 B] false) and that the argument [x] does not mention
    is removed, the others are kept in order.  [mvp_xo_strg wf x i p doms]
    returns the kept entries, the variables they stand for in the full
    list ([tRel (i + k)] for the entry [k]), and the renaming of the
    variables of the full list into the kept one ([tRel p'] for a kept
    entry, a dummy for a removed one); the oracle then reads [x] renamed
    and checks that renaming back gives [x] (the check makes the soundness
    independent of the renaming). *)
Fixpoint mvp_xo_strg (wf : nat -> term -> bool) (x : term) (i p : nat) (doms : list term) :
  list term * list term * list term :=
  match doms with
  | [] => ([], [], [])
  | B :: l =>
    if (if wf 0 B then true else negb (noccur_between i 1 x)) then
      let '(d', s, t) := mvp_xo_strg wf x (S i) (S p) l in (B :: d', tRel i :: s, tRel p :: t)
    else
      let '(d', s, t) := mvp_xo_strg wf x (S i) p l in (d', s, tRel 0 :: t)
  end.

Lemma mvp_xo_strg_spec wf x doms : forall i p,
  let '(d', s, _) := mvp_xo_strg wf x i p doms in
  #|s| = #|d'| /\
  forall j B, nth_error d' j = Some B -> exists k, nth_error s j = Some (tRel (i + k)) /\ nth_error doms k = Some B.
Proof.
  induction doms as [|B l IH]; intros i p; cbn.
  - split; [reflexivity|]. intros j B h. destruct j; discriminate h.
  - match goal with |- context [if ?c then _ else _] => destruct c end.
    + specialize (IH (S i) (S p)). destruct (mvp_xo_strg wf x (S i) (S p) l) as [[d' s] t].
      destruct IH as [el IH]. split; [cbn; rw el; reflexivity|].
      intros [|j] B0 h; cbn in h.
      * injection h as <-. exists 0. split; [rw Nat.add_0_r; reflexivity|reflexivity].
      * destruct (IH j B0 h) as [k [e1 e2]]. exists (S k). split; [cbn; rw e1 Nat.add_succ_r; reflexivity|exact e2].
    + specialize (IH (S i) p). destruct (mvp_xo_strg wf x (S i) p l) as [[d' s] t].
      destruct IH as [el IH]. split; [exact el|].
      intros j B0 h. destruct (IH j B0 h) as [k [e1 e2]]. exists (S k). split; [cbn; rw e1 Nat.add_succ_r; reflexivity|exact e2].
Qed.

Section XO.
Context {orc : mvp_orc} (D : global_declarations).

Fixpoint mvp_xo_ctx (l : list term) : option context :=
  match l with
  | [] => Some []
  | B :: l =>
    match mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B, mvp_xo_ctx l with
    | Some (tSort s), Some Γ => Some (mkdecl (mkBindAnn nAnon (relevance_of_sort s)) None B s :: Γ)
    | _, _ => None
    end
  end.

Lemma mvp_xo_ctx_spec l : forall Γ, mvp_xo_ctx l = Some Γ ->
  map decl_type Γ = l /\ (forall d, In d Γ -> d.(decl_body) = None) /\
  (forall B, In B l -> exists s, mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B = Some (tSort s)).
Proof.
  induction l as [|B l IH]; cbn; intros Γ h.
  - injection h as <-. split; [reflexivity|]. split; [intros d []|intros B []].
  - destruct mvp_infer_cv as [[]|] eqn:ei; try discriminate h.
    destruct (mvp_xo_ctx l) as [Γ'|]; [|discriminate h]. injection h as <-.
    destruct (IH _ eq_refl) as [e1 [e2 e3]]. split; [cbn; by rw e1|]. split.
    + intros d [<-|hin]; [reflexivity|exact (e2 d hin)].
    + intros B' [<-|hin]; [eexists; exact ei|exact (e3 B' hin)].
Qed.

(** Run 53: the conversion of the run 45 δβ oracle ([mvp_cv_d2]), which
    contains [mvp_copy_cv]. *)
Definition mvp_xo_cvy : context -> sort -> term -> term -> bool := mvp_cv_d2 (lookup_global D) mvp_poly_inst D.

Definition mvp_xoko_g (wf : nat -> term -> bool) (cv : context -> sort -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  match ue with
  | Some L =>
    let n := mvp_xo_drop_g wf doms in
    let l := skipn n doms in
    let x0 := mvp_lower n x in
    match mvp_xo_ctx l with
    | Some Γ0 =>
      if subst (mvp_xo_rels n #|l|) 0 x0 == x then if closedn #|l| x0 then
      if forallb (wf 0) l then if forallb (closedu 0) l then if forallb (mvp_levels_xb L) l then
      if closedu 0 x0 then if mvp_levels_xb L x0 then
      if closedu 0 A then if closedn 0 A then if wf 0 A then if mvp_levels_xb L A then
      if mvp_ctx_check_cv (lookup_global D) mvp_poly_inst cv [] Γ0 then
        match mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 A with
        | Some (tSort s) => mvp_check_cvi (lookup_global D) mvp_poly_inst cv Γ0 s x0 A
        | _ => false
        end
      else false else false else false else false else false else false else false else false else false
      else false else false else false
    | None => false
    end
  | None => false
  end.

(** Run 53 (fix 2): the run 52 oracle (closedness test without the
    application case, conversion [mvp_copy_cv]) first, then the one with
    the application case ([mvp_wfu]) and the δβ conversion
    ([mvp_xo_cvy]).  Accepts every input the run 52 oracle accepts
    ([mvp_xoko_of_r52]). *)
Definition mvp_xoko_c (cvy : context -> sort -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  if mvp_xoko_g mvp_wfu_r52 (mvp_copy_cv D) ue doms x A then true else mvp_xoko_g mvp_wfu cvy ue doms x A.

Definition mvp_xoko (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  mvp_xoko_c mvp_xo_cvy ue doms x A.

(** Run 163: the δβ conversion extended by the lowering of a lifted
    inferred type ([mvp_cv_d2u]): an inferred [up context] is compared
    with the expected [list (up context_decl ..)] after removing the lift
    and unfolding [context].  Used by the born route only. *)
Definition mvp_xo_cvu (Γ : context) (s : sort) (T B : term) : bool :=
  if mvp_cv_d2 (lookup_global D) mvp_poly_inst D Γ s T B then true
  else NestedMvpConvD.mvp_cv_d2u (lookup_global D) mvp_poly_inst D Γ s T B.

Lemma mvp_xoko_of_r52 ue doms x A : mvp_xoko_g mvp_wfu_r52 (mvp_copy_cv D) ue doms x A = true -> mvp_xoko ue doms x A = true.
Proof. rw /mvp_xoko /mvp_xoko_c. by move=> ->. Qed.

Lemma mvp_xoko_none doms x A : mvp_xoko None doms x A = false.
Proof. reflexivity. Qed.

Lemma mvp_xoko_g_inv wf cv (hwf : forall k t, wf k t = true -> mvp_wfu k t = true) ue doms x A :
  mvp_xoko_g wf cv ue doms x A = true ->
  { L : LevelSet.t & { n : nat & { Γ0 : context & { x0 : term & { s : sort | ue = Some L /\
    map decl_type Γ0 = skipn n doms /\ (forall d, In d Γ0 -> d.(decl_body) = None) /\
    (forall B, In B (skipn n doms) -> exists s', mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B = Some (tSort s')) /\
    x = subst (mvp_xo_rels n #|Γ0|) 0 x0 /\ closedn #|Γ0| x0 /\
    forallb (mvp_wfu 0) (skipn n doms) /\ forallb (closedu 0) (skipn n doms) /\ forallb (mvp_levels_xb L) (skipn n doms) /\
    closedu 0 x0 /\ mvp_levels_xb L x0 /\ closedu 0 A /\ closedn 0 A /\ mvp_wfu 0 A /\ mvp_levels_xb L A /\
    mvp_ctx_check_cv (lookup_global D) mvp_poly_inst cv [] Γ0 /\
    mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 A = Some (tSort s) /\
    mvp_check_cvi (lookup_global D) mvp_poly_inst cv Γ0 s x0 A } } } } }.
Proof.
  have hwl : forall l, forallb (wf 0) l = true -> forallb (mvp_wfu 0) l = true.
  { intros l0 hl0. apply forallb_forall => t ht. exact (hwf 0 t (proj1 (forallb_forall _ _) hl0 t ht)). }
  rw /mvp_xoko_g. destruct ue as [L|]; [|discriminate]. cbv zeta.
  destruct (mvp_xo_ctx _) as [Γ0|] eqn:eΓ; [|discriminate].
  destruct (mvp_xo_ctx_spec _ _ eΓ) as [em [eb ei]].
  have el : #|skipn (mvp_xo_drop_g wf doms) doms| = #|Γ0| by rw -em length_map.
  rw el. intros h.
  repeat match type of h with context [if ?b then _ else _] =>
    lazymatch type of b with bool => let e := fresh "e" in destruct b eqn:e; [|discriminate h] end end.
  destruct (mvp_infer_cv _ _ _ Γ0 A) as [T0|] eqn:eA; [|discriminate h].
  destruct T0; try discriminate h.
  exists L, (mvp_xo_drop_g wf doms), Γ0, (mvp_lower (mvp_xo_drop_g wf doms) x). eexists.
  repeat split; try eassumption; try (apply hwl; eassumption); try (apply hwf; eassumption).
  symmetry. exact (eqb_eq _ _ e).
Qed.

Lemma mvp_xoko_c_inv cvy ue doms x A : mvp_xoko_c cvy ue doms x A = true ->
  { b : bool & { L : LevelSet.t & { n : nat & { Γ0 : context & { x0 : term & { s : sort | ue = Some L /\
    map decl_type Γ0 = skipn n doms /\ (forall d, In d Γ0 -> d.(decl_body) = None) /\
    (forall B, In B (skipn n doms) -> exists s', mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B = Some (tSort s')) /\
    x = subst (mvp_xo_rels n #|Γ0|) 0 x0 /\ closedn #|Γ0| x0 /\
    forallb (mvp_wfu 0) (skipn n doms) /\ forallb (closedu 0) (skipn n doms) /\ forallb (mvp_levels_xb L) (skipn n doms) /\
    closedu 0 x0 /\ mvp_levels_xb L x0 /\ closedu 0 A /\ closedn 0 A /\ mvp_wfu 0 A /\ mvp_levels_xb L A /\
    mvp_ctx_check_cv (lookup_global D) mvp_poly_inst (if b then cvy else mvp_copy_cv D) [] Γ0 /\
    mvp_infer_cv (lookup_global D) mvp_poly_inst (if b then cvy else mvp_copy_cv D) Γ0 A = Some (tSort s) /\
    mvp_check_cvi (lookup_global D) mvp_poly_inst (if b then cvy else mvp_copy_cv D) Γ0 s x0 A } } } } } }.
Proof.
  rw /mvp_xoko_c. destruct (mvp_xoko_g mvp_wfu_r52 (mvp_copy_cv D) ue doms x A) eqn:e0.
  - intros _. exists false. exact (mvp_xoko_g_inv _ _ mvp_wfu_of_r52 _ _ _ _ e0).
  - intros h. exists true. exact (mvp_xoko_g_inv _ _ (fun _ _ h => h) _ _ _ _ h).
Qed.

Lemma mvp_xoko_inv ue doms x A : mvp_xoko ue doms x A = true ->
  { b : bool & { L : LevelSet.t & { n : nat & { Γ0 : context & { x0 : term & { s : sort | ue = Some L /\
    map decl_type Γ0 = skipn n doms /\ (forall d, In d Γ0 -> d.(decl_body) = None) /\
    (forall B, In B (skipn n doms) -> exists s', mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B = Some (tSort s')) /\
    x = subst (mvp_xo_rels n #|Γ0|) 0 x0 /\ closedn #|Γ0| x0 /\
    forallb (mvp_wfu 0) (skipn n doms) /\ forallb (closedu 0) (skipn n doms) /\ forallb (mvp_levels_xb L) (skipn n doms) /\
    closedu 0 x0 /\ mvp_levels_xb L x0 /\ closedu 0 A /\ closedn 0 A /\ mvp_wfu 0 A /\ mvp_levels_xb L A /\
    mvp_ctx_check_cv (lookup_global D) mvp_poly_inst (if b then mvp_xo_cvy else mvp_copy_cv D) [] Γ0 /\
    mvp_infer_cv (lookup_global D) mvp_poly_inst (if b then mvp_xo_cvy else mvp_copy_cv D) Γ0 A = Some (tSort s) /\
    mvp_check_cvi (lookup_global D) mvp_poly_inst (if b then mvp_xo_cvy else mvp_copy_cv D) Γ0 s x0 A } } } } } }.
Proof. exact (mvp_xoko_c_inv mvp_xo_cvy ue doms x A). Qed.

(** Run 189 (T1): the open-argument oracle after the strengthening of the
    domain list ([mvp_xo_strg] at [mvp_wfu]): the removed entries are the
    unusable ones the argument does not mention, so that the drop of
    [mvp_xo_drop_g] no longer cuts at them. *)
Definition mvp_xoko_s (cvy : context -> sort -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  let '(d', s, t) := mvp_xo_strg mvp_wfu x 0 0 doms in
  let x' := subst t 0 x in
  if subst s 0 x' == x then mvp_xoko_c cvy ue d' x' A else false.

Lemma mvp_xoko_s_inv cvy ue doms x A : mvp_xoko_s cvy ue doms x A = true ->
  { d' : list term & { s : list term & { x' : term |
    #|s| = #|d'| /\
    (forall j B, nth_error d' j = Some B -> exists k, nth_error s j = Some (tRel k) /\ nth_error doms k = Some B) /\
    x = subst s 0 x' /\ mvp_xoko_c cvy ue d' x' A = true } } }.
Proof.
  rw /mvp_xoko_s. have hs := mvp_xo_strg_spec mvp_wfu x doms 0 0.
  destruct (mvp_xo_strg mvp_wfu x 0 0 doms) as [[d' s] t].
  destruct hs as [el hn].
  destruct (subst s 0 (subst t 0 x) == x) eqn:e; [|discriminate].
  intros h. exists d', s, (subst t 0 x). split; [exact el|]. split; [exact hn|].
  split; [symmetry; exact (eqb_eq _ _ e)|exact h].
Qed.
(** Run 204 (C2b, ctor 16 of the convSpec0 copies): the open-argument
    oracle with the level test as a parameter ([mvp_xoko_gl], the text of
    [mvp_xoko_g] with [mvp_levels_xb] abstracted), and its instance at the
    level test that also admits [Prop] under the switch [p]
    ([mvp_levels_wbx p]); [p] is read as [mvp_px], whose soundness gives
    [use_sprop = false] ([mvp_xoko_cl_typed]).  Used by the born
    certificate only ([born_xokc]). *)
Definition mvp_xoko_gl (lv : LevelSet.t -> term -> bool) (wf : nat -> term -> bool) (cv : context -> sort -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  match ue with
  | Some L =>
    let n := mvp_xo_drop_g wf doms in
    let l := skipn n doms in
    let x0 := mvp_lower n x in
    match mvp_xo_ctx l with
    | Some Γ0 =>
      if subst (mvp_xo_rels n #|l|) 0 x0 == x then if closedn #|l| x0 then
      if forallb (wf 0) l then if forallb (closedu 0) l then if forallb (lv L) l then
      if closedu 0 x0 then if lv L x0 then
      if closedu 0 A then if closedn 0 A then if wf 0 A then if lv L A then
      if mvp_ctx_check_cv (lookup_global D) mvp_poly_inst cv [] Γ0 then
        match mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 A with
        | Some (tSort s) => mvp_check_cvi (lookup_global D) mvp_poly_inst cv Γ0 s x0 A
        | _ => false
        end
      else false else false else false else false else false else false else false else false else false
      else false else false else false
    | None => false
    end
  | None => false
  end.

Definition mvp_xoko_cl (p : bool) (cvy : context -> sort -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : bool :=
  if mvp_xoko_gl (mvp_levels_wbx p) mvp_wfu_r52 (mvp_copy_cv D) ue doms x A then true
  else mvp_xoko_gl (mvp_levels_wbx p) mvp_wfu cvy ue doms x A.

Lemma mvp_xoko_gl_inv lv wf cv (hwf : forall k t, wf k t = true -> mvp_wfu k t = true) ue doms x A :
  mvp_xoko_gl lv wf cv ue doms x A = true ->
  { L : LevelSet.t & { n : nat & { Γ0 : context & { x0 : term & { s : sort | ue = Some L /\
    map decl_type Γ0 = skipn n doms /\ (forall d, In d Γ0 -> d.(decl_body) = None) /\
    (forall B, In B (skipn n doms) -> exists s', mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B = Some (tSort s')) /\
    x = subst (mvp_xo_rels n #|Γ0|) 0 x0 /\ closedn #|Γ0| x0 /\
    forallb (mvp_wfu 0) (skipn n doms) /\ forallb (closedu 0) (skipn n doms) /\ forallb (lv L) (skipn n doms) /\
    closedu 0 x0 /\ lv L x0 /\ closedu 0 A /\ closedn 0 A /\ mvp_wfu 0 A /\ lv L A /\
    mvp_ctx_check_cv (lookup_global D) mvp_poly_inst cv [] Γ0 /\
    mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 A = Some (tSort s) /\
    mvp_check_cvi (lookup_global D) mvp_poly_inst cv Γ0 s x0 A } } } } }.
Proof.
  have hwl : forall l, forallb (wf 0) l = true -> forallb (mvp_wfu 0) l = true.
  { intros l0 hl0. apply forallb_forall => t ht. exact (hwf 0 t (proj1 (forallb_forall _ _) hl0 t ht)). }
  rw /mvp_xoko_gl. destruct ue as [L|]; [|discriminate]. cbv zeta.
  destruct (mvp_xo_ctx _) as [Γ0|] eqn:eΓ; [|discriminate].
  destruct (mvp_xo_ctx_spec _ _ eΓ) as [em [eb ei]].
  have el : #|skipn (mvp_xo_drop_g wf doms) doms| = #|Γ0| by rw -em length_map.
  rw el. intros h.
  repeat match type of h with context [if ?b then _ else _] =>
    lazymatch type of b with bool => let e := fresh "e" in destruct b eqn:e; [|discriminate h] end end.
  destruct (mvp_infer_cv _ _ _ Γ0 A) as [T0|] eqn:eA; [|discriminate h].
  destruct T0; try discriminate h.
  exists L, (mvp_xo_drop_g wf doms), Γ0, (mvp_lower (mvp_xo_drop_g wf doms) x). eexists.
  repeat split; try eassumption; try (apply hwl; eassumption); try (apply hwf; eassumption).
  symmetry. exact (eqb_eq _ _ e).
Qed.

Lemma mvp_xoko_cl_inv p cvy ue doms x A : mvp_xoko_cl p cvy ue doms x A = true ->
  { b : bool & { L : LevelSet.t & { n : nat & { Γ0 : context & { x0 : term & { s : sort | ue = Some L /\
    map decl_type Γ0 = skipn n doms /\ (forall d, In d Γ0 -> d.(decl_body) = None) /\
    (forall B, In B (skipn n doms) -> exists s', mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B = Some (tSort s')) /\
    x = subst (mvp_xo_rels n #|Γ0|) 0 x0 /\ closedn #|Γ0| x0 /\
    forallb (mvp_wfu 0) (skipn n doms) /\ forallb (closedu 0) (skipn n doms) /\ forallb (mvp_levels_wbx p L) (skipn n doms) /\
    closedu 0 x0 /\ mvp_levels_wbx p L x0 /\ closedu 0 A /\ closedn 0 A /\ mvp_wfu 0 A /\ mvp_levels_wbx p L A /\
    mvp_ctx_check_cv (lookup_global D) mvp_poly_inst (if b then cvy else mvp_copy_cv D) [] Γ0 /\
    mvp_infer_cv (lookup_global D) mvp_poly_inst (if b then cvy else mvp_copy_cv D) Γ0 A = Some (tSort s) /\
    mvp_check_cvi (lookup_global D) mvp_poly_inst (if b then cvy else mvp_copy_cv D) Γ0 s x0 A } } } } } }.
Proof.
  rw /mvp_xoko_cl. destruct (mvp_xoko_gl (mvp_levels_wbx p) mvp_wfu_r52 (mvp_copy_cv D) ue doms x A) eqn:e0.
  - intros _. exists false. exact (mvp_xoko_gl_inv _ _ _ mvp_wfu_of_r52 _ _ _ _ e0).
  - intros h. exists true. exact (mvp_xoko_gl_inv _ _ _ (fun _ _ h => h) _ _ _ _ h).
Qed.

End XO.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (D : global_declarations)
  (hlk : forall k, lookup_global D k = lookup_env Σ.1 k)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_xo_cvy_sound : mvp_cv_sound Σ (mvp_xo_cvy D).
Proof. exact (NestedMvpConvD.mvp_cv_d2_sound (hup := hup) (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) D). Qed.

Lemma mvp_xo_cvu_sound : mvp_cv_sound Σ (mvp_xo_cvu D).
Proof.
  intros Γ s T B h. rw /mvp_xo_cvu in h. destruct (mvp_cv_d2 _ _ D Γ s T B) eqn:e.
  - exact (NestedMvpConvD.mvp_cv_d2_sound (hup := hup) (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) D Γ s T B e).
  - exact (NestedMvpConvD.mvp_cv_d2u_sound (hup := hup) (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) D Γ s T B h).
Qed.

Lemma mvp_xoko_c_typed cvy (hcvy : mvp_cv_sound Σ cvy) ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) doms x A : mvp_xoko_c D cvy ue doms x A = true ->
  { n : nat & { Γ0 : context & { x0 : term &
    (map decl_type Γ0 = skipn n doms) × (forall d, In d Γ0 -> d.(decl_body) = None) ×
    (x = subst (mvp_xo_rels n #|Γ0|) 0 x0) × (closedn #|Γ0| x0) ×
    (forallb (mvp_wfu 0) (skipn n doms)) × (forallb (closedu 0) (skipn n doms)) ×
    (closedu 0 x0) × (closedu 0 A) × (closedn 0 A) × (mvp_wfu 0 A) ×
    wf_local Σ Γ0 × Σ ;;; Γ0 |- x0 : A × { s : sort & Σ ;;; Γ0 |- A : tSort s } ×
    (forall B, In B (skipn n doms) -> { s : sort & Σ ;;; [] |- B : tSort s }) } } }.
Proof.
  intros h. destruct (mvp_xoko_c_inv D cvy ue doms x A h) as
    (b & L & n & Γ0 & x0 & s & eL & em & eb & ei & ex & hcl & hwf & hcu & hlv & hcux & hlvx & hcuA & hclA & hwA & hlvA & hctx & hinf & hck).
  exists n, Γ0, x0.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  set cv := (if b then cvy else mvp_copy_cv D) in hctx hinf hck.
  have hcvs : mvp_cv_sound Σ cv.
  { rw /cv. destruct b.
    - exact hcvy.
    - exact (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) D). }
  have hw : wf_local Σ Γ0.
  { rw -(app_context_nil_l Γ0). refine (mvp_ctx_check_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvs [] Γ0 hctx localenv_nil _).
    apply forallb_forall. intros d hd.
    apply (mvp_levels_xb_wf Σ L _ hL).
    have hin : In d.(decl_type) (skipn n doms) by rw -em; exact (in_map decl_type _ _ hd).
    exact (proj1 (forallb_forall _ _) hlv _ hin). }
  have tA : Σ ;;; Γ0 |- A : tSort s.
  { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvs
      A Γ0 _ hinf hw (mvp_levels_xb_wf Σ L _ hL hlvA)). }
  have tx : Σ ;;; Γ0 |- x0 : A.
  { move: hck. rw /mvp_check_cvi.
    destruct (mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 x0) as [T0|] eqn:ha; [|discriminate].
    intros hc.
    have ta : Σ ;;; Γ0 |- x0 : T0.
    { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvs
        x0 _ _ ha hw (mvp_levels_xb_wf Σ L _ hL hlvx)). }
    exact (mvp_cmp_cv_sound Σ _ hcvs _ s x0 T0 A hc hw ta tA). }
  have tl : forall B, In B (skipn n doms) -> { s : sort & Σ ;;; [] |- B : tSort s }.
  { intros B hB.
    have hex := ei B hB.
    destruct (mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B) as [T|] eqn:eB;
      [|exfalso; destruct hex as [? es]; discriminate es].
    destruct T; try (exfalso; destruct hex as [? es]; discriminate es).
    eexists.
    exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _
      (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) D)
      B [] _ eB localenv_nil (mvp_levels_xb_wf Σ L _ hL (proj1 (forallb_forall _ _) hlv _ hB))). }
  repeat split; try assumption. exists s. exact tA.
Qed.

Lemma mvp_xoko_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) doms x A : mvp_xoko D ue doms x A = true ->
  { n : nat & { Γ0 : context & { x0 : term &
    (map decl_type Γ0 = skipn n doms) × (forall d, In d Γ0 -> d.(decl_body) = None) ×
    (x = subst (mvp_xo_rels n #|Γ0|) 0 x0) × (closedn #|Γ0| x0) ×
    (forallb (mvp_wfu 0) (skipn n doms)) × (forallb (closedu 0) (skipn n doms)) ×
    (closedu 0 x0) × (closedu 0 A) × (closedn 0 A) × (mvp_wfu 0 A) ×
    wf_local Σ Γ0 × Σ ;;; Γ0 |- x0 : A × { s : sort & Σ ;;; Γ0 |- A : tSort s } ×
    (forall B, In B (skipn n doms) -> { s : sort & Σ ;;; [] |- B : tSort s }) } } }.
Proof. exact (mvp_xoko_c_typed (mvp_xo_cvy D) mvp_xo_cvy_sound ue hue doms x A). Qed.
(** Run 204: the typing reading of [mvp_xoko_cl] (the proof of
    [mvp_xoko_c_typed] at the level test [mvp_levels_wbx p]). *)
Lemma mvp_xoko_cl_typed (p : bool) (hp : p -> use_sprop = false) cvy (hcvy : mvp_cv_sound Σ cvy) ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) doms x A : mvp_xoko_cl D p cvy ue doms x A = true ->
  { n : nat & { Γ0 : context & { x0 : term &
    (map decl_type Γ0 = skipn n doms) × (forall d, In d Γ0 -> d.(decl_body) = None) ×
    (x = subst (mvp_xo_rels n #|Γ0|) 0 x0) × (closedn #|Γ0| x0) ×
    (forallb (mvp_wfu 0) (skipn n doms)) × (forallb (closedu 0) (skipn n doms)) ×
    (closedu 0 x0) × (closedu 0 A) × (closedn 0 A) × (mvp_wfu 0 A) ×
    wf_local Σ Γ0 × Σ ;;; Γ0 |- x0 : A × { s : sort & Σ ;;; Γ0 |- A : tSort s } ×
    (forall B, In B (skipn n doms) -> { s : sort & Σ ;;; [] |- B : tSort s }) } } }.
Proof.
  intros h. destruct (mvp_xoko_cl_inv D p cvy ue doms x A h) as
    (b & L & n & Γ0 & x0 & s & eL & em & eb & ei & ex & hcl & hwf & hcu & hlv & hcux & hlvx & hcuA & hclA & hwA & hlvA & hctx & hinf & hck).
  exists n, Γ0, x0.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  set cv := (if b then cvy else mvp_copy_cv D) in hctx hinf hck.
  have hcvs : mvp_cv_sound Σ cv.
  { rw /cv. destruct b.
    - exact hcvy.
    - exact (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) D). }
  have hw : wf_local Σ Γ0.
  { rw -(app_context_nil_l Γ0). refine (mvp_ctx_check_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvs [] Γ0 hctx localenv_nil _).
    apply forallb_forall. intros d hd.
    apply (mvp_levels_wbx_wf Σ p L _ hp hL).
    have hin : In d.(decl_type) (skipn n doms) by rw -em; exact (in_map decl_type _ _ hd).
    exact (proj1 (forallb_forall _ _) hlv _ hin). }
  have tA : Σ ;;; Γ0 |- A : tSort s.
  { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvs
      A Γ0 _ hinf hw (mvp_levels_wbx_wf Σ p L _ hp hL hlvA)). }
  have tx : Σ ;;; Γ0 |- x0 : A.
  { move: hck. rw /mvp_check_cvi.
    destruct (mvp_infer_cv (lookup_global D) mvp_poly_inst cv Γ0 x0) as [T0|] eqn:ha; [|discriminate].
    intros hc.
    have ta : Σ ;;; Γ0 |- x0 : T0.
    { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _ hcvs
        x0 _ _ ha hw (mvp_levels_wbx_wf Σ p L _ hp hL hlvx)). }
    exact (mvp_cmp_cv_sound Σ _ hcvs _ s x0 T0 A hc hw ta tA). }
  have tl : forall B, In B (skipn n doms) -> { s : sort & Σ ;;; [] |- B : tSort s }.
  { intros B hB.
    have hex := ei B hB.
    destruct (mvp_infer_cv (lookup_global D) mvp_poly_inst (mvp_copy_cv D) [] B) as [T|] eqn:eB;
      [|exfalso; destruct hex as [? es]; discriminate es].
    destruct T; try (exfalso; destruct hex as [? es]; discriminate es).
    eexists.
    exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) _
      (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ hlk (mvp_poly_inst_sound Σ) D)
      B [] _ eB localenv_nil (mvp_levels_wbx_wf Σ p L _ hp hL (proj1 (forallb_forall _ _) hlv _ hB))). }
  repeat split; try assumption. exists s. exact tA.
Qed.
End Sound.
