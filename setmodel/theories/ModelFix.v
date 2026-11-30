(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelRel.

(** * Blocks of fixpoints in the model

    A block of fixpoints denotes the unique solution of its equations
    ([ModelInterp.fix_val]).  The solution is built by recursion on the
    values of the inductive type the block recurses on: the value at a
    constructor value is the block's branch for that constructor, read with
    the induction hypotheses bound to the values at the constructor's
    recursive arguments. *)

(** The first [m] products of a type, each into a proposition, resp. into
    a type: the kernel's, which checks them of a recursor-shaped block. *)
Abbreviation proprods := FixShape.proprods.
Abbreviation relprods := FixShape.relprods.

Module ModelFix (Import Z : IZFU).
Include ModelRel.ModelRel Z.
Import L.

Set Default Goal Selector "!".

(** ** Well-founded recursion

    Over the elements [t] of a predicate [L] with a well-founded relation
    [child], a step [H] that preserves an invariant [Inv] and only reads its
    argument at the children of [t], where it satisfies the invariant,
    determines a unique function [rval] with [rval t ≡ H t rval].  Its graph
    is the least relation closed under the step. *)

Section WfRec.
  Context {T : Set} (L : T -> SProp) (child : T -> T -> SProp).
  Context (hwf : forall P : T -> SProp,
    (forall t, L t -> (forall c, child c t -> P c) -> P t) -> forall t, L t -> P t).
  Context (H : T -> (T -> ZFSet) -> ZFSet) (Inv : T -> ZFSet -> SProp).
  Context (Hinv : forall t f, L t -> (forall c, child c t -> Inv c (f c)) -> Inv t (H t f)).
  Context (Hext : forall t f f', L t -> (forall c, child c t -> Inv c (f c)) ->
    (forall c, child c t -> f c ≡ f' c) -> H t f ≡ H t f').

  Definition rclosed (Q : T -> ZFSet -> SProp) : SProp :=
    forall t (f : T -> ZFSet), L t -> (forall c, child c t -> Q c (f c)) -> Q t (H t f).

  Definition rgraph (t : T) (y : ZFSet) : SProp := forall Q, rclosed Q -> Q t y.

  Lemma rgraph_closed : rclosed rgraph.
  Proof. intros t f hL hc Q hQ. apply hQ; [exact hL|]. intros c hcc. exact (hc c hcc Q hQ). Qed.

  Lemma rgraph_inv t y : rgraph t y ->
    L t ∧ exS (T -> ZFSet) (fun f => (forall c, child c t -> rgraph c (f c)) ∧ y ≡ H t f).
  Proof.
    intros h.
    pose (Q := fun t y => rgraph t y ∧
      (L t ∧ exS (T -> ZFSet) (fun f => (forall c, child c t -> rgraph c (f c)) ∧ y ≡ H t f))).
    assert (hQ : rclosed Q).
    { intros t' f hL hc. split.
      - apply rgraph_closed; [exact hL|]. intros c hcc. exact (fstS (hc c hcc)).
      - split; [exact hL|]. exists f. split; [intros c hcc; exact (fstS (hc c hcc))|reflexivity]. }
    exact (sndS (h Q hQ)).
  Qed.

  Lemma rgraph_inv' t y : rgraph t y -> Inv t y.
  Proof. intros h. exact (h Inv Hinv). Qed.

  Definition rval (t : T) : ZFSet := ⋃ (ZFreplacement oneS (fun _ y => rgraph t y)).

  Lemma rval_of t y : rgraph t y -> (forall y', rgraph t y' -> y' ≡ y) -> rval t ≡ y.
  Proof.
    intros hy hu. unfold rval.
    assert (hex : ∀ x ∈ oneS, exU ZFSet (fun y => rgraph t y)).
    { intros _ _. exists y. split; [exact hy|]. intros y' hy'. exact (sym (hu y' hy')). }
    assert (e : ZFreplacement oneS (fun _ y => rgraph t y) ≡ setSingl y).
    { apply ZFext.
      - intros z hz. apply (ZFinreplacement _ _ _ hex) in hz. destruct hz as [_ [_ hz]].
        apply inSetSingl. exact (hu z hz).
      - intros z hz. apply inSetSingl in hz. apply (ZFinreplacement _ _ _ hex).
        exists ∅. split; [exact empty_in_oneS|]. exact (transpS (rgraph t) (sym hz) hy). }
    exact (trans (fequal ⋃ e) (union_singl y)).
  Qed.

  Lemma rgraph_unique : forall t, L t -> rgraph t (H t rval) ∧ (forall y, rgraph t y -> y ≡ H t rval).
  Proof.
    apply hwf. intros t hL IH.
    assert (hc : forall c, child c t -> rgraph c (rval c)).
    { intros c hcc. destruct (IH c hcc) as [h1 h2]. exact (transpS (rgraph c) (sym (rval_of _ _ h1 h2)) h1). }
    split; [exact (rgraph_closed t rval hL hc)|].
    intros y hy. destruct (rgraph_inv t y hy) as [_ [f [hf e]]]. refine (trans e _).
    apply Hext; [exact hL|intros c hcc; exact (rgraph_inv' _ _ (hf c hcc))|]. intros c hcc. destruct (IH c hcc) as [h1 h2].
    exact (trans (h2 _ (hf c hcc)) (sym (rval_of _ _ h1 h2))).
  Qed.

  Lemma rval_eq t : L t -> rval t ≡ H t rval.
  Proof. intros hL. destruct (rgraph_unique t hL) as [h1 h2]. exact (rval_of _ _ h1 h2). Qed.

  (** What the step preserves, given it at the children, holds of [rval]. *)
  Lemma rval_in (P : T -> ZFSet -> SProp) :
    (forall t f, L t -> (forall c, child c t -> P c (f c)) -> P t (H t f)) ->
    forall t, L t -> P t (rval t).
  Proof.
    intros hP. apply hwf. intros t hL IH.
    refine (transpS (P t) (sym (rval_eq t hL)) _). exact (hP t rval hL IH).
  Qed.

  (** Any function that satisfies the equation is [rval]. *)
  Lemma rval_unique (F : T -> ZFSet) :
    (forall t, L t -> F t ≡ H t F) -> forall t, L t -> F t ≡ rval t.
  Proof.
    intros hF.
    enough (h : forall t, L t -> F t ≡ rval t ∧ Inv t (rval t)) by (intros t hL; exact (fstS (h t hL))).
    apply hwf. intros t hL IH.
    destruct (rgraph_unique t hL) as [h1 h2].
    split; [|exact (rgraph_inv' _ _ (transpS (rgraph t) (sym (rval_of _ _ h1 h2)) h1))].
    refine (trans (hF t hL) (trans _ (sym (rval_eq t hL)))).
    apply sym, Hext; [exact hL|intros c hcc; exact (sndS (IH c hcc))|intros c hcc; exact (sym (fstS (IH c hcc)))].
  Qed.
End WfRec.

(** ** Induction on the values of a block

    The children of a value [x] of a block's [j]-th type are the values
    that every family [R] holds of when [x] is built from [R]'s values: the
    values of its recursive arguments, at the tuples of their domains.  On
    the least fixed point, they are well founded. *)

Lemma vagree_refl' w : vagree w w.
Proof. split; reflexivity. Qed.

Lemma vagree_trans'' w1 w2 w3 : vagree w1 w2 -> vagree w2 w3 -> vagree w1 w3.
Proof. intros [h1 h2] [h3 h4]. split; intros; [now rw h1 h3|now rw h2 h4]. Qed.

Definition bnode : Set := (nat * list ZFSet * ZFSet)%type.

Section BlockWf.
  Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).
  Context (hg0 : genv_ok g0).
  Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
  Context (hpar : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl)).
  Context (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)).

  Definition bchild (w : valuation) (c t : bnode) : SProp :=
    let '(j', a', x') := c in
    let '(j, a, x) := t in
    match nth_error mdecl.(ind_bodies) j with
    | Some idecl => forall R : vfam, vfam_inv R ->
        x ∈ ind_sem_v (gV g0 kn mdecl R) mdecl idecl w a -> R w j' a' x'
    | None => TrueS
    end.

  Definition bL (w : valuation) (t : bnode) : SProp :=
    let '(j, a, x) := t in block_lfp g0 kn mdecl w j a x.

  Lemma block_wf_ind w (P : bnode -> SProp) :
    (forall t, bL w t -> (forall c, bchild w c t -> P c) -> P t) -> forall t, bL w t -> P t.
  Proof.
    intros hP.
    pose (R := fun w1 j a x => block_lfp g0 kn mdecl w1 j a x ∧ (vagree w1 w -> P (j, a, x))).
    assert (hRi : vfam_inv R).
    { intros w1 w2 h12 j a x [h1 h2]. split; [exact (block_lfp_inv _ _ _ w1 w2 h12 j a x h1)|].
      intros h2w. apply h2. exact (vagree_trans'' _ _ _ h12 h2w). }
    assert (hRl : vfam_le R (block_lfp g0 kn mdecl)) by (intros w1 j a x h; exact (fstS h)).
    assert (hRc : vfam_le (blockΨ g0 kn mdecl R) R).
    { intros w1 j a x h. split.
      - apply (block_lfp_closed g0 kn mdecl hnpars hpar hpos).
        exact (blockΨ_mono g0 kn mdecl hnpars hpar hpos R _ hRl w1 j a x h).
      - intros hw.
        have h1 := blockΨ_inv g0 kn mdecl hg0 R hRi w1 w hw j a x h.
        apply hP.
        + apply (block_lfp_closed g0 kn mdecl hnpars hpar hpos).
          exact (blockΨ_mono g0 kn mdecl hnpars hpar hpos R _ hRl w j a x h1).
        + intros [[j2 a2] x2] hc. cbn in hc. unfold blockΨ in h1.
          destruct (nth_error (ind_bodies mdecl) j) as [idecl|]; [|destruct h1].
          destruct h1 as [_ [_ [hx _]]].
          exact (sndS (hc R hRi hx) (vagree_refl' w)). }
    intros [[j a] x] hL.
    exact (sndS (block_lfp_least g0 kn mdecl R hRi hRc w j a x hL) (vagree_refl' w)).
  Qed.
End BlockWf.

(** ** Closed forms of typing judgments

    A function [it_mkLambda_or_LetIn Δ T s t] in its product type gives, at
    every assignment of [Δ], its body in its type: the one proof [∅] when
    the type is a proposition. *)

Section ClosedForm.
  Context (g : genv) (v : valuation).

  Lemma sat_ass_app E Δ Δ' :
    sat_ass g v E (Δ ++ Δ') -> sat_ass g v E Δ ∧ sat_ass g v (fun i => E (#|Δ| + i)) Δ'.
  Proof.
    induction Δ as [|d Δ IH] in E |- *; cbn; intros h; [split; [exact ttS|exact h]|].
    destruct h as [h1 h2]. destruct (IH _ h1) as [h3 h4].
    split; [split; [exact h3|exact h2]|exact h4].
  Qed.

  Lemma it_type_sort Δ T s : (it_type_of_lambda_or_LetIn Δ (T, s)).2 = it_sort_of_prod Δ s.
  Proof.
    unfold it_type_of_lambda_or_LetIn, it_sort_of_prod.
    induction Δ as [|d Δ IH] in T, s |- *; cbn; [reflexivity|].
    destruct (type_of_lambda_or_LetIn d (T, s)) as [T' s'] eqn:e.
    rw IH. f_equal. unfold type_of_lambda_or_LetIn, sort_of_prod_or_LetIn in *.
    destruct decl_body; cbn in e; injection e as _ <-; reflexivity.
  Qed.

  Lemma ctx_env_snoc n vals a a' γ i :
    #|vals| = n -> a' ≡ a ->
    ctx_env (n + 1) (vals ++ [a]) γ i ≡ ctx_env n vals (scons a' γ) i.
  Proof.
    intros hl ea. unfold ctx_env.
    destruct (Nat.ltb_spec i (n + 1)), (Nat.ltb_spec i n); try lia.
    - rw app_nth1; [lia|reflexivity].
    - replace i with n by lia. rw app_nth2; [lia|]. rw hl Nat.sub_diag. cbn. now replace (n - n) with 0 by lia.
    - destruct (i - n) as [|j] eqn:hj; [lia|]. cbn. now replace (i - (n + 1)) with j by lia.
  Qed.

  Definition lam_prod_hyp (Δ : context) (t T : term) (s : sort) (γ : nat -> ZFSet) : SProp :=
    if Sort.is_propositional s then ∅ ∈ interp g v γ (it_mkProd_or_LetIn Δ s T)
    else interp g v γ (it_mkLambda_or_LetIn Δ T s t) ∈ interp g v γ (it_mkProd_or_LetIn Δ s T).

  Definition lam_prod_concl (t T : term) (s : sort) (E : nat -> ZFSet) : SProp :=
    if Sort.is_propositional s then ∅ ∈ interp g v E T else interp g v E t ∈ interp g v E T.

  Lemma lam_prod_concl_ext t T s E E' :
    (forall i, E i ≡ E' i) -> lam_prod_concl t T s E -> lam_prod_concl t T s E'.
  Proof.
    intros e. unfold lam_prod_concl. destruct Sort.is_propositional.
    - apply transpS. now apply interp_ext.
    - apply transp2S; now apply interp_ext.
  Qed.

  Lemma lam_prod_inst_box Δ : forall vals, #|vals| = #|Δ| ->
    Box (forall t T s γ, lam_prod_hyp Δ t T s γ -> sat_ass g v (ctx_env #|Δ| vals γ) Δ ->
           lam_prod_concl t T s (ctx_env #|Δ| vals γ)).
  Proof.
    induction Δ as [|d Δ IH] using rev_ind; intros vals hl.
    - destruct vals; [|discriminate]. constructor. intros t T s γ h _.
      apply (lam_prod_concl_ext _ _ _ γ).
      { intros i. unfold ctx_env. cbn. now rw Nat.sub_0_r. }
      exact h.
    - rw length_app in hl. cbn in hl.
      destruct vals as [|a vals _] using rev_ind; [cbn in hl; lia|].
      rw length_app in hl. cbn in hl.
      destruct (IH vals ltac:(lia)) as [IH'].
      constructor. intros t T s γ h hs.
      rw !length_app. cbn [length].
      rw length_app in hs. cbn [length] in hs.
      destruct (sat_ass_app _ _ _ hs) as [hs1 hs2]. cbn in hs2. destruct hs2 as [_ hd].
      unfold lam_prod_hyp in h.
      rw it_mkLambda_or_LetIn_app it_mkProd_or_LetIn_app it_type_sort in h. cbn in h.
      assert (eE : forall i, ctx_env (#|Δ| + 1) (vals ++ [a]) γ (#|Δ| + S i) ≡ γ i).
      { intros i. unfold ctx_env. destruct (Nat.ltb_spec (#|Δ| + S i) (#|Δ| + 1)); [lia|].
        now replace (#|Δ| + S i - (#|Δ| + 1)) with i by lia. }
      assert (ea : ctx_env (#|Δ| + 1) (vals ++ [a]) γ (#|Δ| + 0) ≡ a).
      { unfold ctx_env. destruct (Nat.ltb_spec (#|Δ| + 0) (#|Δ| + 1)); [|lia].
        rw app_nth2; [lia|]. replace (#|Δ| + 0 - #|vals|) with 0 by lia. reflexivity. }
      destruct d as [na [b|] ty sd]; cbn in h, hd.
      + (* a let *)
        have hb := trans (sym ea) (trans hd (interp_ext _ _ _ _ _ eE)).
        apply (lam_prod_concl_ext _ _ _ (ctx_env #|Δ| vals (scons (interp g v γ b) γ))).
        { intros i. apply sym. apply ctx_env_snoc; [lia|exact (sym hb)]. }
        apply IH'; [exact h|].
        refine (sat_ass_ext _ _ _ _ _ _ hs1). intros i. apply ctx_env_snoc; [lia|exact (sym hb)].
      + (* an assumption *)
        have ha := transp2S (fun x X => x ∈ X) ea (interp_ext _ _ _ _ _ eE) hd.
        apply (lam_prod_concl_ext _ _ _ (ctx_env #|Δ| vals (scons a γ))).
        { intros i. apply sym. apply ctx_env_snoc; [lia|reflexivity]. }
        apply IH'; [|refine (sat_ass_ext _ _ _ _ _ _ hs1); intros i; apply ctx_env_snoc; [lia|reflexivity]].
        unfold lam_prod_hyp. rw it_sort_of_prod_propositional in h.
        destruct (Sort.is_propositional s) eqn:hs'.
        * exact (propPi_app _ _ _ _ h ha).
        * refine (transpS (fun x => x ∈ _) (app_lam _ _ _ ha) (app_in_pi _ _ _ _ _ h ha)).
  Qed.
End ClosedForm.

(** ** Curried functions along the first products of a type

    A definition of a block denotes a curried function of its arguments up
    to the recursive one.  [dsetn m t] is the set of the tuples of values of
    the first [m] domains of [t], [curn] builds a function from its values
    at the tuples and [uncn] reads them back, as [dset], [cur] and [unc] do
    along all the products of a type. *)

Section Prefix.
  Context (g : genv) (v : valuation).

  Fixpoint dsetn (m : nat) (t : term) (γ : nat -> ZFSet) : ZFSet :=
    match m with
    | 0 => oneS
    | S m =>
      (fix go t γ :=
        match t with
        | tUp _ _ A => go A γ
        | tProd _ _ s2 A B =>
          if Sort.is_propositional s2 then ∅ else
          ⋃ (repl (interp g v γ A) (fun a => repl (dsetn m B (scons a γ)) (fun e => ⟨ a ; e ⟩)))
        | _ => ∅
        end) t γ
    end.

  Fixpoint curn (m : nat) (t : term) (γ : nat -> ZFSet) (F : ZFSet -> ZFSet) : ZFSet :=
    match m with
    | 0 => F ∅
    | S m =>
      (fix go t γ F :=
        match t with
        | tUp _ _ A => go A γ F
        | tProd _ _ s2 A B =>
          if Sort.is_propositional s2 then ∅ else
          lam (interp g v γ A) (fun a => curn m B (scons a γ) (fun e => F ⟨ a ; e ⟩))
        | _ => ∅
        end) t γ F
    end.
End Prefix.

Fixpoint uncn (m : nat) (t : term) (f e : ZFSet) : ZFSet :=
  match m with
  | 0 => f
  | S m =>
    (fix go t f e :=
      match t with
      | tUp _ _ A => go A f e
      | tProd _ _ _ _ B => uncn m B (app f (pfst e)) (psnd e)
      | _ => f
      end) t f e
  end.

Fixpoint dconcln (m : nat) (t : term) : term :=
  match m with
  | 0 => t
  | S m =>
    (fix go t :=
      match t with
      | tUp _ _ A => go A
      | tUpA _ _ f => go f
      | tProd _ _ _ _ B => dconcln m B
      | _ => t
      end) t
  end.

(** [E] extended by the [m] components of a tuple, the first outermost. *)
Fixpoint tenvn (m : nat) (E : nat -> ZFSet) (e : ZFSet) : nat -> ZFSet :=
  match m with
  | 0 => E
  | S m => tenvn m (scons (pfst e) E) (psnd e)
  end.

(** The functions along the first products of a type look through the
    lifts at its head, as [relprods] and [proprods] do, and [interp] and
    [headok] see through lifts: a statement about a type follows from the
    statement about the type under its head lift, so it is proved for the
    types with no head lift. *)
Definition not_up (t : term) : Prop := match t with tUp _ _ _ => False | _ => True end.

Lemma up_ind (P : term -> Type) :
  (forall s s' A, P A -> P (tUp s s' A)) -> (forall t, not_up t -> P t) -> forall t, P t.
Proof.
  intros hup hother t. induction t; try (apply hother; exact I). apply hup, IHt.
Qed.

Lemma up_indS (P : term -> SProp) :
  (forall s s' A, P A -> P (tUp s s' A)) -> (forall t, not_up t -> P t) -> forall t, P t.
Proof.
  intros hup hother t. induction t; try (apply hother; exact I). apply hup, IHt.
Qed.

Ltac up_induct t :=
  first [induction t as [? ? ? ?|t nu] using up_ind|induction t as [? ? ? ?|t nu] using up_indS];
  [assumption|].

Lemma relprods_S m t : not_up t -> relprods (S m) t ->
  ∑ na s1 s2 A B, (t = tProd na s1 s2 A B) × (Sort.is_propositional s2 = false) × relprods m B.
Proof.
  destruct t; cbn; try discriminate; try contradiction. intros _ h. apply andb_prop in h as [h1 h2].
  eexists _, _, _, _, _. split; [reflexivity|split; [|exact h2]].
  now destruct Sort.is_propositional.
Qed.

Lemma strip_lambdas_S m t inner : FixShape.strip_lambdas (S m) t = Some inner ->
  ∑ na s1 s2 A B b, (t = tLambda na s1 s2 A B b) × FixShape.strip_lambdas m b = Some inner.
Proof.
  destruct t; cbn; try discriminate. intros h. eexists _, _, _, _, _, _. split; [reflexivity|exact h].
Qed.

Lemma in_dsetn_prod g v m na s1 s2 A B γ e :
  Sort.is_propositional s2 = false ->
  e ∈ dsetn g v (S m) (tProd na s1 s2 A B) γ ↔
  (∃ a ∈ interp g v γ A, exS ZFSet (fun e' => e' ∈ dsetn g v m B (scons a γ) ∧ e ≡ ⟨ a ; e' ⟩)).
Proof.
  intros hs2. cbn. rw hs2. split.
  - intros h. apply ZFinunion in h. destruct h as [y [hy he]].
    apply in_repl in hy. destruct hy as [a [ha ey]].
    pose proof (transpS (fun Y => e ∈ Y) ey he) as he'.
    apply in_repl in he'. destruct he' as [e' [he' ee]].
    exists a. split; [exact ha|]. exists e'. split; [exact he'|exact ee].
  - intros [a [ha [e' [he' ee]]]]. apply ZFinunion.
    exists (repl (dsetn g v m B (scons a γ)) (fun e => ⟨ a ; e ⟩)). split.
    + apply in_repl. exists a. split; [exact ha|reflexivity].
    + apply in_repl. exists e'. split; [exact he'|exact ee].
Qed.

Lemma pair_in_dsetn g v m na s1 s2 A B γ a e' :
  Sort.is_propositional s2 = false ->
  a ∈ interp g v γ A -> e' ∈ dsetn g v m B (scons a γ) -> ⟨ a ; e' ⟩ ∈ dsetn g v (S m) (tProd na s1 s2 A B) γ.
Proof.
  intros hs2 ha he. apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs2).
  exists a. split; [exact ha|]. exists e'. split; [exact he|reflexivity].
Qed.

Section PrefixLemmas.
  Context (g : genv) (v : valuation).

  Lemma uncn_curn m t γ F e : relprods m t -> e ∈ dsetn g v m t γ -> uncn m t (curn g v m t γ F) e ≡ F e.
  Proof.
    induction m as [|m IH] in t, γ, F, e |- *.
    - cbn. intros _ he. apply in_oneS in he. exact (fequal F (sym he)).
    - up_induct t. intros hr. destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & hs2 & hr').
      intros he. apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]].
      destruct (sym ee). cbn [curn uncn]. rw hs2.
      refine (trans (fequal2 (fun x y => uncn m B (app (lam (interp g v γ A) _) x) y)
                       (pfst_pair a e') (psnd_pair a e')) _).
      refine (trans (fequal (fun f => uncn m B f e') (app_lam _ _ _ ha)) _).
      exact (IH _ _ _ _ hr' he').
  Qed.

  Lemma curn_ext m t γ F F' : (∀ e ∈ dsetn g v m t γ, F e ≡ F' e) -> curn g v m t γ F ≡ curn g v m t γ F'.
  Proof.
    induction m as [|m IH] in t, γ, F, F' |- *.
    - cbn. intros h. exact (h ∅ empty_in_oneS).
    - up_induct t. intros h. destruct t; try reflexivity; try (exfalso; exact nu). cbn [curn].
      destruct (Sort.is_propositional sB) eqn:hs2; [reflexivity|].
      apply lam_ext; [reflexivity|]. intros a ha. apply IH.
      intros e' he'. apply h. exact (pair_in_dsetn _ _ _ _ _ _ _ _ _ _ _ hs2 ha he').
  Qed.

  Lemma curn_uncn m t γ f : relprods m t -> f ∈ interp g v γ t -> curn g v m t γ (uncn m t f) ≡ f.
  Proof.
    induction m as [|m IH] in t, γ, f |- *; [intros _ _; reflexivity|].
    up_induct t. intros hr. destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & hs2 & hr').
    intros hf. rw interp_prod_rel in hf; [exact hs2|].
    cbn [curn]. rw hs2. refine (trans _ (lam_app_eta _ _ _ _ hf)).
    apply lam_ext; [reflexivity|]. intros a ha.
    refine (trans _ (IH _ _ _ hr' (app_in_pi _ _ _ _ _ hf ha))).
    apply curn_ext. intros e _. cbn [uncn].
    exact (fequal2 (fun x y => uncn m B (app f x) y) (pfst_pair a e) (psnd_pair a e)).
  Qed.

  Lemma uncn_in m t γ f e : relprods m t -> f ∈ interp g v γ t -> e ∈ dsetn g v m t γ ->
    uncn m t f e ∈ interp g v (tenvn m γ e) (dconcln m t).
  Proof.
    induction m as [|m IH] in t, γ, f, e |- *; [intros _ hf _; exact hf|].
    up_induct t. intros hr. destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & hs2 & hr').
    intros hf he. rw interp_prod_rel in hf; [exact hs2|].
    apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]].
    destruct (sym ee). cbn [uncn tenvn dconcln].
    have h := IH _ _ _ _ hr' (app_in_pi _ _ _ _ _ hf ha) he'.
    exact (transp2S (fun x y => uncn m B (app f x) y ∈ interp g v (tenvn m (scons x γ) y) (dconcln m B))
             (sym (pfst_pair a e')) (sym (psnd_pair a e')) h).
  Qed.

  (** A function built from values in the conclusion is in the type, its
      codomains being in their sorts ([headok]). *)
  Lemma curn_in m t γ F : relprods m t -> headok g v γ t ->
    (∀ e ∈ dsetn g v m t γ, F e ∈ interp g v (tenvn m γ e) (dconcln m t)) ->
    curn g v m t γ F ∈ interp g v γ t.
  Proof.
    induction m as [|m IH] in t, γ, F |- *; [intros _ _ h; exact (h ∅ empty_in_oneS)|].
    up_induct t. intros hr. destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & hs2 & hr').
    intros hk hF. rw interp_prod_rel; [exact hs2|]. cbn [curn headok] in hk |- *. rw hs2.
    apply lam_in_pi.
    - intros a ha. apply lvl_product_cod; [exact hs2|]. exact (fstS (sndS hk a ha)).
    - intros a ha. apply IH; [exact hr'|exact (sndS (sndS hk a ha))|].
      intros e he. have h := hF ⟨ a ; e ⟩ (pair_in_dsetn _ _ _ _ _ _ _ _ _ _ _ hs2 ha he).
      cbn [tenvn dconcln] in h.
      exact (transp2S (fun x y => F ⟨ a ; e ⟩ ∈ interp g v (tenvn m (scons x γ) y) (dconcln m B))
               (pfst_pair a e) (psnd_pair a e) h).
  Qed.

  Lemma uncn_funext m t γ f f' : relprods m t -> f ∈ interp g v γ t -> f' ∈ interp g v γ t ->
    (∀ e ∈ dsetn g v m t γ, uncn m t f e ≡ uncn m t f' e) -> f ≡ f'.
  Proof.
    intros hr hf hf' h.
    refine (trans (sym (curn_uncn _ _ _ _ hr hf)) (trans _ (curn_uncn _ _ _ _ hr hf'))).
    apply curn_ext. exact h.
  Qed.

  Lemma lam_dom n A f A' B a : lam A f ∈ setPi n A' B -> a ∈ A' -> a ∈ A.
  Proof.
    intros h ha. apply ZFincomp in h. destruct h as [harr _].
    have hr := setAppArr_inRel harr ha. unfold graphToRel in hr.
    apply in_lam in hr. destruct hr as [x [hx e]]. destruct (pair_inj _ _ _ _ e) as [e1 _].
    exact (transpS (fun y => y ∈ A) (sym e1) hx).
  Qed.

  Lemma empty_not_in_pi n A B a : ∅ ∈ setPi n A B -> a ∈ A -> FalseS.
  Proof.
    intros h ha. apply ZFincomp in h. destruct h as [harr _].
    have hr := setAppArr_inRel harr ha. unfold graphToRel in hr. exact (ZFinempty _ hr).
  Qed.

  (** A function given by [m] abstractions, in a type, read at a tuple, is
      its body at the tuple. *)
  Lemma uncn_lambdas m t γ body inner E e :
    FixShape.strip_lambdas m body = Some inner -> relprods m t ->
    interp g v E body ∈ interp g v γ t -> e ∈ dsetn g v m t γ ->
    uncn m t (interp g v E body) e ≡ interp g v (tenvn m E e) inner.
  Proof.
    induction m as [|m IH] in t, γ, body, E, e |- *.
    - cbn. intros h. injection h as ->. reflexivity.
    - intros hb. destruct (strip_lambdas_S _ _ _ hb) as (naL & s1L & s2L & AL & BL & b & -> & hb').
      up_induct t. intros hr. destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & hs2 & hr').
      intros hf he. rw interp_prod_rel in hf; [exact hs2|].
      apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]].
      destruct (sym ee). cbn [uncn tenvn].
      refine (trans (fequal2 (fun x y => uncn m B (app (interp g v E (tLambda naL s1L s2L AL BL b)) x) y)
                       (pfst_pair a e') (psnd_pair a e')) _).
      refine (trans _ (fequal2 (fun x y => interp g v (tenvn m (scons x E) y) inner)
                         (sym (pfst_pair a e')) (sym (psnd_pair a e')))).
      have hap := app_in_pi _ _ _ _ _ hf ha.
      cbn [interp] in hf, hap |- *. destruct (Sort.is_propositional s2L) eqn:hsL.
      + destruct (empty_not_in_pi _ _ _ _ hf ha).
      + have haL := lam_dom _ _ _ _ _ _ hf ha.
        have e1 := app_lam (interp g v E AL) (fun a => interp g v (scons a E) b) a haL.
        refine (trans (fequal (fun f => uncn m B f e') e1) _).
        apply (IH B (scons a γ)); [exact hb'|exact hr'| |exact he'].
        exact (transpS (fun x => x ∈ _) e1 hap).
  Qed.
End PrefixLemmas.

(** ** A block's solution from a recursion on its arguments

    Let the [k]-th definition of a block abstract [m k] arguments, all of
    them in types, under which its body is [inner k].  A node is a
    definition and a tuple of its arguments; its value is the body there,
    the block's functions bound to the curried functions of the values of
    the nodes ([fstep]).  If the nodes are well founded for a relation
    [child], and the body at a node only reads the values of its children,
    when they are in their types ([hloc]), and is in its type when they are
    ([hmem]), the block has a
    unique solution: the curried functions of the values of the nodes. *)

Section FixRec.
  Context (g : genv) (v : valuation) (γ : nat -> ZFSet) (mfix : mfixpoint).
  Context (m : nat -> nat) (inner : nat -> term).

  Definition fdty (k : nat) : term :=
    match nth_error mfix k with Some d => d.(dtype) | None => tRel 0 end.
  Definition fdbody (k : nat) : term :=
    match nth_error mfix k with Some d => d.(dbody) | None => tRel 0 end.

  Definition fnode : Set := (nat * ZFSet)%type.

  Definition fnodes (t : fnode) : SProp :=
    if t.1 <? #|mfix| then t.2 ∈ dsetn g v (m t.1) (fdty t.1) γ else FalseS.

  Definition fvals (rec : fnode -> ZFSet) : list ZFSet :=
    map (fun k => curn g v (m k) (fdty k) γ (fun e => rec (k, e))) (seq 0 #|mfix|).

  Definition finner (l : list ZFSet) (t : fnode) : ZFSet :=
    interp g v (tenvn (m t.1) (ctx_env #|mfix| (List.rev l) γ) t.2) (inner t.1).

  Definition fstep (t : fnode) (rec : fnode -> ZFSet) : ZFSet := finner (fvals rec) t.

  Definition fconcl (t : fnode) : ZFSet :=
    interp g v (tenvn (m t.1) γ t.2) (dconcln (m t.1) (fdty t.1)).

  Context (child : fnode -> fnode -> SProp).
  Context (hwf : forall P : fnode -> SProp,
    (forall t, fnodes t -> (forall c, child c t -> P c) -> P t) -> forall t, fnodes t -> P t).
  Context (hloc : forall t rec rec', fnodes t -> (forall c, child c t -> rec c ∈ fconcl c) ->
    (forall c, child c t -> rec c ≡ rec' c) -> fstep t rec ≡ fstep t rec').
  Context (hmem : forall t rec, fnodes t -> (forall c, child c t -> rec c ∈ fconcl c) ->
    fstep t rec ∈ fconcl t).
  Context (hrel : forall k, k < #|mfix| -> relprods (m k) (fdty k)).
  Context (hstrip : forall k, k < #|mfix| -> FixShape.strip_lambdas (m k) (fdbody k) = Some (inner k)).
  Context (hok : forall k, k < #|mfix| -> headok g v γ (fdty k)).
  Context (hbody : forall l, #|l| = #|mfix| ->
    (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty k)) ->
    forall k, k < #|mfix| -> interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody k) ∈ interp g v γ (fdty k)).

  Lemma fnodes_intro k e : k < #|mfix| -> e ∈ dsetn g v (m k) (fdty k) γ -> fnodes (k, e).
  Proof. intros hk he. unfold fnodes. cbn. now rw (proj2 (Nat.ltb_lt _ _) hk). Qed.

  Lemma fnodes_lt t : fnodes t -> (t.1 < #|mfix| -> t.2 ∈ dsetn g v (m t.1) (fdty t.1) γ -> FalseS) -> FalseS.
  Proof.
    unfold fnodes. destruct (Nat.ltb_spec t.1 #|mfix|) as [h|h]; [|intros f _; exact f].
    intros he k. exact (k h he).
  Qed.

  Lemma fnodes_inv t : fnodes t -> ∑ (_ : t.1 < #|mfix|), Box (t.2 ∈ dsetn g v (m t.1) (fdty t.1) γ).
  Proof.
    unfold fnodes. destruct (Nat.ltb_spec t.1 #|mfix|) as [h|h]; [|intros f; destruct f].
    intros he. exact (h; box he).
  Qed.

  Lemma nth_fvals rec k : k < #|mfix| ->
    nth k (fvals rec) ∅ = curn g v (m k) (fdty k) γ (fun e => rec (k, e)).
  Proof.
    intros hk. unfold fvals.
    rw (nth_indep _ ∅ (curn g v (m 0) (fdty 0) γ (fun e => rec (0, e)))); [now rw length_map length_seq|].
    rw (map_nth (fun k => curn g v (m k) (fdty k) γ (fun e => rec (k, e)))) seq_nth; [exact hk|].
    reflexivity.
  Qed.

  Lemma length_fvals rec : #|fvals rec| = #|mfix|.
  Proof. unfold fvals. now rw length_map length_seq. Qed.

  Lemma nth_tys k : k < #|mfix| -> nth k (fix_tys g v γ mfix) ∅ = interp g v γ (fdty k).
  Proof.
    intros hk. unfold fdty. destruct (nth_error mfix k) as [d|] eqn:h.
    2:{ apply nth_error_None in h. lia. }
    unfold fix_tys. rw (nth_indep _ ∅ (interp g v γ d.(dtype))); [rw length_map; exact hk|].
    rw (map_nth (fun d => interp g v γ d.(dtype))) (nth_error_nth _ _ _ h). reflexivity.
  Qed.

  Lemma nth_bods k vals : k < #|mfix| ->
    nth k (fix_bods g v γ mfix) (fun _ => ∅) vals = interp g v (ctx_env #|mfix| vals γ) (fdbody k).
  Proof.
    intros hk. unfold fdbody. destruct (nth_error mfix k) as [d|] eqn:h.
    2:{ apply nth_error_None in h. lia. }
    unfold fix_bods.
    rw (nth_indep _ (fun _ => ∅) (fun vals => interp g v (ctx_env #|mfix| vals γ) d.(dbody)));
      [rw length_map; exact hk|].
    rw (map_nth (fun d vals => interp g v (ctx_env #|mfix| vals γ) d.(dbody))) (nth_error_nth _ _ _ h).
    reflexivity.
  Qed.

  (** The body at a node, read in any block of functions in their types. *)
  Lemma finner_body l t : #|l| = #|mfix| -> (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty k)) ->
    fnodes t ->
    uncn (m t.1) (fdty t.1) (interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody t.1)) t.2 ≡ finner l t.
  Proof.
    intros hl hin ht. destruct (fnodes_inv t ht) as [hk [he]].
    apply (uncn_lambdas _ _ _ _ γ); [exact (hstrip _ hk)|exact (hrel _ hk)|exact (hbody l hl hin _ hk)|exact he].
  Qed.

  Theorem fix_sol_rec :
    exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))).
  Proof.
    pose (V := rval fnodes child fstep).
    have hVeq : forall t, fnodes t -> V t ≡ fstep t V := rval_eq fnodes child hwf fstep (fun t y => y ∈ fconcl t) hmem hloc.
    have hVin : forall t, fnodes t -> V t ∈ fconcl t :=
      rval_in fnodes child hwf fstep (fun t y => y ∈ fconcl t) hmem hloc (fun t y => y ∈ fconcl t) hmem.
    pose (l := fvals V).
    have hl : #|l| = #|mfix| := length_fvals V.
    assert (hin : forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty k)).
    { intros k hk. unfold l. rw nth_fvals; [exact hk|].
      apply curn_in; [exact (hrel _ hk)|exact (hok _ hk)|].
      intros e he. exact (hVin (k, e) (fnodes_intro _ _ hk he)). }
    exists l. split.
    - split; [rw hl; reflexivity|]. intros k hk. rw nth_tys; [exact hk|]. split; [exact (hin _ hk)|].
      rw nth_bods; [exact hk|].
      apply (uncn_funext g v (m k) (fdty k) γ); [exact (hrel _ hk)|exact (hin _ hk)|exact (hbody l hl hin _ hk)|].
      intros e he. unfold l at 1. rw nth_fvals; [exact hk|].
      refine (trans (uncn_curn _ _ _ _ _ _ _ (hrel _ hk) he) _).
      refine (trans (hVeq (k, e) (fnodes_intro _ _ hk he)) _).
      exact (sym (finner_body l (k, e) hl hin (fnodes_intro _ _ hk he))).
    - intros l' [hl' hs']. apply (eqS_nat_elim _ _ _ hl'). intros hl''.
      assert (hin' : forall k, k < #|mfix| -> nth k l' ∅ ∈ interp g v γ (fdty k)).
      { intros k hk. rw -nth_tys; [exact hk|]. exact (fstS (hs' k hk)). }
      pose (F := fun t : fnode => uncn (m t.1) (fdty t.1) (nth t.1 l' ∅) t.2).
      assert (hFl : fvals F ≡ l').
      { apply list_eqS_nth; [rw length_fvals; lia|]. intros k hk. rw length_fvals in hk.
        rw nth_fvals; [exact hk|]. exact (curn_uncn _ _ _ _ _ _ (hrel _ hk) (hin' _ hk)). }
      assert (hF : forall t, fnodes t -> F t ≡ fstep t F).
      { intros [k e] ht. destruct (fnodes_inv _ ht) as [hk _]. cbn in hk.
        unfold F, fstep. cbn [fst snd].
        refine (trans (fequal (fun f => uncn (m k) (fdty k) f e) (sndS (hs' k hk))) _).
        rw nth_bods; [exact hk|].
        refine (trans (finner_body l' (k, e) hl'' hin' ht) _).
        exact (fequal (fun l => finner l (k, e)) (sym hFl)). }
      have hFV := rval_unique fnodes child hwf fstep (fun t y => y ∈ fconcl t) hmem hloc F hF.
      apply list_eqS_nth; [lia|]. intros k hk. rw hl in hk.
      unfold l. rw nth_fvals; [exact hk|].
      refine (trans _ (curn_uncn _ _ _ _ _ _ (hrel _ hk) (hin' _ hk))).
      apply curn_ext. intros e he. exact (sym (hFV (k, e) (fnodes_intro _ _ hk he))).
  Qed.
End FixRec.

(** ** A block of proofs

    When the first products of the definitions' types are into
    propositions, their values are the one proof [∅]: a block has the
    unique solution of [∅]s when its types are inhabited and its bodies,
    which are in them, are then [∅] as well. *)

Section PropPrefix.
  Context (g : genv) (v : valuation).

  (** The tuples of the values of the first [m] domains, through products
      into propositions. *)
  Fixpoint dsetp (m : nat) (t : term) (γ : nat -> ZFSet) : ZFSet :=
    match m with
    | 0 => oneS
    | S m =>
      (fix go t γ :=
        match t with
        | tUp _ _ A => go A γ
        | tProd _ _ _ A B =>
          ⋃ (repl (interp g v γ A) (fun a => repl (dsetp m B (scons a γ)) (fun e => ⟨ a ; e ⟩)))
        | _ => ∅
        end) t γ
    end.

  Lemma pair_in_dsetp m na s1 s2 A B γ a e' :
    a ∈ interp g v γ A -> e' ∈ dsetp m B (scons a γ) -> ⟨ a ; e' ⟩ ∈ dsetp (S m) (tProd na s1 s2 A B) γ.
  Proof.
    intros ha he. cbn. apply ZFinunion.
    exists (repl (dsetp m B (scons a γ)) (fun e => ⟨ a ; e ⟩)). split.
    - apply in_repl. exists a. split; [exact ha|reflexivity].
    - apply in_repl. exists e'. split; [exact he|reflexivity].
  Qed.
End PropPrefix.

Lemma empty_in_prods g v m t γ : proprods m t ->
  (∀ e ∈ dsetp g v m t γ, ∅ ∈ interp g v (tenvn m γ e) (dconcln m t)) -> ∅ ∈ interp g v γ t.
Proof.
  induction m as [|m IH] in t, γ |- *; [intros _ h; exact (h ∅ empty_in_oneS)|].
  up_induct t. destruct t; cbn [proprods]; try discriminate; try (exfalso; exact nu). intros hp h. apply andb_prop in hp as [hs hp].
  cbn [interp]. rw hs. apply empty_in_propPi. intros a ha. apply IH; [exact hp|].
  intros e he. have h' := h ⟨ a ; e ⟩ (pair_in_dsetp _ _ _ _ _ _ _ _ _ _ _ ha he).
  cbn [tenvn dconcln] in h'.
  exact (transp2S (fun x y => ∅ ∈ interp g v (tenvn m (scons x γ) y) (dconcln m t2))
           (pfst_pair a e) (psnd_pair a e) h').
Qed.

Lemma proprods_sub g v m t γ : 0 < m -> proprods m t -> interp g v γ t ⊂ oneS.
Proof.
  destruct m as [|m]; [lia|]. up_induct t. destruct t; cbn [proprods]; try discriminate; try (exfalso; exact nu). intros _ hp.
  apply andb_prop in hp as [hs _]. cbn [interp]. rw hs. apply propPi_sub.
Qed.

Section FixProp.
  Context (g : genv) (v : valuation) (γ : nat -> ZFSet) (mfix : mfixpoint).
  Context (hsub : forall k, k < #|mfix| -> interp g v γ (fdty mfix k) ⊂ oneS).
  Context (hinh : forall k, k < #|mfix| -> ∅ ∈ interp g v γ (fdty mfix k)).
  Context (hbody : forall l, #|l| = #|mfix| ->
    (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty mfix k)) ->
    forall k, k < #|mfix| ->
      interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody mfix k) ∈ interp g v γ (fdty mfix k)).

  Theorem fix_sol_prop :
    exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))).
  Proof.
    pose (l := repeat ∅ #|mfix|).
    have hl : #|l| = #|mfix| by apply repeat_length.
    assert (hnth : forall k, k < #|mfix| -> nth k l ∅ = ∅).
    { intros k hk. unfold l. now rw nth_repeat. }
    assert (hin : forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty mfix k)).
    { intros k hk. rw hnth; [exact hk|]. exact (hinh _ hk). }
    exists l. split.
    - split; [rw hl; reflexivity|]. intros k hk. rw nth_tys; [exact hk|].
      split; [exact (hin _ hk)|]. rw nth_bods; [exact hk|]. rw hnth; [exact hk|].
      apply sym, in_oneS. exact (hsub _ hk _ (hbody l hl hin _ hk)).
    - intros l' [hl' hs']. apply (eqS_nat_elim _ _ _ hl'). intros hl''.
      apply list_eqS_nth; [lia|]. intros k hk. rw hl in hk. rw hnth; [exact hk|].
      have h := fstS (hs' k hk). rw nth_tys in h; [exact hk|].
      apply sym, in_oneS. exact (hsub _ hk _ h).
  Qed.
End FixProp.

(** ** Reading a recursive argument at the tuples of its domains

    A value of a type [∀ Δ, I args], read at a tuple of the values of the
    domains [Δ], is in [I args] there, through products into propositions
    as well.  The tuples and the conclusion's arguments are read alike in
    two global interpretations that agree on what the domains and the
    arguments mention. *)

Lemma in_dsetp_prod g v m na s1 s2 A B γ e :
  e ∈ dsetp g v (S m) (tProd na s1 s2 A B) γ ->
  ∃ a ∈ interp g v γ A, exS ZFSet (fun e' => e' ∈ dsetp g v m B (scons a γ) ∧ e ≡ ⟨ a ; e' ⟩).
Proof.
  cbn. intros h. apply ZFinunion in h. destruct h as [y [hy he]].
  apply in_repl in hy. destruct hy as [a [ha ey]].
  pose proof (transpS (fun Y => e ∈ Y) ey he) as he'.
  apply in_repl in he'. destruct he' as [e' [he' ee]].
  exists a. split; [exact ha|]. exists e'. split; [exact he'|exact ee].
Qed.

Lemma uncn_in_p g v m t γ f e : f ∈ interp g v γ t -> e ∈ dsetp g v m t γ ->
  uncn m t f e ∈ interp g v (tenvn m γ e) (dconcln m t).
Proof.
  induction m as [|m IH] in t, γ, f, e |- *; [intros hf _; exact hf|].
  up_induct t. destruct t; intros hf he; try (exfalso; exact nu); try (cbn in he; destruct (ZFinempty _ he)).
  apply in_dsetp_prod in he. destruct he as [a [ha [e' [he' ee]]]].
  destruct (sym ee). cbn [uncn tenvn dconcln].
  assert (hap : app f a ∈ interp g v (scons a γ) t2).
  { cbn [interp] in hf. destruct (Sort.is_propositional sB).
    - assert (e0 : f ≡ ∅) by (apply in_oneS; exact (propPi_sub _ _ _ hf)).
      refine (transpS (fun y => y ∈ _) (sym (trans (fequal (fun y => app y a) e0) (app_empty a))) _).
      exact (propPi_app _ _ _ _ hf ha).
    - exact (app_in_pi _ _ _ _ _ hf ha). }
  have h := IH _ _ _ _ hap he'.
  exact (transp2S (fun x y => uncn m t2 (app f x) y ∈ interp g v (tenvn m (scons x γ) y) (dconcln m t2))
           (sym (pfst_pair a e')) (sym (psnd_pair a e')) h).
Qed.

Lemma tenvn_ext m γ γ' e : (forall i, γ i ≡ γ' i) -> forall i, tenvn m γ e i ≡ tenvn m γ' e i.
Proof.
  induction m as [|m IH] in γ, γ', e |- *; cbn; [intros h; exact h|].
  intros h. apply IH. apply scons_ext; [reflexivity|exact h].
Qed.

Lemma dsetp_genv (P : kername -> bool) g1 g2 v k m t γ γ' :
  genv_agree P g1 g2 -> wfm P k t -> (forall i, γ i ≡ γ' i) ->
  dsetp g1 v m t γ ≡ dsetp g2 v m t γ'.
Proof.
  intros hg. induction m as [|m IH] in k, t, γ, γ' |- *; [intros; reflexivity|].
  up_induct t. destruct t; try (exfalso; exact nu); try (intros; reflexivity). cbn [wfm dsetp]. intros ht e. apply andb_prop in ht as [hA hB].
  assert (eA : interp g1 v γ t1 ≡ interp g2 v γ' t1)
    by exact (trans (interp_genv _ _ _ _ _ γ P hA hg) (interp_ext _ _ _ _ _ e)).
  apply fequal. apply repl_ext; [exact eA|]. intros a _.
  apply repl_ext; [|intros; reflexivity]. apply (IH (S k)); [exact hB|].
  apply scons_ext; [reflexivity|exact e].
Qed.

Lemma dsetp_noocc g1 g2 v kn m t γ γ' :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 -> dom_noocc kn t -> (forall i, γ i ≡ γ' i) ->
  dsetp g1 v m t γ ≡ dsetp g2 v m t γ'.
Proof.
  intros hc hg. induction m as [|m IH] in t, γ, γ' |- *; [intros; reflexivity|].
  up_induct t. destruct t; try (exfalso; exact nu); try (intros; reflexivity). cbn [dom_noocc dsetp]. intros ht e. apply andb_prop in ht as [hA hB].
  assert (eA : interp g1 v γ t1 ≡ interp g2 v γ' t1)
    by exact (trans (interp_genv_noocc _ _ _ _ γ kn hc hg hA) (interp_ext _ _ _ _ _ e)).
  apply fequal. apply repl_ext; [exact eA|]. intros a _.
  apply repl_ext; [|intros; reflexivity]. apply IH; [exact hB|].
  apply scons_ext; [reflexivity|exact e].
Qed.

(** The products [FixShape.decompose_prods] takes apart. *)
Lemma interp_strip_up g v γ t : interp g v γ (strip_up t) = interp g v γ t.
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma interp_strip_lifts g v γ t :
  interp g v γ (PCUICInductiveRenaming.strip_lifts t) = interp g v γ t.
Proof. induction t; try reflexivity; [exact IHt|exact IHt2]. Qed.

(** The conclusion [decompose_prods] returns has no head lift, of a type or
    of an arity (it reads through both, TO_REVIEW note 92); the conclusion
    [dconcln] returns may keep the lifts of a type with no product. *)
Lemma decompose_prods_concl t s Δ T s' :
  FixShape.decompose_prods t s = (Δ, T, s') ->
  PCUICInductiveRenaming.strip_lifts (dconcln #|Δ| t) = T.
Proof.
  induction t in s, Δ, T, s' |- *; cbn; try (intros h; injection h as <- <- _; reflexivity).
  - intros h. specialize (IHt _ _ _ _ h). destruct #|Δ|; exact IHt.
  - destruct (FixShape.decompose_prods t2 sB) as [[Δ' T'] s''] eqn:e. intros h. injection h as <- <- _.
    rw length_app Nat.add_comm. cbn. exact (IHt2 _ _ _ _ e).
  - intros h. specialize (IHt2 _ _ _ _ h). destruct #|Δ|; exact IHt2.
Qed.

Lemma decompose_prods_wfm (P : kername -> bool) k t s Δ ind u args s' :
  wfm P k t -> FixShape.decompose_prods t s = (Δ, tInd ind u args, s') ->
  forallb (wfm P (#|Δ| + k)) args.
Proof.
  induction t in k, s, Δ, s' |- *; cbn; try (intros _ h; discriminate h);
    try (intros ht h; exact (IHt _ _ _ _ ht h)).
  - intros ht. destruct (FixShape.decompose_prods t2 sB) as [[Δ' T'] s''] eqn:e. intros h.
    injection h as <- -> _. apply andb_prop in ht as [_ hB].
    rw length_app. cbn. replace (#|Δ'| + 1 + k) with (#|Δ'| + S k) by lia. exact (IHt2 _ _ _ _ hB e).
  - intros ht h. injection h as <- <- <- <- _. apply andb_prop in ht as [_ h]. exact h.
  - intros ht h. apply andb_prop in ht as [_ hf]. exact (IHt2 _ _ _ _ hf h).
Qed.

Lemma decompose_prods_noocc kn t s Δ T s' :
  no_ind_occ kn t -> FixShape.decompose_prods t s = (Δ, T, s') -> no_ind_occ kn T.
Proof.
  induction t in s, Δ, T, s' |- *; cbn; try (intros ht h; injection h as <- <- _; exact ht);
    try (intros ht h; exact (IHt _ _ _ _ ht h)).
  - intros ht. destruct (FixShape.decompose_prods t2 sB) as [[Δ' T'] s''] eqn:e. intros h.
    injection h as <- <- _. apply andb_prop in ht as [_ hB]. exact (IHt2 _ _ _ _ hB e).
  - intros ht h. exact (IHt2 _ _ _ _ ht h).
Qed.

(** The value of an assumption of a telescope is in its type, read at the
    values of the declarations before it. *)
Lemma decompose_prods_concl_interp g v γ t s Δ T s' :
  FixShape.decompose_prods t s = (Δ, T, s') -> interp g v γ (dconcln #|Δ| t) = interp g v γ T.
Proof. intros h. rw -(decompose_prods_concl _ _ _ _ _ h). symmetry. apply interp_strip_lifts. Qed.

Lemma tsat_nth g v T γ bs q d :
  tsat g v T γ bs -> nth_error T q = Some d -> d.(decl_body) = None ->
  tenv g v T γ bs (#|T| - S q) ∈ interp g v (fun i => tenv g v T γ bs (#|T| - q + i)) d.(decl_type).
Proof.
  induction T as [|d0 T IH] in γ, bs, q |- *; [destruct q; discriminate|].
  intros hs hq hb. cbn [length].
  destruct q as [|q]; cbn in hq.
  - injection hq as <-. cbn in hs |- *. rw hb in hs |- *. destruct hs as [h _].
    replace (S #|T| - 1) with (#|T| + 0) by lia.
    refine (transpS (fun y => y ∈ _) (sym (tenv_shift _ _ _ _ _ 0)) _).
    refine (transpS (fun X => _ ∈ X) (interp_ext _ _ _ _ _ _) h).
    intros i. replace (S #|T| - 0 + i) with (#|T| + S i) by lia. exact (sym (tenv_shift _ _ _ _ _ (S i))).
  - have hl := nth_error_Some_length hq.
    replace (S #|T| - S (S q)) with (#|T| - S q) by lia.
    replace (S #|T| - S q) with (#|T| - q) by lia.
    cbn [tenv tsat] in hs |- *. destruct (decl_body d0); [exact (IH _ _ _ hs hq hb)|].
    exact (IH _ _ _ (sndS hs) hq hb).
Qed.

End ModelFix.
