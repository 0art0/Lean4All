(* Distributed under the terms of the MIT license. *)
(** Renaming deep normal forms, and invariance of their comparison.

    This is the first layer of the renaming transport the completeness proof
    of [PCUICNormalComplete.v] needs: a binding congruence compares two bodies
    under two declarations, so the reduction and the normalization of a body
    have to be weakened along [lift0 1], and the comparison the irrelevant
    iota rule performs has to keep its outcome when that happens.  Nothing
    here mentions [certified_derivation]: it is the combinatorics of
    [normal_form] alone, which is why it needs no typing and no environment.

    The renaming is INJECTIVE throughout.  A renaming that merged two
    variables would identify two [nfRel] forms the comparator distinguishes,
    and the neutrality side condition of the irrelevant iota rule is a
    comparison that came out FALSE, so it would stop being neutral.

    The shifts follow the binders the forms record: one for a product's
    codomain, a lambda's codomain and body, an application's and an argument's
    codomain; the length of a context form for a branch's type and body and
    for a case's predicate; the length of a block for each definition's body;
    and the depth of the single branch of an irrelevant match for its two
    tests.

    The second section is the renaming a derivation may be moved along, [nren].
    It says nothing about derivations either: a derivation's typing premises and
    conversion decorations travel by [typing_rename_P] and [convSpec0_rename],
    which is what its first component supplies, and the two further components
    are what the normalization rules read.  The induction over
    [certified_derivation] itself comes later, in a file that may name the
    relation. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICInduction.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICCases PCUICSigmaCalculus PCUICRenameDef PCUICTyping PCUICCumulativitySpec
  PCUICGlobalEnv PCUICOnFreeVars PCUICClosed PCUICClosedTyp PCUICEquality.
From MetaRocq.PCUIC Require PCUICEraseAnnotations.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICWeakeningConv
  PCUICNormalForms.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".

(** The length of a [nfCons] list, which is the number of declarations a
    context form carries and the number of definitions a block carries. *)
Fixpoint nf_len (n : normal_form) : nat :=
  match n with
  | nfCons _ tl => S (nf_len tl)
  | _ => 0
  end.

(** The depth at which the tests of an irrelevant match live: the context of
    its single branch. *)
Definition nf_tests_depth (brs : normal_form) : nat :=
  match brs with
  | nfCons (nfBranch ctx _ _) _ => nf_len ctx
  | _ => 0
  end.

Fixpoint rename_nf (f : nat -> nat) (n : normal_form) {struct n} : normal_form :=
  match n with
  | nfProof a => nfProof (rename_nf f a)
  | nfRel i => nfRel (f i)
  | nfSort s => nfSort s
  | nfProd r sa sb a b =>
      nfProd r sa sb (rename_nf f a) (rename_nf (shiftn 1 f) b)
  | nfLambda r sa sb a b t =>
      nfLambda r sa sb (rename_nf f a) (rename_nf (shiftn 1 f) b)
        (rename_nf (shiftn 1 f) t)
  | nfConst c u => nfConst c (rename_nf f u)
  | nfInd i u a => nfInd i (rename_nf f u) (rename_nf f a)
  | nfConstruct i k u a => nfConstruct i k (rename_nf f u) (rename_nf f a)
  | nfPrimArray u a d v =>
      nfPrimArray (rename_nf f u) (rename_nf f a) (rename_nf f d) (rename_nf f v)
  | nfApp r sa sb g a b t =>
      nfApp r sa sb (rename_nf f g) (rename_nf f a) (rename_nf (shiftn 1 f) b)
        (rename_nf f t)
  | nfCase i np r ps u a ctx p bs c ts =>
      nfCase i np r ps (rename_nf f u) (rename_nf f a)
        ((fix rctx (l : normal_form) : normal_form :=
            match l with
            | nfCons x tl =>
                nfCons (match x with
                        | nfAssum r' s' t => nfAssum r' s'
                            (rename_nf (shiftn (nf_len tl) f) t)
                        | nfDef r' s' t b => nfDef r' s'
                            (rename_nf (shiftn (nf_len tl) f) t)
                            (rename_nf (shiftn (nf_len tl) f) b)
                        | x => rename_nf f x
                        end) (rctx tl)
            | x => rename_nf f x
            end) ctx)
        (rename_nf (shiftn (nf_len ctx) f) p)
        (rename_nf f bs) (rename_nf f c)
        (rename_nf (shiftn (nf_tests_depth bs) f) ts)
  | nfProj pr u pars fs c =>
      nfProj pr (rename_nf f u) (rename_nf f pars) fs (rename_nf f c)
  | nfFix i ds a =>
      nfFix i
        ((fix rmfix (l : normal_form) : normal_form :=
            match l with
            | nfCons x tl =>
                nfCons (match x with
                        | nfMfix r' k rs t b => nfMfix r' k rs (rename_nf f t)
                            (rename_nf (shiftn (nf_len ds) f) b)
                        | x => rename_nf f x
                        end) (rmfix tl)
            | x => rename_nf f x
            end) ds)
        (rename_nf f a)
  | nfCoFix i ds a =>
      nfCoFix i
        ((fix rmfix (l : normal_form) : normal_form :=
            match l with
            | nfCons x tl =>
                nfCons (match x with
                        | nfMfix r' k rs t b => nfMfix r' k rs (rename_nf f t)
                            (rename_nf (shiftn (nf_len ds) f) b)
                        | x => rename_nf f x
                        end) (rmfix tl)
            | x => rename_nf f x
            end) ds)
        (rename_nf f a)
  | nfMfix r k rs t b => nfMfix r k rs (rename_nf f t) (rename_nf f b)
  | nfUp s s' a => nfUp s s' (rename_nf f a)
  | nfIndV i s u a => nfIndV i s (rename_nf f u) (rename_nf f a)
  | nfEl s a => nfEl s (rename_nf f a)
  | nfElFam s a => nfElFam s (rename_nf (shiftn 1 f) a)
  | nfBranch ctx t b =>
      nfBranch
        ((fix rctx (l : normal_form) : normal_form :=
            match l with
            | nfCons x tl =>
                nfCons (match x with
                        | nfAssum r' s' t => nfAssum r' s'
                            (rename_nf (shiftn (nf_len tl) f) t)
                        | nfDef r' s' t b => nfDef r' s'
                            (rename_nf (shiftn (nf_len tl) f) t)
                            (rename_nf (shiftn (nf_len tl) f) b)
                        | x => rename_nf f x
                        end) (rctx tl)
            | x => rename_nf f x
            end) ctx)
        (rename_nf (shiftn (nf_len ctx) f) t) (rename_nf (shiftn (nf_len ctx) f) b)
  | nfAssum r s t => nfAssum r s (rename_nf f t)
  | nfDef r s t b => nfDef r s (rename_nf f t) (rename_nf f b)
  | nfUniverse u => nfUniverse u
  | nfPrimInt i => nfPrimInt i
  | nfPrimFloat fl => nfPrimFloat fl
  | nfPrimString st => nfPrimString st
  | nfArg r sa sb a b t =>
      nfArg r sa sb (rename_nf f a) (rename_nf (shiftn 1 f) b) (rename_nf f t)
  | nfNil => nfNil
  | nfCons a b => nfCons (rename_nf f a) (rename_nf f b)
  end.

Definition rename_nf_decl (f : nat -> nat) (k : nat) (x : normal_form) : normal_form :=
  match x with
  | nfAssum r' s' t => nfAssum r' s' (rename_nf (shiftn k f) t)
  | nfDef r' s' t b =>
      nfDef r' s' (rename_nf (shiftn k f) t) (rename_nf (shiftn k f) b)
  | x => rename_nf f x
  end.

Definition rename_nf_ctx (f : nat -> nat) : normal_form -> normal_form :=
  fix rctx (l : normal_form) : normal_form :=
    match l with
    | nfCons x tl => nfCons (rename_nf_decl f (nf_len tl) x) (rctx tl)
    | x => rename_nf f x
    end.

Definition rename_nf_def (m : nat) (f : nat -> nat) (x : normal_form) : normal_form :=
  match x with
  | nfMfix r' k rs t b =>
      nfMfix r' k rs (rename_nf f t) (rename_nf (shiftn m f) b)
  | x => rename_nf f x
  end.

Definition rename_nf_mfix (m : nat) (f : nat -> nat) : normal_form -> normal_form :=
  fix rmfix (l : normal_form) : normal_form :=
    match l with
    | nfCons x tl => nfCons (rename_nf_def m f x) (rmfix tl)
    | x => rename_nf f x
    end.

Lemma rename_nf_case f i np r ps u a ctx p bs c ts :
  rename_nf f (nfCase i np r ps u a ctx p bs c ts) =
  nfCase i np r ps (rename_nf f u) (rename_nf f a) (rename_nf_ctx f ctx)
    (rename_nf (shiftn (nf_len ctx) f) p) (rename_nf f bs) (rename_nf f c)
    (rename_nf (shiftn (nf_tests_depth bs) f) ts).
Proof. reflexivity. Qed.

Lemma rename_nf_branch f ctx t b :
  rename_nf f (nfBranch ctx t b) =
  nfBranch (rename_nf_ctx f ctx) (rename_nf (shiftn (nf_len ctx) f) t)
    (rename_nf (shiftn (nf_len ctx) f) b).
Proof. reflexivity. Qed.

Lemma rename_nf_fix f i ds a :
  rename_nf f (nfFix i ds a) = nfFix i (rename_nf_mfix (nf_len ds) f ds) (rename_nf f a).
Proof. reflexivity. Qed.

Lemma rename_nf_cofix f i ds a :
  rename_nf f (nfCoFix i ds a) =
  nfCoFix i (rename_nf_mfix (nf_len ds) f ds) (rename_nf f a).
Proof. reflexivity. Qed.

Fixpoint nf_size (n : normal_form) : nat :=
  match n with
  | nfProof a => S (nf_size a)
  | nfProd _ _ _ a b => S (nf_size a + nf_size b)
  | nfLambda _ _ _ a b t => S (nf_size a + nf_size b + nf_size t)
  | nfConst _ u => S (nf_size u)
  | nfInd _ u a => S (nf_size u + nf_size a)
  | nfConstruct _ _ u a => S (nf_size u + nf_size a)
  | nfPrimArray u a d v => S (nf_size u + nf_size a + nf_size d + nf_size v)
  | nfApp _ _ _ g a b t => S (nf_size g + nf_size a + nf_size b + nf_size t)
  | nfCase _ _ _ _ u a ctx p bs c ts =>
      S (nf_size u + nf_size a + nf_size ctx + nf_size p + nf_size bs
         + nf_size c + nf_size ts)
  | nfProj _ u pars _ c => S (nf_size u + nf_size pars + nf_size c)
  | nfFix _ ds a | nfCoFix _ ds a => S (nf_size ds + nf_size a)
  | nfMfix _ _ _ t b => S (nf_size t + nf_size b)
  | nfBranch ctx t b => S (nf_size ctx + nf_size t + nf_size b)
  | nfAssum _ _ t => S (nf_size t)
  | nfDef _ _ t b => S (nf_size t + nf_size b)
  | nfArg _ _ _ a b t => S (nf_size a + nf_size b + nf_size t)
  | nfCons a b => S (nf_size a + nf_size b)
  | nfUp _ _ a => S (nf_size a)
  | nfIndV _ _ u a => S (nf_size u + nf_size a)
  | nfEl _ a => S (nf_size a)
  | nfElFam _ a => S (nf_size a)
  | _ => 1
  end.

Definition injective (f : nat -> nat) := forall i j, f i = f j -> i = j.

Lemma shiftn_injective k f : injective f -> injective (shiftn k f).
Proof.
  intros hf i j. rw /shiftn.
  destruct (Nat.ltb_spec i k), (Nat.ltb_spec j k); intros e; try lia.
  assert (e' : f (i - k) = f (j - k)) by lia.
  apply hf in e'. lia.
Qed.

(** Renaming along an injective renaming is injective on terms: the only
    leaves it changes are variables, and the binders shift it injectively. *)
Lemma map_injective_All {A B} (h : A -> B) l l' :
  All (fun x => forall y, h x = h y -> x = y) l -> map h l = map h l' -> l = l'.
Proof.
  intros hl. induction hl in l' |- *; destruct l'; cbn; intro e; try discriminate; [reflexivity|].
  injection e as e1 e2. f_equal; auto.
Qed.

Lemma rename_injective t : forall f t', injective f -> rename f t = rename f t' -> t = t'.
Proof.
  induction t using term_forall_list_ind; intros f t' hf e;
    destruct t'; cbn in e; try discriminate e; noconf e; try reflexivity.
  all: try solve [f_equal; eauto using shiftn_injective].
  all: try solve [f_equal; eapply map_injective_All; [|eassumption];
                  eapply All_impl; [eassumption|]; cbn; eauto].
  - (* case *)
    destruct X as (hpar & hind & _ & hret).
    destruct p, p0; cbn in *. subst.
    f_equal; [f_equal| |].
    + eapply map_injective_All; [|eassumption]. eapply All_impl; [exact hpar|]. cbn; eauto.
    + eapply map_injective_All; [|eassumption]. eapply All_impl; [exact hind|]. cbn; eauto.
    + eapply hret; [|eassumption]. now apply shiftn_injective.
    + eauto.
    + eapply map_injective_All; [|eassumption]. eapply All_impl; [exact X0|].
      intros [ctx body] [_ hb] [ctx' body'] eb. cbn in *. noconf eb. f_equal.
      eapply hb; [|eassumption]. now apply shiftn_injective.
  - f_equal; [|eauto].
    eapply map_injective_All; [|eassumption]. eapply All_impl; [eassumption|]. cbn; eauto.
  - assert (hl : #|m| = #|mfix|) by (apply (f_equal (@length _)) in H; now rewrite !length_map in H).
    rewrite hl in H. f_equal.
    eapply map_injective_All; [|eassumption]. eapply All_impl; [exact X|].
    intros [na ty bo ra] [hty hbo] [na' ty' bo' ra'] ed. cbn in *. noconf ed. f_equal.
    + eauto.
    + eapply hbo; [|eassumption]. now apply shiftn_injective.
  - assert (hl : #|m| = #|mfix|) by (apply (f_equal (@length _)) in H; now rewrite !length_map in H).
    rewrite hl in H. f_equal.
    eapply map_injective_All; [|eassumption]. eapply All_impl; [exact X|].
    intros [na ty bo ra] [hty hbo] [na' ty' bo' ra'] ed. cbn in *. noconf ed. f_equal.
    + eauto.
    + eapply hbo; [|eassumption]. now apply shiftn_injective.
  - destruct p as [? []], prim as [? []]; cbn in *; noconf H; try reflexivity.
    destruct X as (hty & hdef & hval). destruct a, a0; cbn in *. noconf H.
    assert (e1 : array_value = array_value0).
    { eapply map_injective_All; [|eassumption]. eapply All_impl; [exact hval|]. cbn; eauto. }
    assert (e2 : array_type = array_type0) by eauto.
    assert (e3 : array_default = array_default0) by eauto.
    subst. reflexivity.
Qed.

Lemma nf_eqb_len phi n m : normal_form_eqb phi n m = true -> nf_len n = nf_len m.
Proof.
  induction n in m |- *; destruct m; cbn; try congruence.
  move/andP => [_ h]. f_equal. now apply IHn2.
Qed.

Lemma nf_len_rename_ctx f l : nf_len (rename_nf_ctx f l) = nf_len l.
Proof. induction l; cbn; auto. f_equal. exact IHl2. Qed.

Lemma nf_len_rename_mfix m f l : nf_len (rename_nf_mfix m f l) = nf_len l.
Proof. induction l; cbn; auto. f_equal. exact IHl2. Qed.

Lemma nf_tests_depth_rename f bs :
  nf_tests_depth (rename_nf f bs) = nf_tests_depth bs.
Proof.
  destruct bs; cbn; auto. destruct bs1; cbn; auto.
  exact (nf_len_rename_ctx f bs1_1).
Qed.

Lemma nf_tests_depth_eqb phi bs bs' :
  normal_form_eqb phi bs bs' = true -> nf_tests_depth bs = nf_tests_depth bs'.
Proof.
  destruct bs, bs'; cbn; try congruence.
  move/andP => [h _]. destruct bs1, bs'1; cbn in *; try congruence.
  move/andP: h => [/andP [h _] _]. now apply (nf_eqb_len phi).
Qed.

Lemma nf_eqb_nfRel_rename phi f (hf : injective f) i j :
  normal_form_eqb phi (nfRel (f i)) (nfRel (f j))
    = normal_form_eqb phi (nfRel i) (nfRel j).
Proof.
  cbn. destruct (eqb_spec i j) as [e|e], (eqb_spec (f i) (f j)) as [e'|e'];
    subst; auto.
  - congruence.
  - apply hf in e'. contradiction.
Qed.

Lemma rename_nf_ctx_cons f x tl :
  rename_nf_ctx f (nfCons x tl)
    = nfCons (rename_nf_decl f (nf_len tl) x) (rename_nf_ctx f tl).
Proof. reflexivity. Qed.

Lemma rename_nf_mfix_cons j f x tl :
  rename_nf_mfix j f (nfCons x tl)
    = nfCons (rename_nf_def j f x) (rename_nf_mfix j f tl).
Proof. reflexivity. Qed.

Lemma nf_size_pos n : 0 < nf_size n.
Proof. destruct n; cbn; lia. Qed.

Lemma nf_eqb_len_false phi n m :
  nf_len n <> nf_len m -> normal_form_eqb phi n m = false.
Proof.
  intro ne. destruct (normal_form_eqb phi n m) eqn:h; [|reflexivity].
  exfalso. apply ne. exact (nf_eqb_len _ _ _ h).
Qed.

Lemma nf_eqb_rename_ctx_false phi f x y :
  nf_len x <> nf_len y ->
  normal_form_eqb phi (rename_nf_ctx f x) (rename_nf_ctx f y) = false.
Proof. intro ne. apply nf_eqb_len_false. rw !nf_len_rename_ctx. exact ne. Qed.

Lemma nf_eqb_rename_mfix_false phi j j' f x y :
  nf_len x <> nf_len y ->
  normal_form_eqb phi (rename_nf_mfix j f x) (rename_nf_mfix j' f y) = false.
Proof. intro ne. apply nf_eqb_len_false. rw !nf_len_rename_mfix. exact ne. Qed.

Lemma nf_eqb_tests_depth_false phi n m :
  nf_tests_depth n <> nf_tests_depth m -> normal_form_eqb phi n m = false.
Proof.
  intro ne. destruct (normal_form_eqb phi n m) eqn:h; [|reflexivity].
  exfalso. apply ne. exact (nf_tests_depth_eqb _ _ _ h).
Qed.

Lemma rename_nf_strip_up f y :
  rename_nf f (nf_strip_up y) = nf_strip_up (rename_nf f y).
Proof. induction y; cbn; try reflexivity. exact IHy. Qed.

Lemma rename_nf_core_sort f s y :
  nf_core_sort s (rename_nf f y) = nf_core_sort s y.
Proof. induction y in s |- *; cbn; try reflexivity. exact (IHy _). Qed.

Lemma nf_is_cons_rename f x : nf_is_cons (rename_nf f x) = nf_is_cons x.
Proof. destruct x; reflexivity. Qed.

Lemma nf_is_branch_rename f x : nf_is_branch (rename_nf f x) = nf_is_branch x.
Proof. destruct x; reflexivity. Qed.

(** The renaming of the comparisons up to lifts of a match's branch and test
    types (TO_REVIEW note 37), from the renaming of the comparisons of the
    smaller forms. *)
Section RenameElGen.
Context (phi : UnivConstraintSet.t) (k : nat)
  (IH : forall n, nf_size n < k -> forall f m, injective f ->
    (normal_form_eqb phi (rename_nf f n) (rename_nf f m) = normal_form_eqb phi n m)
    × (normal_form_eqb phi (rename_nf_ctx f n) (rename_nf_ctx f m)
         = normal_form_eqb phi n m)
    × ((forall j, normal_form_eqb phi (rename_nf_mfix j f n) (rename_nf_mfix j f m)
         = normal_form_eqb phi n m)
       × (forall sn sm, normal_type_el_eqb phi sn (rename_nf f n) sm (rename_nf f m)
         = normal_type_el_eqb phi sn n sm m))).

Lemma list_el_gen_rename_ih x : nf_size x < k -> forall f y sx sy, injective f ->
  list_el_gen (normal_form_eqb phi) phi sx (rename_nf f x) sy (rename_nf f y)
  = list_el_gen (normal_form_eqb phi) phi sx x sy y.
Proof.
  induction x; intros hx f y sx sy hf.
  all: destruct (nf_is_cons y) eqn:cy.
  all: try (assert (c1 : nf_is_cons (rename_nf f y) = false) by (rw nf_is_cons_rename; exact cy);
    rewrite (list_el_gen_other_r _ _ _ _ _ _ c1) (list_el_gen_other_r _ _ _ _ _ _ cy);
    exact (fst (IH _ hx f y hf))).
  all: try (match goal with |- list_el_gen _ _ _ (rename_nf _ ?X) _ _ = _ =>
    assert (c0 : nf_is_cons X = false) by reflexivity;
    assert (c1 : nf_is_cons (rename_nf f X) = false) by reflexivity;
    rewrite (list_el_gen_other_l _ _ _ _ _ _ c1) (list_el_gen_other_l _ _ _ _ _ _ c0) end;
    exact (fst (IH _ hx f y hf))).
  destruct y; try discriminate cy.
  cbn [rename_nf list_el_gen]. cbn [nf_size] in hx.
  rw (snd (snd (snd (IH x1 ltac:(lia) f y1 hf))) sx sy) (IHx2 ltac:(lia) f y2 sx sy hf).
  reflexivity.
Qed.

Lemma branch_el_gen_rename_ih x : nf_size x < k -> forall f y sx sy, injective f ->
  branch_el_gen (normal_form_eqb phi) phi sx (rename_nf f x) sy (rename_nf f y)
  = branch_el_gen (normal_form_eqb phi) phi sx x sy y.
Proof.
  intros hx f y sx sy hf.
  destruct (nf_is_branch x) eqn:bx; cycle 1.
  { assert (c1 : nf_is_branch (rename_nf f x) = false) by (rw nf_is_branch_rename; exact bx).
    rewrite (branch_el_gen_other_l _ _ _ _ _ _ c1) (branch_el_gen_other_l _ _ _ _ _ _ bx).
    exact (fst (IH _ hx f y hf)). }
  destruct (nf_is_branch y) eqn:by_; cycle 1.
  { assert (c1 : nf_is_branch (rename_nf f y) = false) by (rw nf_is_branch_rename; exact by_).
    rewrite (branch_el_gen_other_r _ _ _ _ _ _ c1) (branch_el_gen_other_r _ _ _ _ _ _ by_).
    exact (fst (IH _ hx f y hf)). }
  destruct x; try discriminate bx. destruct y; try discriminate by_.
  rw !rename_nf_branch. cbn [branch_el_gen]. cbn [nf_size] in hx.
  rw (fst (snd (IH x1 ltac:(lia) f y1 hf))).
  destruct (normal_form_eqb phi x1 y1) eqn:ec; [|reflexivity].
  rw (nf_eqb_len _ _ _ ec) andb_true_l andb_true_l.
  assert (hs : injective (shiftn (nf_len y1) f)) by now apply shiftn_injective.
  rw (snd (snd (snd (IH x2 ltac:(lia) _ y2 hs))) sx sy) (fst (IH x3 ltac:(lia) _ y3 hs)).
  reflexivity.
Qed.

Lemma branches_el_gen_rename_ih x : nf_size x < k -> forall f y sx sy, injective f ->
  branches_el_gen (normal_form_eqb phi) phi sx (rename_nf f x) sy (rename_nf f y)
  = branches_el_gen (normal_form_eqb phi) phi sx x sy y.
Proof.
  induction x; intros hx f y sx sy hf.
  all: destruct (nf_is_cons y) eqn:cy.
  all: try (assert (c1 : nf_is_cons (rename_nf f y) = false) by (rw nf_is_cons_rename; exact cy);
    rewrite (branches_el_gen_other_r _ _ _ _ _ _ c1) (branches_el_gen_other_r _ _ _ _ _ _ cy);
    exact (fst (IH _ hx f y hf))).
  all: try (match goal with |- branches_el_gen _ _ _ (rename_nf _ ?X) _ _ = _ =>
    assert (c0 : nf_is_cons X = false) by reflexivity;
    assert (c1 : nf_is_cons (rename_nf f X) = false) by reflexivity;
    rewrite (branches_el_gen_other_l _ _ _ _ _ _ c1) (branches_el_gen_other_l _ _ _ _ _ _ c0) end;
    exact (fst (IH _ hx f y hf))).
  destruct y; try discriminate cy.
  cbn [rename_nf]. rw !branches_el_gen_cons. cbn [nf_size] in hx.
  rw (branch_el_gen_rename_ih x1 ltac:(lia) f y1 sx sy hf) (IHx2 ltac:(lia) f y2 sx sy hf).
  reflexivity.
Qed.

End RenameElGen.

(** Two branch lists whose tests sit at different depths compare false. *)
Lemma branches_el_gen_tests_depth_false phi sx x sy y :
  nf_tests_depth x <> nf_tests_depth y ->
  branches_el_gen (normal_form_eqb phi) phi sx x sy y = false.
Proof.
  intro ne.
  destruct (nf_is_cons x) eqn:cx; cycle 1.
  { rw branches_el_gen_other_l //. exact (nf_eqb_tests_depth_false _ _ _ ne). }
  destruct (nf_is_cons y) eqn:cy; cycle 1.
  { rw branches_el_gen_other_r //. exact (nf_eqb_tests_depth_false _ _ _ ne). }
  destruct x; try discriminate cx. destruct y; try discriminate cy.
  rw branches_el_gen_cons.
  enough (e : branch_el_gen (normal_form_eqb phi) phi sx x1 sy y1 = false) by (rw e; reflexivity).
  destruct x1, y1; cbn [nf_tests_depth] in ne; cbn [branch_el_gen normal_form_eqb]; try reflexivity;
    try (cbn [nf_len] in ne; congruence).
  rw (nf_eqb_len_false phi _ _ ne). reflexivity.
Qed.

Lemma rename_nf_eqb_gen phi k :
  forall n, nf_size n < k -> forall f m, injective f ->
  (normal_form_eqb phi (rename_nf f n) (rename_nf f m) = normal_form_eqb phi n m)
  × (normal_form_eqb phi (rename_nf_ctx f n) (rename_nf_ctx f m)
       = normal_form_eqb phi n m)
  × ((forall j, normal_form_eqb phi (rename_nf_mfix j f n) (rename_nf_mfix j f m)
       = normal_form_eqb phi n m)
     × (forall sn sm, normal_type_el_eqb phi sn (rename_nf f n) sm (rename_nf f m)
       = normal_type_el_eqb phi sn n sm m)).
Proof.
  induction k as [|k IH]; intros n hn f m hf; [cbn in hn; lia|].
  assert (hfs : forall j, injective (shiftn j f)) by (intro; now apply shiftn_injective).
  assert (main : forall m, normal_form_eqb phi (rename_nf f n) (rename_nf f m)
                   = normal_form_eqb phi n m).
  { clear m. intro m. destruct n, m;
      rw ?rename_nf_case ?rename_nf_branch ?rename_nf_fix ?rename_nf_cofix;
      cbn [rename_nf]; try reflexivity.
    all: cbn [nf_size] in hn.
    all: try rw nf_eqb_nfRel_rename //.
    all: cbn [normal_form_eqb].
    all: repeat match goal with
      | |- context [normal_form_eqb ?ph (rename_nf ?g ?x) (rename_nf ?g ?y)] =>
          rw (fst (IH x ltac:(lia) g y ltac:(auto)))
      | |- context [normal_form_eqb ?ph (rename_nf_ctx ?g ?x) (rename_nf_ctx ?g ?y)] =>
          rw (fst (snd (IH x ltac:(lia) g y ltac:(auto))))
      | |- context [el_gen (normal_form_eqb ?ph) ?ph _ (rename_nf ?g ?x) _ (rename_nf ?g ?y)] =>
          rw (snd (snd (snd (IH x ltac:(lia) g y ltac:(auto)))))
      end.
    all: try reflexivity.
    (* The three shapes whose inner shift is the LENGTH of a sub-form: the two
       blocks, a branch's context, and a case's predicate context.  Equal
       lengths let the induction hypothesis through; different ones make both
       sides false, since a comparison of two forms of different length is. *)
    all: try match goal with
      | |- context [normal_form_eqb ?ph (rename_nf_mfix (nf_len ?x) ?g ?x)
                                       (rename_nf_mfix (nf_len ?y) ?g ?y)] =>
          destruct (Nat.eq_dec (nf_len x) (nf_len y)) as [elen|nelen];
          [ rw elen (fst (snd (snd (IH x ltac:(lia) g y hf))) (nf_len y))
          | rw (nf_eqb_len_false ph _ _ nelen)
               (nf_eqb_rename_mfix_false ph _ _ g _ _ nelen) ]
      end.
    all: try match goal with
      | |- context [normal_form_eqb ?ph (rename_nf (shiftn (nf_len ?x) ?g) _)
                                       (rename_nf (shiftn (nf_len ?y) ?g) _)] =>
          destruct (Nat.eq_dec (nf_len x) (nf_len y)) as [elen|nelen];
          [ rw elen | rw (nf_eqb_len_false ph _ _ nelen) ]
      end.
    all: repeat match goal with
      | |- context [normal_form_eqb ?ph (rename_nf ?g ?x) (rename_nf ?g ?y)] =>
          rw (fst (IH x ltac:(lia) g y ltac:(auto)))
      end.
    (* and the one whose shift is the depth of a case's tests *)
    all: try match goal with
      | |- context [normal_form_eqb ?ph (rename_nf (shiftn (nf_tests_depth ?x) ?g) _)
                                       (rename_nf (shiftn (nf_tests_depth ?y) ?g) _)] =>
          destruct (Nat.eq_dec (nf_tests_depth x) (nf_tests_depth y)) as [edep|nedep];
          [ rw edep | rw (nf_eqb_tests_depth_false ph _ _ nedep) ]
      end.
    all: repeat match goal with
      | |- context [normal_form_eqb ?ph (rename_nf ?g ?x) (rename_nf ?g ?y)] =>
          rw (fst (IH x ltac:(lia) g y ltac:(auto)))
      end.
    (* the comparisons up to lifts of a match's return, branch and test
       types (TO_REVIEW note 37) *)
    all: try match goal with
      | |- context [branches_el_gen (normal_form_eqb ?ph) ?ph ?sx (rename_nf ?g ?x) ?sy (rename_nf ?g ?y)] =>
          rw (branches_el_gen_rename_ih ph k IH x ltac:(lia) g y sx sy hf)
      end.
    all: try match goal with
      | |- context [el_gen (normal_form_eqb ?ph) ?ph ?sx (rename_nf (shiftn (nf_len ?x) ?g) ?a)
                     ?sy (rename_nf (shiftn (nf_len ?y) ?g) ?b)] =>
          destruct (Nat.eq_dec (nf_len x) (nf_len y)) as [elen|nelen];
          [ rw elen (snd (snd (snd (IH a ltac:(lia) _ b (hfs _)))))
          | rw (nf_eqb_len_false ph _ _ nelen) ]
      end.
    all: try match goal with
      | |- context [list_el_gen (normal_form_eqb ?ph) ?ph ?sx (rename_nf (shiftn (nf_tests_depth ?x) ?g) ?a)
                     ?sy (rename_nf (shiftn (nf_tests_depth ?y) ?g) ?b)] =>
          destruct (Nat.eq_dec (nf_tests_depth x) (nf_tests_depth y)) as [edep|nedep];
          [ rw edep (list_el_gen_rename_ih ph k IH a ltac:(lia) _ b sx sy (hfs _))
          | rw (branches_el_gen_tests_depth_false ph sx x sy y nedep) ]
      end.
    all: try reflexivity.
    all: rw ?andb_false_l ?andb_false_r //. }
  split; [exact (main m)|split].
  - destruct n; try (destruct m; [..|rw rename_nf_ctx_cons; cbn; reflexivity|idtac|idtac|idtac|idtac]; exact (main _)).
    destruct m; try (rw rename_nf_ctx_cons; cbn; reflexivity).
    rw !rename_nf_ctx_cons. cbn [normal_form_eqb nf_size] in hn |- *.
    destruct (Nat.eq_dec (nf_len n2) (nf_len m2)) as [e|ne].
    2:{ rw (nf_eqb_len_false phi _ _ ne) (nf_eqb_rename_ctx_false phi f _ _ ne).
        rw !andb_false_r //. }
    rw e (fst (snd (IH n2 ltac:(lia) f m2 hf))). f_equal.
    pose proof (nf_size_pos n2).
    destruct n1, m1; cbn [rename_nf_decl];
      try (refine (fst (IH _ _ f _ hf)); cbn [nf_size] in hn |- *; lia);
      cbn [rename_nf normal_form_eqb nf_size] in hn |- *; try reflexivity.
    all: repeat match goal with
      | |- context [normal_form_eqb ?ph (rename_nf ?g ?x) (rename_nf ?g ?y)] =>
          rw (fst (IH x ltac:(lia) g y ltac:(auto)))
      end.
    all: reflexivity.
  - split; cycle 1.
    { (* the comparison up to lifts *)
      intros sn sm.
      destruct (nf_el_core n) eqn:hc.
      - assert (hc' : nf_el_core (rename_nf f n) = true)
          by (destruct n; try discriminate hc; reflexivity).
        rw (el_gen_generic _ phi sn n sm m hc) (el_gen_generic _ phi sn _ sm (rename_nf f m) hc').
        rw -rename_nf_strip_up rename_nf_core_sort. f_equal. exact (main _).
      - destruct n; try discriminate hc.
        + rw (el_gen_strip_r _ phi sn _ sm m) (el_gen_strip_r _ phi sn _ sm (rename_nf f m)).
          rw -rename_nf_strip_up rename_nf_core_sort.
          pose proof (nf_strip_up_not_up m) as hnu.
          destruct (nf_strip_up m); cbn [rename_nf el_gen]; try reflexivity.
          * cbn [nf_size] in hn.
            repeat match goal with
            | |- context [normal_form_eqb ?ph (rename_nf ?g ?x) (rename_nf ?g ?y)] =>
                rw (fst (IH x ltac:(lia) g y ltac:(auto)))
            | |- context [el_gen (normal_form_eqb ?ph) ?ph _ (rename_nf ?g ?x) _ (rename_nf ?g ?y)] =>
                rw (snd (snd (snd (IH x ltac:(lia) g y ltac:(auto)))))
            end.
            reflexivity.
          * exfalso. exact (hnu _ _ _ eq_refl).
        + cbn [rename_nf el_gen nf_size] in hn |- *.
          exact (snd (snd (snd (IH n ltac:(lia) f m hf))) _ _).
        + rw (el_gen_strip_r _ phi sn _ sm m) (el_gen_strip_r _ phi sn _ sm (rename_nf f m)).
          rw -rename_nf_strip_up rename_nf_core_sort.
          pose proof (nf_strip_up_not_up m) as hnu.
          destruct (nf_strip_up m); cbn [rename_nf el_gen]; try reflexivity.
          * exfalso. exact (hnu _ _ _ eq_refl).
          * cbn [nf_size] in hn.
            repeat match goal with
            | |- context [normal_form_eqb ?ph (rename_nf ?g ?x) (rename_nf ?g ?y)] =>
                rw (fst (IH x ltac:(lia) g y ltac:(auto)))
            end.
            reflexivity. }
    intro j.
    destruct n; try (destruct m; [..|rw rename_nf_mfix_cons; cbn; reflexivity|idtac|idtac|idtac|idtac]; exact (main _)).
    destruct m; try (rw rename_nf_mfix_cons; cbn; reflexivity).
    rw !rename_nf_mfix_cons. cbn [normal_form_eqb nf_size] in hn |- *.
    rw (fst (snd (snd (IH n2 ltac:(lia) f m2 hf))) j). f_equal.
    pose proof (nf_size_pos n2).
    destruct n1, m1; cbn [rename_nf_def];
      try (refine (fst (IH _ _ f _ hf)); cbn [nf_size] in hn |- *; lia);
      cbn [rename_nf normal_form_eqb nf_size] in hn |- *; try reflexivity.
    all: repeat match goal with
      | |- context [normal_form_eqb ?ph (rename_nf ?g ?x) (rename_nf ?g ?y)] =>
          rw (fst (IH x ltac:(lia) g y ltac:(auto)))
      | |- context [el_gen (normal_form_eqb ?ph) ?ph _ (rename_nf ?g ?x) _ (rename_nf ?g ?y)] =>
          rw (snd (snd (snd (IH x ltac:(lia) g y ltac:(auto)))))
      end.
    all: reflexivity.
Qed.

(** Identity renaming preserves forms, including context and recursive
    block annotations with their own binder depths. *)
Lemma rename_nf_identity_gen k :
  forall n, nf_size n < k -> forall f, (forall i, f i = i) ->
  rename_nf f n = n × rename_nf_ctx f n = n ×
    (forall j, rename_nf_mfix j f n = n).
Proof.
  induction k as [|k IH]; intros n hn f hf; [cbn in hn; lia|].
  assert (hfs : forall j i, shiftn j f i = i).
  { intros j i. unfold shiftn. destruct (Nat.ltb_spec i j); [reflexivity|].
    rw hf. lia. }
  assert (main : rename_nf f n = n).
  { destruct n; rw ?rename_nf_case ?rename_nf_fix ?rename_nf_cofix ?rename_nf_branch;
      cbn [rename_nf].
    all: cbn [nf_size] in hn.
    all: try rw hf.
    all: repeat match goal with
      | |- context [rename_nf ?g ?x] =>
          rw (fst (IH x ltac:(cbn [nf_size] in hn |- *; lia) g ltac:(auto)))
      | |- context [rename_nf_ctx ?g ?x] =>
          rw (fst (snd (IH x ltac:(cbn [nf_size] in hn |- *; lia) g ltac:(auto))))
      | |- context [rename_nf_mfix ?j ?g ?x] =>
          rw (snd (snd (IH x ltac:(cbn [nf_size] in hn |- *; lia) g ltac:(auto))) j)
      end.
    all: reflexivity. }
  split; [exact main|split].
  - destruct n; try exact main.
    rw rename_nf_ctx_cons. f_equal.
    + pose proof (nf_size_pos n2).
      destruct n1; cbn [rename_nf_decl];
        try (exact (fst (IH _ ltac:(cbn [nf_size] in hn |- *; lia) f hf))).
      all: cbn [nf_size] in hn.
      all: repeat match goal with
        | |- context [rename_nf ?g ?x] =>
            rw (fst (IH x ltac:(cbn [nf_size] in hn |- *; lia) g ltac:(auto)))
        end.
      all: reflexivity.
    + exact (fst (snd (IH n2 ltac:(cbn [nf_size] in hn |- *; lia) f hf))).
  - intro j. destruct n; try exact main.
    rw rename_nf_mfix_cons. f_equal.
    + pose proof (nf_size_pos n2).
      destruct n1; cbn [rename_nf_def];
        try (exact (fst (IH _ ltac:(cbn [nf_size] in hn |- *; lia) f hf))).
      all: cbn [nf_size] in hn.
      all: repeat match goal with
        | |- context [rename_nf ?g ?x] =>
            rw (fst (IH x ltac:(cbn [nf_size] in hn |- *; lia) g ltac:(auto)))
        end.
      all: reflexivity.
    + exact (snd (snd (IH n2 ltac:(cbn [nf_size] in hn |- *; lia) f hf)) j).
Qed.

Lemma rename_nf_id n : rename_nf ren_id n = n.
Proof. exact (fst (rename_nf_identity_gen (S (nf_size n)) n ltac:(lia) ren_id ltac:(reflexivity))). Qed.

Lemma rename_nf_ctx_id n : rename_nf_ctx ren_id n = n.
Proof. exact (fst (snd (rename_nf_identity_gen (S (nf_size n)) n ltac:(lia) ren_id ltac:(reflexivity)))). Qed.

Lemma rename_nf_mfix_id j n : rename_nf_mfix j ren_id n = n.
Proof. exact (snd (snd (rename_nf_identity_gen (S (nf_size n)) n ltac:(lia) ren_id ltac:(reflexivity))) j). Qed.

(** Comparison of normal forms is invariant under an injective renaming.  The
    injectivity is what keeps [nfRel] apart: a renaming that merged two
    variables would identify two forms the comparator distinguishes. *)
Theorem rename_nf_eqb phi f n m : injective f ->
  normal_form_eqb phi (rename_nf f n) (rename_nf f m) = normal_form_eqb phi n m.
Proof.
  intro hf.
  exact (fst (rename_nf_eqb_gen phi (S (nf_size n)) n ltac:(lia) f m hf)).
Qed.

(** The comparison of a term's normal type with an expected one ignores the
    lifts on both sides; renaming preserves it as it does [normal_form_eqb]. *)
Theorem rename_normal_type_el_eqb phi f sx x sy y : injective f ->
  normal_type_el_eqb phi sx (rename_nf f x) sy (rename_nf f y) =
  normal_type_el_eqb phi sx x sy y.
Proof.
  intro hf.
  exact (snd (snd (snd (rename_nf_eqb_gen phi (S (nf_size x)) x ltac:(lia) f y hf))) sx sy).
Qed.

(* ===================================================================== *)
(** * The renaming a derivation may be moved along                        *)
(* ===================================================================== *)

Section RenamingHypothesis.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A renaming that normalization derivations follow: a typing renaming, which
    moves the typing premises and the conversion decorations; injective, which
    keeps the outcome of the tests of irrelevant matches; and one that keeps
    assumptions assumptions, since [urenaming] lets an assumption be renamed to
    a definition while [dn_whne_rel] is blocked exactly on assumptions. *)
Definition nren (Γ Δ : context) (f : nat -> nat) : Type :=
  renaming xpredT Σ Γ Δ f × injective f ×
  (forall i, option_map decl_body (nth_error Γ i) = Some None ->
     option_map decl_body (nth_error Δ (f i)) = Some None) ×
  (* A declaration records the sort of its type, and [dn_neutral_rel] reads it
     off the declaration the variable resolves to.  [urenaming] predates that
     annotation and says nothing about it, so the renaming carries it here, for
     the reason the component above exists: what a rule READS has to travel. *)
  (forall i, option_map decl_sort (nth_error Γ i)
           = option_map decl_sort (nth_error Δ (f i))).

Lemma nren_renaming {Γ Δ f} : nren Γ Δ f -> renaming (shiftnP #|Γ| xpredT) Σ Γ Δ f.
Proof.
  intros [[w u] _]. split; [exact w|].
  eapply urenaming_ext; [..|exact u]; [now rw shiftnP_xpredT|reflexivity].
Qed.

Lemma nren_typing {Γ Δ f t A} : nren Γ Δ f ->
  typing Σ Γ t A -> typing Σ Δ (rename f t) (rename f A).
Proof. intros h. exact (typing_rename_P (nren_renaming h)). Qed.

Lemma nren_conv {Γ Δ f  t u A B} : nren Γ Δ f -> typing Σ Γ B A ->
  convSpec0 typing Σ Γ  t u A ->
  convSpec0 typing Σ Δ  (rename f t) (rename f u) (rename f A).
Proof.
  intros h hB. apply (convSpec0_rename (nren_renaming h)).
  exact (wf_local_closed_context (typing_wf_local hB)).
Qed.

Lemma nren_ext {Γ Δ f g} : f ≐1 g -> nren Γ Δ f -> nren Γ Δ g.
Proof.
  intros e [[w u] [hi [hb hs]]].
  split; [split; [exact w|]|split; [|split]].
  - eapply urenaming_ext; [..|exact u]; [reflexivity|exact e].
  - intros i j. rw -!e. apply hi.
  - intros i. rw -e. apply hb.
  - intros i. rw -e. apply hs.
Qed.

Lemma nren_snoc {Γ Δ f d} : nren Γ Δ f -> wf_local Σ (Γ ,, d) ->
  nren (Γ ,, d) (Δ ,, map_decl (rename f) d) (shiftn 1 f).
Proof.
  intros h w. pose proof h as [[wΔ u] [hi [hb hsort]]].
  assert (wd : wf_local Σ (Δ ,, map_decl (rename f) d)).
  { apply All_local_env_tip in w as [_ hj].
    apply All_local_env_snoc; [exact wΔ|].
    eapply lift_typing_map with (j := j_decl_s _ (Some _)) => //.
    eapply lift_typing_impl; [exact hj|]; intros t T HT; now eapply nren_typing. }
  split; [split; [exact wd|]|split; [|split]].
  - destruct d as [na [b|] ty].
    + eapply urenaming_ext; [..|eapply urenaming_vdef; exact u];
        [now rw shiftnP_xpredT|reflexivity].
    + eapply urenaming_ext; [..|eapply urenaming_vass; exact u];
        [now rw shiftnP_xpredT|reflexivity].
  - now apply shiftn_injective.
  - intros [|i]; rw /shiftn /=.
    + destruct d as [na [b|] ty]; cbn; congruence.
    + replace (S i - 1) with i by lia. apply hb.
  - intros [|i]; rw /shiftn /=; [reflexivity|].
    replace (S i - 1) with i by lia. apply hsort.
Qed.

Lemma nren_app {Γ Δ f} Ξ : nren Γ Δ f -> wf_local Σ (Γ ,,, Ξ) ->
  nren (Γ ,,, Ξ) (Δ ,,, rename_context f Ξ) (shiftn #|Ξ| f).
Proof.
  intros h. induction Ξ as [|d Ξ ih]; intros w.
  - cbn. eapply nren_ext; [|exact h]. intro i; now rw shiftn0.
  - rw rename_context_snoc0. cbn [length].
    apply All_local_env_tip in w as w'.
    specialize (ih (fst w')).
    eapply nren_ext; [|exact (nren_snoc (d := d) ih w)].
    intro i. rw shiftn_add. reflexivity.
Qed.

(** Renaming binders alone is a renaming, which is what moves a derivation
    between two contexts that differ only in the names its declarations carry. *)
Lemma nren_alpha {Γ Γ'} : wf_local Σ Γ' -> eq_context_upto_names Γ Γ' ->
  nren Γ Γ' ren_id.
Proof.
  intros w h. split; [split; [exact w|]|split; [|split]].
  - intros i decl _ e.
    destruct (All2_nth_error_Some _ _ h e) as (decl' & e' & r).
    exists decl'. split; [exact e'|].
    destruct r; cbn; (split; [assumption|]); split; reflexivity.
  - intros i j e. exact e.
  - intros i e.
    destruct (nth_error Γ i) as [decl|] eqn:en; [|discriminate e].
    destruct (All2_nth_error_Some _ _ h en) as (decl' & e' & r).
    unfold ren_id. rw e'. destruct r; cbn in e |- *; [reflexivity|discriminate e].
  - intros i. unfold ren_id.
    destruct (nth_error Γ i) as [decl|] eqn:en.
    + destruct (All2_nth_error_Some _ _ h en) as (decl' & e' & r).
      rw e'. destruct r; cbn; reflexivity.
    + assert (e' : nth_error Γ' i = None).
      { apply nth_error_None. rw -(All2_length h).
        apply nth_error_None. exact en. }
      rw e' //.
Qed.

Lemma wf_local_alpha {Γ Γ'} : eq_context_upto_names Γ Γ' -> wf_local Σ Γ ->
  wf_local Σ Γ'.
Proof.
  induction 1 as [|d d' Γ0 Γ0' r h IH]; intro w; [exact w|].
  destruct (All_local_env_tip w) as [w0 hj].
  pose proof (w0' := IH w0).
  assert (tr : forall t T, typing Σ Γ0 t T -> typing Σ Γ0' t T).
  { intros t T HT. pose proof (ht := nren_typing (nren_alpha w0' h) HT).
    rw !(rename_ren_id _) in ht. exact ht. }
  apply All_local_env_snoc; [exact w0'|].
  destruct r; cbn in hj |- *;
    match goal with H : eq_binder_annot ?x ?y |- _ =>
      assert (hr : x.(binder_relevance) = y.(binder_relevance)) by exact H end;
    rw -hr; eapply lift_typing_impl; try exact hj; exact tr.
Qed.

End RenamingHypothesis.

(** A universe instance carries no de Bruijn index, so renaming leaves the form
    that records it alone.  Every rule that stores an instance reads this. *)
Lemma rename_nf_normal_instance f u :
  rename_nf f (normal_instance u) = normal_instance u.
Proof. induction u; cbn; congruence. Qed.

Lemma rename_nf_masked_instance f v u :
  rename_nf f (masked_instance v u) = masked_instance v u.
Proof.
  induction u in v |- *; cbn; [reflexivity|].
  destruct v as [|[] v]; cbn; now rewrite IHu.
Qed.

Lemma rename_nf_el_arg f u ty a :
  rename_nf f (el_arg u ty a) = el_arg u ty (rename_nf f a).
Proof.
  unfold el_arg. destruct (PCUICEraseAnnotations.up_core ty) as [| | | | | ? ? ? D C | | | | | | | | | | | | | ];
    try reflexivity.
  destruct (PCUICEraseAnnotations.up_core D); try reflexivity. destruct (PCUICEraseAnnotations.up_core C); try reflexivity.
  destruct a; cbn [rename_nf]; reflexivity.
Qed.

Lemma rename_nf_el_args f u tel n :
  rename_nf f (el_args u tel n) = el_args u tel (rename_nf f n).
Proof.
  induction tel in n |- *; cbn [el_args]; [destruct n; reflexivity|].
  destruct n; try reflexivity.
  cbn [rename_nf el_args]. rewrite IHtel. rewrite rename_nf_el_arg. reflexivity.
Qed.

Lemma rename_nf_nf_skipn f k n :
  rename_nf f (nf_skipn k n) = nf_skipn k (rename_nf f n).
Proof.
  induction k in n |- *; cbn [nf_skipn]; [destruct n; reflexivity|].
  destruct n; try reflexivity. cbn [rename_nf nf_skipn]. apply IHk.
Qed.

Lemma rename_nf_nf_up f s s' n :
  rename_nf f (nf_up s s' n) = nf_up s s' (rename_nf f n).
Proof. destruct n; reflexivity. Qed.

End AbstractPositivity.

Set Default Goal Selector "!".
