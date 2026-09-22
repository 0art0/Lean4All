(* Distributed under the terms of the MIT license. *)
(** Renaming of deep forms and normalization derivations. Renamings must be
   injective and preserve local definitions, so both outcomes of the
   irrelevant-case comparison remain stable under binders. Longer notes:
   [proof-commentary.md#pcuicnormalrename]. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICCases
     PCUICSigmaCalculus PCUICRenameDef PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv
     PCUICOnFreeVars PCUICClosed PCUICClosedTyp PCUICRenameConv PCUICRenameTyp PCUICEquality
     PCUICWeakeningConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal.

Set Default Goal Selector "!".

(** ** Renaming normal forms *)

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
  | nfProd r a b => nfProd r (rename_nf f a) (rename_nf (shiftn 1 f) b)
  | nfLambda r a b t =>
      nfLambda r (rename_nf f a) (rename_nf (shiftn 1 f) b) (rename_nf (shiftn 1 f) t)
  | nfConst c u => nfConst c (rename_nf f u)
  | nfInd i u a => nfInd i (rename_nf f u) (rename_nf f a)
  | nfConstruct i k u a => nfConstruct i k (rename_nf f u) (rename_nf f a)
  | nfApp g a b t => nfApp (rename_nf f g) (rename_nf f a) (rename_nf (shiftn 1 f) b)
      (rename_nf f t)
  | nfCase i np r u a ctx p bs c ts =>
      nfCase i np r (rename_nf f u) (rename_nf f a)
        ((fix rctx (l : normal_form) : normal_form :=
            match l with
            | nfCons x tl =>
                nfCons (match x with
                        | nfAssum r' t => nfAssum r' (rename_nf (shiftn (nf_len tl) f) t)
                        | nfDef r' t b =>
                            nfDef r' (rename_nf (shiftn (nf_len tl) f) t) (rename_nf (shiftn (nf_len tl) f) b)
                        | x => rename_nf f x
                        end) (rctx tl)
            | x => rename_nf f x
            end) ctx)
        (rename_nf (shiftn (nf_len ctx) f) p)
        (rename_nf f bs) (rename_nf f c)
        (rename_nf (shiftn (nf_tests_depth bs) f) ts)
  | nfProj p a c => nfProj p (rename_nf f a) (rename_nf f c)
  | nfFix i ds a =>
      nfFix i
        ((fix rmfix (l : normal_form) : normal_form :=
            match l with
            | nfCons x tl =>
                nfCons (match x with
                        | nfMfix r' k t b => nfMfix r' k (rename_nf f t) (rename_nf (shiftn (nf_len ds) f) b)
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
                        | nfMfix r' k t b => nfMfix r' k (rename_nf f t) (rename_nf (shiftn (nf_len ds) f) b)
                        | x => rename_nf f x
                        end) (rmfix tl)
            | x => rename_nf f x
            end) ds)
        (rename_nf f a)
  | nfMfix r k t b => nfMfix r k (rename_nf f t) (rename_nf f b)
  | nfBranch ctx t b =>
      nfBranch
        ((fix rctx (l : normal_form) : normal_form :=
            match l with
            | nfCons x tl =>
                nfCons (match x with
                        | nfAssum r' t => nfAssum r' (rename_nf (shiftn (nf_len tl) f) t)
                        | nfDef r' t b =>
                            nfDef r' (rename_nf (shiftn (nf_len tl) f) t) (rename_nf (shiftn (nf_len tl) f) b)
                        | x => rename_nf f x
                        end) (rctx tl)
            | x => rename_nf f x
            end) ctx)
        (rename_nf (shiftn (nf_len ctx) f) t) (rename_nf (shiftn (nf_len ctx) f) b)
  | nfAssum r t => nfAssum r (rename_nf f t)
  | nfDef r t b => nfDef r (rename_nf f t) (rename_nf f b)
  | nfUniverse u => nfUniverse u
  | nfArg r a b t => nfArg r (rename_nf f a) (rename_nf (shiftn 1 f) b) (rename_nf f t)
  | nfNil => nfNil
  | nfCons a b => nfCons (rename_nf f a) (rename_nf f b)
  end.

Definition rename_nf_decl (f : nat -> nat) (k : nat) (x : normal_form) : normal_form :=
  match x with
  | nfAssum r' t => nfAssum r' (rename_nf (shiftn k f) t)
  | nfDef r' t b => nfDef r' (rename_nf (shiftn k f) t) (rename_nf (shiftn k f) b)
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
  | nfMfix r' k t b => nfMfix r' k (rename_nf f t) (rename_nf (shiftn m f) b)
  | x => rename_nf f x
  end.

Definition rename_nf_mfix (m : nat) (f : nat -> nat) : normal_form -> normal_form :=
  fix rmfix (l : normal_form) : normal_form :=
    match l with
    | nfCons x tl => nfCons (rename_nf_def m f x) (rmfix tl)
    | x => rename_nf f x
    end.

Lemma rename_nf_case f i np r u a ctx p bs c ts :
  rename_nf f (nfCase i np r u a ctx p bs c ts) =
  nfCase i np r (rename_nf f u) (rename_nf f a) (rename_nf_ctx f ctx)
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
  rename_nf f (nfCoFix i ds a) = nfCoFix i (rename_nf_mfix (nf_len ds) f ds) (rename_nf f a).
Proof. reflexivity. Qed.

Fixpoint nf_size (n : normal_form) : nat :=
  match n with
  | nfProof a => S (nf_size a)
  | nfProd _ a b => S (nf_size a + nf_size b)
  | nfLambda _ a b t => S (nf_size a + nf_size b + nf_size t)
  | nfConst _ u => S (nf_size u)
  | nfInd _ u a => S (nf_size u + nf_size a)
  | nfConstruct _ _ u a => S (nf_size u + nf_size a)
  | nfApp g a b t => S (nf_size g + nf_size a + nf_size b + nf_size t)
  | nfCase _ _ _ u a ctx p bs c ts =>
      S (nf_size u + nf_size a + nf_size ctx + nf_size p + nf_size bs + nf_size c + nf_size ts)
  | nfProj _ a c => S (nf_size a + nf_size c)
  | nfFix _ ds a | nfCoFix _ ds a => S (nf_size ds + nf_size a)
  | nfMfix _ _ t b => S (nf_size t + nf_size b)
  | nfBranch ctx t b => S (nf_size ctx + nf_size t + nf_size b)
  | nfAssum _ t => S (nf_size t)
  | nfDef _ t b => S (nf_size t + nf_size b)
  | nfArg _ a b t => S (nf_size a + nf_size b + nf_size t)
  | nfCons a b => S (nf_size a + nf_size b)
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

Lemma nf_eqb_len phi n m : normal_form_eqb phi n m = true -> nf_len n = nf_len m.
Proof.
  induction n in m |- *; destruct m; cbn; try congruence.
  move/andP => [_ h]. f_equal. now apply IHn2.
Qed.

Lemma nf_len_rename_ctx f l : nf_len (rename_nf_ctx f l) = nf_len l.
Proof.
  induction l; cbn; auto. f_equal. exact IHl2.
Qed.

Lemma nf_len_rename_mfix m f l : nf_len (rename_nf_mfix m f l) = nf_len l.
Proof.
  induction l; cbn; auto. f_equal. exact IHl2.
Qed.

Lemma nf_tests_depth_rename f bs : nf_tests_depth (rename_nf f bs) = nf_tests_depth bs.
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
  normal_form_eqb phi (nfRel (f i)) (nfRel (f j)) = normal_form_eqb phi (nfRel i) (nfRel j).
Proof.
  cbn. destruct (eqb_spec i j) as [e|e], (eqb_spec (f i) (f j)) as [e'|e']; subst; auto.
  - congruence.
  - apply hf in e'. contradiction.
Qed.


Lemma rename_nf_ctx_cons f x tl :
  rename_nf_ctx f (nfCons x tl) = nfCons (rename_nf_decl f (nf_len tl) x) (rename_nf_ctx f tl).
Proof. reflexivity. Qed.

Lemma rename_nf_mfix_cons j f x tl :
  rename_nf_mfix j f (nfCons x tl) = nfCons (rename_nf_def j f x) (rename_nf_mfix j f tl).
Proof. reflexivity. Qed.

Lemma nf_size_pos n : 0 < nf_size n.
Proof. destruct n; cbn; lia. Qed.

Lemma nf_eqb_len_false phi n m : nf_len n <> nf_len m -> normal_form_eqb phi n m = false.
Proof.
  intro ne. destruct (normal_form_eqb phi n m) eqn:h; [|reflexivity].
  exfalso. apply ne. exact (nf_eqb_len _ _ _ h).
Qed.

Lemma rename_nf_eqb_gen phi k :
  forall n, nf_size n < k -> forall f m, injective f ->
  (normal_form_eqb phi (rename_nf f n) (rename_nf f m) = normal_form_eqb phi n m)
  × (normal_form_eqb phi (rename_nf_ctx f n) (rename_nf_ctx f m) = normal_form_eqb phi n m)
  × (forall j, normal_form_eqb phi (rename_nf_mfix j f n) (rename_nf_mfix j f m)
       = normal_form_eqb phi n m).
Proof.
  induction k as [|k IH]; intros n hn f m hf; [cbn in hn; lia|].
  assert (hfs : forall j, injective (shiftn j f)) by (intro; now apply shiftn_injective).
  assert (main : normal_form_eqb phi (rename_nf f n) (rename_nf f m) = normal_form_eqb phi n m).
  { destruct n, m; rw ?rename_nf_case ?rename_nf_branch ?rename_nf_fix ?rename_nf_cofix;
      cbn [rename_nf]; try reflexivity.
    all: cbn [nf_size] in hn.
    all: try rw nf_eqb_nfRel_rename //.
    all: cbn [normal_form_eqb].
    all: repeat match goal with
      | |- context [normal_form_eqb ?ph (rename_nf ?g ?x) (rename_nf ?g ?y)] =>
          rw (fst (IH x ltac:(lia) g y ltac:(auto)))
      | |- context [normal_form_eqb ?ph (rename_nf_ctx ?g ?x) (rename_nf_ctx ?g ?y)] =>
          rw (fst (snd (IH x ltac:(lia) g y ltac:(auto))))
      end.
    all: try reflexivity.
    + destruct (Nat.eq_dec (nf_len n3) (nf_len m3)) as [e3|ne3].
      2:{ rw (nf_eqb_len_false phi _ _ ne3) !andb_false_r //. }
      rw e3 (fst (IH n4 ltac:(lia) (shiftn (nf_len m3) f) m4 ltac:(auto))).
      destruct (Nat.eq_dec (nf_tests_depth n5) (nf_tests_depth m5)) as [e5|ne5].
      2:{ have h5 : normal_form_eqb phi n5 m5 = false.
          { destruct (normal_form_eqb phi n5 m5) eqn:h; [exfalso; apply ne5; exact (nf_tests_depth_eqb _ _ _ h)|reflexivity]. }
          rw h5 !andb_false_r //. }
      rw e5 (fst (IH n7 ltac:(lia) (shiftn (nf_tests_depth m5) f) m7 ltac:(auto))).
      reflexivity.
    + destruct (Nat.eq_dec (nf_len n1) (nf_len m1)) as [e1|ne1].
      2:{ rw (nf_eqb_len_false phi _ _ ne1).
          rw (nf_eqb_len_false phi (rename_nf_mfix _ f n1) (rename_nf_mfix _ f m1));
            [now rw !nf_len_rename_mfix|].
          rw !andb_false_r //. }
      rw e1 (snd (snd (IH n1 ltac:(lia) f m1 hf)) (nf_len m1)). reflexivity.
    + destruct (Nat.eq_dec (nf_len n1) (nf_len m1)) as [e1|ne1].
      2:{ rw (nf_eqb_len_false phi _ _ ne1).
          rw (nf_eqb_len_false phi (rename_nf_mfix _ f n1) (rename_nf_mfix _ f m1));
            [now rw !nf_len_rename_mfix|].
          rw !andb_false_r //. }
      rw e1 (snd (snd (IH n1 ltac:(lia) f m1 hf)) (nf_len m1)). reflexivity.
    + destruct (Nat.eq_dec (nf_len n1) (nf_len m1)) as [e1|ne1].
      2:{ rw (nf_eqb_len_false phi _ _ ne1) !andb_false_l //. }
      rw e1 (fst (IH n2 ltac:(lia) (shiftn (nf_len m1) f) m2 ltac:(auto)))
        (fst (IH n3 ltac:(lia) (shiftn (nf_len m1) f) m3 ltac:(auto))).
      reflexivity. }
  split; [exact main|split].
  - destruct n; try (destruct m; [..|rw rename_nf_ctx_cons; cbn; reflexivity]; exact main).
    destruct m; try (rw rename_nf_ctx_cons; cbn; reflexivity).
    rw !rename_nf_ctx_cons. cbn [normal_form_eqb nf_size] in hn |- *.
    destruct (Nat.eq_dec (nf_len n2) (nf_len m2)) as [e|ne].
    2:{ rw (nf_eqb_len_false phi _ _ ne).
        rw (nf_eqb_len_false phi (rename_nf_ctx f n2) (rename_nf_ctx f m2));
          [now rw !nf_len_rename_ctx|].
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
  - intro j.
    destruct n; try (destruct m; [..|rw rename_nf_mfix_cons; cbn; reflexivity]; exact main).
    destruct m; try (rw rename_nf_mfix_cons; cbn; reflexivity).
    rw !rename_nf_mfix_cons. cbn [normal_form_eqb nf_size] in hn |- *.
    rw (snd (snd (IH n2 ltac:(lia) f m2 hf)) j). f_equal.
    pose proof (nf_size_pos n2).
    destruct n1, m1; cbn [rename_nf_def];
      try (refine (fst (IH _ _ f _ hf)); cbn [nf_size] in hn |- *; lia);
      cbn [rename_nf normal_form_eqb nf_size] in hn |- *; try reflexivity.
    all: repeat match goal with
      | |- context [normal_form_eqb ?ph (rename_nf ?g ?x) (rename_nf ?g ?y)] =>
          rw (fst (IH x ltac:(lia) g y ltac:(auto)))
      end.
    all: reflexivity.
Qed.

Theorem rename_nf_eqb phi f n m : injective f ->
  normal_form_eqb phi (rename_nf f n) (rename_nf f m) = normal_form_eqb phi n m.
Proof. intro hf. exact (fst (rename_nf_eqb_gen phi (S (nf_size n)) n ltac:(lia) f m hf)). Qed.


(** ** Renaming contexts along a derivation *)

Section RenamingHypothesis.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A renaming that normalization derivations follow: a typing renaming, which
    moves the typing premises and conversion decorations; injective, which
    keeps the outcome of the tests of irrelevant matches; and one that keeps
    assumptions assumptions, since [urenaming] lets an assumption be renamed
    to a definition and [dn_whne_rel] is blocked exactly on assumptions. *)
Definition nren (Γ Δ : context) (f : nat -> nat) : Type :=
  renaming xpredT Σ Γ Δ f × injective f ×
  (forall i, option_map decl_body (nth_error Γ i) = Some None ->
     option_map decl_body (nth_error Δ (f i)) = Some None).

Lemma nren_renaming {Γ Δ f} : nren Γ Δ f -> renaming (shiftnP #|Γ| xpredT) Σ Γ Δ f.
Proof.
  intros [[w u] _]. split; [exact w|].
  eapply urenaming_ext; [..|exact u]; [now rw shiftnP_xpredT|reflexivity].
Qed.

Lemma nren_typing {Γ Δ f t A} : nren Γ Δ f ->
  typing Σ Γ t A -> typing Σ Δ (rename f t) (rename f A).
Proof. intros h. exact (typing_rename_P (nren_renaming h)). Qed.

Lemma nren_cumul {Γ Δ f pb t u A B} : nren Γ Δ f -> typing Σ Γ B A ->
  cumulSpec0 typing Σ Γ pb t u A ->
  cumulSpec0 typing Σ Δ pb (rename f t) (rename f u) (rename f A).
Proof.
  intros h hB. apply (cumulSpec0_rename (nren_renaming h)).
  exact (wf_local_closed_context (typing_wf_local hB)).
Qed.

Lemma nren_ext {Γ Δ f g} : f ≐1 g -> nren Γ Δ f -> nren Γ Δ g.
Proof.
  intros e [[w u] [hi hb]]. split; [split; [exact w|]|split].
  - eapply urenaming_ext; [..|exact u]; [reflexivity|exact e].
  - intros i j. rw -!e. apply hi.
  - intros i. rw -e. apply hb.
Qed.

Lemma nren_snoc {Γ Δ f d} : nren Γ Δ f -> wf_local Σ (Γ ,, d) ->
  nren (Γ ,, d) (Δ ,, map_decl (rename f) d) (shiftn 1 f).
Proof.
  intros h w. pose proof h as [[wΔ u] [hi hb]].
  assert (wd : wf_local Σ (Δ ,, map_decl (rename f) d)).
  { apply All_local_env_tip in w as [_ hj].
    apply All_local_env_snoc; [exact wΔ|].
    eapply lift_typing_map with (j := j_decl _) => //.
    eapply lift_typing_impl; [exact hj|]; intros t T HT; now eapply nren_typing. }
  split; [split; [exact wd|]|split].
  - destruct d as [na [b|] ty].
    + eapply urenaming_ext; [..|eapply urenaming_vdef; exact u];
        [now rw shiftnP_xpredT|reflexivity].
    + eapply urenaming_ext; [..|eapply urenaming_vass; exact u];
        [now rw shiftnP_xpredT|reflexivity].
  - now apply shiftn_injective.
  - intros [|i]; rw /shiftn /=.
    + destruct d as [na [b|] ty]; cbn; congruence.
    + replace (S i - 1) with i by lia. apply hb.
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

(** ** Binder names

    A context that differs from a well formed one only in its binder names is
    itself well formed. Upstream this is a corollary of [typing_alpha], which
    this branch does not have; here it is the IDENTITY renaming, applied
    declaration by declaration, which is why it belongs with the renaming
    hypothesis rather than with the deep normalization results that first
    needed it. *)
Lemma nren_alpha {Γ Γ'} : wf_local Σ Γ' -> eq_context_upto_names Γ Γ' ->
  nren Γ Γ' ren_id.
Proof.
  intros w h. split; [split; [exact w|]|split].
  - intros i decl _ e.
    destruct (All2_nth_error_Some _ _ h e) as (decl' & e' & r).
    exists decl'. split; [exact e'|].
    destruct r; cbn; (split; [assumption|]); split; reflexivity.
  - intros i j e. exact e.
  - intros i e.
    destruct (nth_error Γ i) as [decl|] eqn:en; [|discriminate e].
    destruct (All2_nth_error_Some _ _ h en) as (decl' & e' & r).
    unfold ren_id. rw e'. destruct r; cbn in e |- *; [reflexivity|discriminate e].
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


(** ** Syntactic facts the derivation rules read off renamed terms *)

Section RenamingFacts.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma normal_derivation_nf_len {j} (h : normal_derivation Σ j) :
  match j with
  | nj_context _ Ξ n => nf_len n = #|Ξ|
  | nj_mfix _ _ defs n => nf_len n = #|defs|
  | _ => True
  end.
Proof. induction h; cbn; auto; congruence. Qed.

Lemma nf_len_context {Γ Ξ n} : normal_derivation Σ (nj_context Γ Ξ n) -> nf_len n = #|Ξ|.
Proof. intro h. exact (normal_derivation_nf_len h). Qed.

Lemma nf_len_mfix {Γ Ξ defs n} : normal_derivation Σ (nj_mfix Γ Ξ defs n) -> nf_len n = #|defs|.
Proof. intro h. exact (normal_derivation_nf_len h). Qed.

Lemma rename_nf_normal_instance f u :
  rename_nf f (normal_instance u) = normal_instance u.
Proof. induction u; cbn; congruence. Qed.

Lemma isFixApp_rename f t : isFixApp (rename f t) = isFixApp t.
Proof.
  unfold isFixApp. induction t; cbn [rename]; rw ?head_tapp; auto.
Qed.

Lemma fix_relevance_rename f k mfix idx :
  fix_relevance Σ (map (map_def (rename f) (rename (shiftn k f))) mfix) idx =
  fix_relevance Σ mfix idx.
Proof.
  unfold fix_relevance. f_equal.
  enough (e : fix_recursive_inductive (map (map_def (rename f) (rename (shiftn k f))) mfix) idx
              = fix_recursive_inductive mfix idx) by now rw e.
  unfold fix_recursive_inductive. rw nth_error_map.
  destruct (nth_error mfix idx) as [[na ty bo ra]|] => //=.
  move: (rename_decompose_prod_assum f [] ty).
  rw shiftn0. cbn. intros ->.
  destruct (decompose_prod_assum [] ty) as [ctx concl].
  rw -(rename_smash_context f []).
  set (L := smash_context [] ctx).
  destruct (Nat.ltb_spec ra #|L|) as [hl|hl].
  2:{ rw !(proj2 (nth_error_None _ _)) //; len.
      all: move: hl; rw /L; len; lia. }
  rw (nth_error_rev_inv (rename_context f L)); [by rw rename_context_length|].
  rw (nth_error_rev_inv L) // rename_context_length nth_error_rename_context.
  destruct (nth_error L _) as [dd|] eqn:hn => //=.
  generalize (shiftn (#|L| - S (#|L| - S ra)) f). intro g.
  destruct (decompose_app (decl_type dd)) as [hd args] eqn:da.
  pose proof (decompose_app_notApp _ _ _ da) as nap.
  eapply decompose_app_inv in da. rw da rename_mkApps.
  rw !decompose_app_mkApps //.
  - destruct hd => //.
  - cbn. destruct hd; cbn; reflexivity.
Qed.

Lemma rename_closed_ind_type f ind mdecl idecl u :
  declared_inductive Σ ind mdecl idecl ->
  rename f (idecl.(ind_type)@[u]) = idecl.(ind_type)@[u].
Proof.
  intro hd. apply rename_closed. rw closedn_subst_instance.
  exact (declared_inductive_closed_type Σ mdecl ind idecl wfΣ hd).
Qed.

Lemma rename_closed_type_of_constructor f c mdecl idecl cdecl u :
  declared_constructor Σ c mdecl idecl cdecl ->
  rename f (type_of_constructor mdecl cdecl c u) = type_of_constructor mdecl cdecl c u.
Proof. intro hd. apply rename_closed. exact (declared_constructor_closed_type hd). Qed.

Lemma rename_proj_type f p mdecl idecl cdecl pdecl c args u :
  declared_projection Σ p mdecl idecl cdecl pdecl -> #|args| = mdecl.(ind_npars) ->
  rename f (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) =
  subst0 (rename f c :: List.rev (map (rename f) args)) pdecl.(proj_type)@[u].
Proof.
  intros hd hl. rw rename_subst0 /= map_rev. f_equal.
  rw List.length_rev hl. apply rename_closedn.
  rw closedn_subst_instance. exact (declared_projection_closed_type hd).
Qed.

(** What a well typed match knows: the premises of [type_Case]. *)
Lemma case_typing_inv {Γ ci p c brs T} :
  typing Σ Γ (tCase ci p c brs) T ->
  ∑ indices ps mdecl idecl,
    declared_inductive Σ ci.(ci_ind) mdecl idecl
    × (typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) (tSort ps))
    × (typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)))
    × case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl indices
        (case_predicate_context ci.(ci_ind) mdecl idecl p)
    × case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
        (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn)) brs.
Proof.
  intro h. depind h.
  - match goal with
    | hs : case_side_conditions _ _ _ _ _ _ _ _ _ _ _,
      hb : case_branch_typing _ _ _ _ _ _ _ _ _ _ _,
      hd : declared_inductive _ _ _ _,
      hr : typing _ _ (preturn _) _,
      hc : typing _ _ _ (mkApps (tInd _ _) _) |- _ =>
        exact (_; _; _; _; (hd, (hr, (hc, (hs, hb)))))
    end.
  - exact (IHh1 wfΣ).
Qed.

Lemma case_typing_wf {Γ ci p c brs T} :
  typing Σ Γ (tCase ci p c brs) T ->
  ∑ mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    wf_predicate mdecl idecl p × wf_branches idecl brs.
Proof.
  intro h. destruct (case_typing_inv h) as (? & ? & mdecl & idecl & hd & _ & _ & hs & hb).
  destruct hs as [? wfp]. destruct hb as [wfb _].
  exact (mdecl; idecl; (hd, (wfp, wfb))).
Qed.

Lemma rename_case_predicate_term f ci mdecl idecl p :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
  rename f (case_predicate_term ci mdecl idecl p) =
  case_predicate_term ci mdecl idecl (rename_predicate f p).
Proof.
  intros hd wfp. rw /case_predicate_term rename_it_mkLambda_or_LetIn.
  rw (rename_case_predicate_context hd wfp).
  rw case_predicate_context_length //.
Qed.

Lemma rename_case_result_type f ci mdecl idecl p indices c :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
  rename f (case_result_type ci mdecl idecl p indices c) =
  case_result_type ci mdecl idecl (rename_predicate f p) (map (rename f) indices) (rename f c).
Proof.
  intros hd wfp. rw /case_result_type rename_mkApps map_app /=.
  rw rename_case_predicate_term //.
Qed.

Lemma rename_case_branch_result f ci mdecl idecl p br k cdecl :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
  wf_branch cdecl br -> closed_constructor_body mdecl cdecl ->
  case_branch_type ci.(ci_ind) mdecl idecl (rename_predicate f p) (rename_branch f br)
    (case_predicate_term ci mdecl idecl (rename_predicate f p)) k cdecl =
  map_pair (rename_context f) (rename (shiftn #|bcontext br| f))
    (case_branch_type ci.(ci_ind) mdecl idecl p br (case_predicate_term ci mdecl idecl p) k cdecl).
Proof.
  intros hd wfp wfb hc.
  rw -{1}(rename_closed_constructor_body mdecl cdecl f hc).
  exact (rename_case_branch_type f ci mdecl idecl p br k cdecl hd wfp wfb).
Qed.

End RenamingFacts.

(** ** Renaming the data of an irrelevant singleton match *)

Section CaseDataRename.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The syntactic facts about the match that the renaming lemmas consume, read
    off its typing derivation. *)
Lemma irrelevant_case_facts {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) :
  wf_predicate d.(ic_mdecl) d.(ic_idecl) p ×
  wf_branch d.(ic_cdecl) d.(ic_branch) ×
  closed_constructor_body d.(ic_mdecl) d.(ic_cdecl) ×
  eq_context_upto_names d.(ic_branch).(bcontext)
    (cstr_branch_context ci.(ci_ind) d.(ic_mdecl) d.(ic_cdecl)) ×
  closedn_ctx #|p.(pparams)| d.(ic_branch).(bcontext).
Proof.
  destruct (case_typing_inv (ic_case_typing d))
    as (indices & ps & mdecl & idecl & hd & hret & hc & hs & hb).
  pose proof (ic_declared d) as hd'.
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) hd) as g.
  pose proof (declared_inductive_to_gen (wfΣ := wfΣ) hd') as g'.
  destruct (declared_inductive_inj g g') as [<- <-].
  pose proof (ic_one_constructor d) as e1. pose proof (ic_one_branch d) as e2.
  assert (hpars : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pparams)).
  { pose proof (type_is_open_term hc) as h. move: h.
    rw on_free_vars_mkApps /= forallb_app. now move/andP=> []. }
  destruct (case_open_facts_typing (wf_local_closed_context (typing_wf_local hc))
              hd hret hs hb hpars) as [_ _ hbrsf _].
  revert hd hret hs hb hd' g g' e1 e2 hbrsf.
  generalize (ic_mdecl d) (ic_idecl d) (ic_cdecl d) (ic_branch d).
  intros mdecl idecl cdecl br hd hret hs hb hd' g g' e1 e2 hbrsf.
  clear d. subst brs.
  destruct hs as [_ wfp]. destruct hb as [wfb bty].
  rw e1 in bty.
  assert (wb : wf_branch cdecl br) by (red in wfb; rw e1 in wfb; now inversion wfb).
  depelim bty. depelim hbrsf.
  destruct p0 as [halpha _].
  move/andP: i => [] hbctx _.
  refine (wfp, (wb, (_, (halpha, _)))).
  - eapply (declared_constructor_closed (c := (ci.(ci_ind), 0))).
    split; [exact hd|]. rw e1. reflexivity.
  - rw closedn_ctx_on_free_vars.
    now rw test_context_k_closed_on_free_vars_ctx in hbctx.
  Unshelve. all: exact wfΣ.
Qed.

Section OneCase.
Context {Γ Δ : context} {f : nat -> nat} (hr : nren (Σ := Σ) Γ Δ f).
Context {ci : case_info} {p : predicate term} {c : term} {brs : list (branch term)}.
Context (d : irrelevant_case_data Σ Γ ci p c brs).

Let cb := case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl).

Lemma ic_branch_len : #|d.(ic_branch).(bcontext)| = #|cb.1|.
Proof.
  destruct (irrelevant_case_facts d) as (_ & wb & _).
  rw /cb /case_branch_result case_branch_type_fst.
  now rw (case_branch_context_length wb).
Qed.

Lemma ic_rename_branch_result :
  case_branch_result ci d.(ic_mdecl) d.(ic_idecl) (rename_predicate f p)
    (rename_branch f d.(ic_branch)) d.(ic_cdecl) =
  map_pair (rename_context f) (rename (shiftn #|cb.1| f)) cb.
Proof.
  destruct (irrelevant_case_facts d) as (wfp & wb & hcl & _).
  rw -ic_branch_len /cb /case_branch_result.
  exact (rename_case_branch_result f ci _ _ p _ 0 _ (ic_declared d) wfp wb hcl).
Qed.

Lemma ic_rename_left :
  case_comparison_left ci d.(ic_mdecl) d.(ic_idecl) (rename_predicate f p)
    (rename_branch f d.(ic_branch)) d.(ic_cdecl) (map (rename f) d.(ic_indices)) (rename f c) =
  rename (shiftn #|cb.1| f)
    (case_comparison_left ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)
       d.(ic_indices) c).
Proof.
  destruct (irrelevant_case_facts d) as (wfp & _).
  rw /case_comparison_left ic_rename_branch_result /= rename_context_length -/cb.
  rw -(rename_case_result_type f ci _ _ p _ c (ic_declared d) wfp).
  set (k := #|_|). set (X := case_result_type _ _ _ _ _ _).
  replace (shiftn k f) with (shiftn (k + 0) f) by now rw Nat.add_0_r.
  rw rename_shiftnk. now rw (rename_ext _ _ (shiftn0 f)).
Qed.

Lemma ic_rename_scrutinee_type :
  rename f (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ d.(ic_indices))) =
  mkApps (tInd ci.(ci_ind) (rename_predicate f p).(puinst))
    ((rename_predicate f p).(pparams) ++ map (rename f) d.(ic_indices)).
Proof. now rw rename_mkApps map_app. Qed.

Definition rename_case_data :
    irrelevant_case_data Σ Δ ci (rename_predicate f p) (rename f c) (map (rename_branch f) brs).
Proof.
  pose proof (fst (irrelevant_case_facts d)) as wfp.
  pose proof (nren_app cb.1 hr (ic_context_wf d)) as hr'.
  unshelve econstructor.
  - exact d.(ic_mdecl).
  - exact d.(ic_idecl).
  - exact d.(ic_cdecl).
  - exact (map (rename f) d.(ic_indices)).
  - exact (rename_branch f d.(ic_branch)).
  - exact d.(ic_sort).
  - exact d.(ic_declared).
  - exact d.(ic_relevance).
  - exact d.(ic_elimination).
  - rw -ic_rename_scrutinee_type. exact (nren_typing hr (ic_scrutinee d)).
  - destruct (ic_irrelevant d) as [s [hs hrel]].
    exists s. split; [|exact hrel].
    rw -ic_rename_scrutinee_type. exact (nren_typing hr hs).
  - exact d.(ic_one_constructor).
  - cbn. move: (ic_one_branch d). generalize (ic_branch d). intros b e. now rw e.
  - cbn. rw -(rename_case_result_type f ci _ _ p _ c (ic_declared d) wfp).
    exact (nren_typing hr (ic_case_typing d)).
  - rw ic_rename_branch_result. exact (fst (fst hr')).
  - rw ic_rename_left ic_rename_branch_result.
    exact (nren_typing hr' (ic_left_typing d)).
  - rw ic_rename_branch_result.
    exact (nren_typing hr' (ic_right_typing d)).
  - cbn. now rw (ic_pindices d).
Defined.

Lemma rename_case_data_context :
  ic_context rename_case_data = Δ ,,, rename_context f cb.1.
Proof. exact (f_equal (fun x => Δ ,,, x.1) ic_rename_branch_result). Qed.

Lemma rename_case_data_left :
  ic_left rename_case_data = rename (shiftn #|cb.1| f) (ic_left d).
Proof. exact ic_rename_left. Qed.

Lemma rename_case_data_right :
  ic_right rename_case_data = rename (shiftn #|cb.1| f) (ic_right d).
Proof. exact (f_equal snd ic_rename_branch_result). Qed.

Lemma rename_case_data_sort : ic_sort rename_case_data = ic_sort d.
Proof. reflexivity. Qed.

Lemma rename_case_data_reduct :
  ic_reduct rename_case_data = rename f (ic_reduct d).
Proof.
  destruct (irrelevant_case_facts d) as (wfp & wb & hcl & halpha & hclb).
  rw /ic_reduct rename_iota_red.
  { rw skipn_0. apply make_projections_case_branch_length. exact halpha. }
  { exact hclb. }
  f_equal. rw map_rev. f_equal.
  rw rename_make_projections_ctx.
  { rw -(All2_length halpha) ic_branch_len //. }
  cbn [rename_case_data ic_mdecl ic_idecl ic_cdecl ic_branch].
  rw ic_rename_branch_result. reflexivity.
Qed.

(** The extension the two tests of the match are normalized in. *)
Lemma rename_case_data_nren :
  nren (Σ := Σ) (ic_context d) (Δ ,,, rename_context f cb.1) (shiftn #|cb.1| f).
Proof. exact (nren_app cb.1 hr (ic_context_wf d)). Qed.

End OneCase.

End CaseDataRename.

(** ** Renaming normalization derivations *)

Definition nj_rename (Δ : context) (f : nat -> nat) (j : normalization_judgment)
    : normalization_judgment :=
  match j with
  | nj_step _ t u => nj_step Δ (rename f t) (rename f u)
  | nj_red _ t u => nj_red Δ (rename f t) (rename f u)
  | nj_red_type _ A A' s => nj_red_type Δ (rename f A) (rename f A') s
  | nj_red_term _ t t' A s => nj_red_term Δ (rename f t) (rename f t') (rename f A) s
  | nj_whne _ t => nj_whne Δ (rename f t)
  | nj_whnf _ t => nj_whnf Δ (rename f t)
  | nj_type _ A nA s => nj_type Δ (rename f A) (rename_nf f nA) s
  | nj_type_whnf _ A nA s => nj_type_whnf Δ (rename f A) (rename_nf f nA) s
  | nj_normal _ t n A nA s =>
      nj_normal Δ (rename f t) (rename_nf f n) (rename f A) (rename_nf f nA) s
  | nj_normal_whnf _ t n A nA s =>
      nj_normal_whnf Δ (rename f t) (rename_nf f n) (rename f A) (rename_nf f nA) s
  | nj_neutral _ t n A s => nj_neutral Δ (rename f t) (rename_nf f n) (rename f A) s
  | nj_spine _ T args n T' =>
      nj_spine Δ (rename f T) (map (rename f) args) (rename_nf f n) (rename f T')
  | nj_context _ Ξ n => nj_context Δ (rename_context f Ξ) (rename_nf_ctx f n)
  | nj_branches _ ci mdecl idecl p k ctors brs n =>
      nj_branches Δ ci mdecl idecl (rename_predicate f p) k ctors
        (map (rename_branch f) brs) (rename_nf f n)
  | nj_mfix _ Ξ defs n =>
      nj_mfix Δ (rename_context f Ξ) (map (map_def (rename f) (rename (shiftn #|Ξ| f))) defs)
        (rename_nf_mfix #|Ξ| f n)
  end.

Section DerivationRename.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Branch judgments carry no typing premise, so the facts that make
    [case_branch_type] commute with the renaming are asked for instead. *)
Definition nj_rename_goal (Δ : context) (f : nat -> nat) (j : normalization_judgment) : Type :=
  match j with
  | nj_branches _ ci mdecl idecl p k ctors brs n =>
      declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
      Forall2 wf_branch ctors brs ->
      (forall i cdecl, nth_error ctors i = Some cdecl -> closed_constructor_body mdecl cdecl) ->
      normal_derivation Σ (nj_rename Δ f j)
  | _ => normal_derivation Σ (nj_rename Δ f j)
  end.

Ltac ren_prelude hr :=
  repeat match goal with
  | H : cumulSpec0 typing _ _ _ _ _ _, T : typing _ _ _ _ |- _ =>
      apply (nren_cumul hr T) in H
  end;
  repeat match goal with H : typing _ _ _ _ |- _ => apply (nren_typing hr) in H end;
  repeat match goal with IH : forall D g, nren _ D g -> _ |- _ =>
    specialize (IH _ _ hr) end;
  cbn [rename map rename_nf nj_rename nj_rename_goal] in *.

Theorem normal_derivation_rename {j} (h : normal_derivation Σ j) :
  forall Δ f, nren (Σ := Σ) (nj_ctx j) Δ f -> nj_rename_goal Δ f j.
Proof.
  induction h; intros D g hr; cbn [nj_ctx nj_rename nj_rename_goal] in *.
  all: try solve [ren_prelude hr; econstructor; eauto].
  1:{ cbn [rename]. rw rename_subst10. econstructor. }
  1:{ cbn [rename]. rw rename_subst10. econstructor. }
  1:{ cbn [rename]. destruct hr as [[wD u] [hi hb]].
      destruct (nth_error Γ i) as [decl|] eqn:hn; cbn in e; [|discriminate].
      destruct (u i decl eq_refl hn) as [decl' [hn' [_ [_ hbody]]]].
      injection e as e. rw e in hbody. cbn in hbody.
      destruct (decl_body decl') as [body'|] eqn:eb; cbn in hbody; [|discriminate].
      injection hbody as hbody.
      replace (rename g (lift0 (S i) body)) with (lift0 (S (g i)) body').
      { apply dn_rel. now rw hn' /= eb. }
      rw !lift0_rename -hbody. rw rename_compose. apply rename_ext. intro x. reflexivity. }
  1:{ cbn [rename]. rw rename_closed.
      { rw closedn_subst_instance. exact (declared_constant_closed_body Σ c decl body wfΣ d e). }
      eapply dn_delta; eassumption. }
  3:{ cbn [rename]. rw !rename_mkApps. cbn [rename].
      eapply dn_cofix_case.
      - pose proof (nren_typing hr t) as t'. rw rename_mkApps in t'. exact t'.
      - exact e.
      - eapply rename_unfold_cofix. exact e0. }
  3:{ cbn [rename]. rw !rename_mkApps. cbn [rename].
      eapply dn_cofix_proj. eapply rename_unfold_cofix. exact e. }
  3:{ cbn [rename]. rw !rename_mkApps. cbn [rename].
      apply dn_proj. rw nth_error_map e. reflexivity. }
  3:{ cbn [rename]. rw !rename_mkApps map_app. cbn [rename map].
      pose proof (nren_typing hr t) as t'.
      destruct i as [s0 [hs hrel]]. pose proof (nren_typing hr hs) as hs'.
      eapply dn_fix.
      - eapply rename_unfold_fix. exact e.
      - rw length_map. exact e0.
      - rw fix_relevance_rename. exact e1.
      - rw -isConstruct_app_rename. exact e2.
      - exact t'.
      - exists s0. exact (hs', hrel). }
  3:{ cbn [rename]. rw !rename_mkApps. cbn [rename].
      eapply dn_fix_arg.
      - eapply rename_unfold_fix. exact e.
      - rw length_map. exact e0.
      - exact (nren_typing hr t).
      - rw fix_relevance_rename. exact e1.
      - exact (IHh _ _ hr). }
  3:{ cbn [rename]. destruct hr as [hr1 [hi hb]]. apply dn_whne_rel.
      apply hb. exact e. }
  3:{ cbn [rename]. apply dn_whne_app.
      - exact (IHh _ _ hr).
      - rw isFixApp_rename. exact e. }
  3:{ rw rename_mkApps. cbn [rename]. apply dn_whne_fix_undef.
      move: e. rw /unfold_fix nth_error_map. destruct nth_error => //. }
  3:{ rw rename_mkApps. cbn [rename]. eapply dn_whne_fix_short.
      - eapply rename_unfold_fix. exact e.
      - rw nth_error_map e0. reflexivity. }
  3:{ rw rename_mkApps. cbn [rename]. eapply dn_whne_fix_stuck.
      - eapply rename_unfold_fix. exact e.
      - rw nth_error_map e0. reflexivity.
      - exact (IHh _ _ hr). }
  3:{ rw rename_mkApps. cbn [rename]. eapply dn_whne_fix_irrel.
      - eapply rename_unfold_fix. exact e.
      - rw nth_error_map e0. reflexivity.
      - rw fix_relevance_rename. exact e1. }
  3:{ cbn [rename].
      pose proof (rename_case_data_nren hr d) as hr'.
      eapply (dn_whne_case_irrel Σ D ci _ _ _ (rename_case_data hr d)).
      - rw rename_case_data_context rename_case_data_left. exact (IHh1 _ _ hr').
      - rw rename_case_data_context rename_case_data_right. exact (IHh2 _ _ hr').
      - rw rename_nf_eqb; [apply shiftn_injective, hr|exact e]. }
  3:{ cbn [rename map]. pose proof (nren_typing hr t) as t'. rw rename_mkApps map_app in t'.
      eapply dn_whne_case_empty; [exact d|exact e|exact t'|exact e0]. }
  3:{ rw rename_mkApps. cbn [rename]. apply dn_whnf_ind. }
  3:{ rw rename_mkApps. cbn [rename]. apply dn_whnf_construct. }
  3:{ rw rename_mkApps. cbn [rename]. apply dn_whnf_cofix. }
  3:{ cbn [rename rename_nf].
      pose proof (nren_snoc (d := vass na A) hr (typing_wf_local (normal_derivation_type_sorting Σ _ h2))) as hr1.
      eapply dn_type_prod; [exact (nren_typing hr t)|exact e|exact (IHh1 _ _ hr)|exact (IHh2 _ _ hr1)]. }
  3:{ rw rename_mkApps. cbn [rename rename_nf]. rw rename_nf_normal_instance.
      specialize (IHh _ _ hr). rw (rename_closed_ind_type _ _ _ _ _ d) in IHh.
      eapply dn_type_ind; [exact d| |exact e|exact IHh].
      pose proof (nren_typing hr t) as t'. rw rename_mkApps in t'. exact t'. }
  3:{ cbn [rename rename_nf].
      pose proof (nren_snoc (d := vass na A) hr (typing_wf_local (normal_derivation_type_sorting Σ _ h3))) as hr1.
      eapply dn_normal_prod; [exact (nren_typing hr t)|exact (IHh1 _ _ hr)|exact e|exact (IHh2 _ _ hr)|exact (IHh3 _ _ hr1)]. }
  3:{ cbn [rename rename_nf].
      pose proof (nren_snoc (d := vass na A) hr (typing_wf_local (normal_derivation_type_sorting Σ _ h2))) as hr1.
      specialize (IHh3 _ _ hr1). cbn [rename] in IHh3.
      rw lift0_rename rename_compose in IHh3.
      replace (rename (fun x : nat => shiftn 1 g (rshiftk 1 x)) f) with (lift0 1 (rename g f)) in IHh3.
      2:{ rw lift0_rename rename_compose. apply rename_ext. intro x. rw /shiftn /rshiftk /=. f_equal.
          replace (Datatypes.S x - 1) with x by lia. reflexivity. }
      replace (shiftn 1 g 0) with 0 in IHh3 by reflexivity.
      eapply dn_normal_fun; [exact (nren_typing hr t)|exact (nren_typing hr t0)|exact e|exact (IHh1 _ _ hr)|exact (IHh2 _ _ hr1)|exact IHh3]. }
  3:{ rw rename_mkApps. cbn [rename rename_nf]. rw rename_nf_normal_instance.
      specialize (IHh2 _ _ hr). rw (rename_closed_ind_type _ _ _ _ _ d) in IHh2.
      pose proof (nren_typing hr t) as t'. rw rename_mkApps in t'.
      eapply dn_normal_ind; [exact d|exact t'|exact (IHh1 _ _ hr)|exact e|exact IHh2]. }
  3:{ rw !rename_mkApps. cbn [rename rename_nf]. rw rename_nf_normal_instance.
      specialize (IHh1 _ _ hr). specialize (IHh2 _ _ hr).
      rw rename_mkApps in IHh1. cbn [rename] in IHh1.
      rw (rename_closed_type_of_constructor _ _ _ _ _ _ d) in IHh2.
      pose proof (nren_typing hr t) as t'. rw !rename_mkApps in t'.
      eapply dn_normal_construct; [exact d|exact e|exact t'|exact IHh1|exact IHh2|exact (IHh3 _ _ hr)|].
      rw rename_nf_eqb; [exact (fst (snd hr))|exact e0]. }
  3:{ rw !rename_mkApps. cbn [rename rename_nf]. rw rename_nf_normal_instance.
      specialize (IHh1 _ _ hr). specialize (IHh2 _ _ hr).
      rw rename_mkApps in IHh1. cbn [rename] in IHh1.
      rw (rename_closed_type_of_constructor _ _ _ _ _ _ (proj1 d)) rename_mkApps map_app map_mapi in IHh2.
      cbn [rename] in IHh2.
      pose proof (nren_typing hr t0) as t'. rw !rename_mkApps in t'.
      eapply dn_normal_record; [exact d|exact t'|exact IHh1|].
      exact IHh2. }
  3:{ rw !rename_mkApps rename_nf_cofix (nf_len_mfix h2). cbn [rename].
      specialize (IHh1 _ _ hr). specialize (IHh2 _ _ hr). specialize (IHh3 _ _ hr).
      rw rename_mkApps in IHh1. cbn [rename] in IHh1.
      rw fix_context_length -rename_fix_context in IHh2.
      pose proof (nren_typing hr t) as t'. rw !rename_mkApps in t'. cbn [rename] in t'.
      eapply dn_normal_cofix; [|exact d|exact e0|exact t'|exact IHh1|exact IHh2| |exact (IHh4 _ _ hr)|].
      - rw nth_error_map e. reflexivity.
      - exact IHh3.
      - rw rename_nf_eqb; [exact (fst (snd hr))|exact e1]. }
  3:{ eapply dn_normal_neutral; [exact (nren_typing hr t0)|exact (IHh1 _ _ hr)| | |exact (IHh2 _ _ hr)|exact (IHh3 _ _ hr)|
        rw rename_nf_eqb; [exact (fst (snd hr))|exact e0]].
      - destruct A; cbn; auto.
      - intros i u args mdecl idecl eA hd.
        destruct (decompose_app A) as [hdA argsA] eqn:da.
        pose proof (decompose_app_rename (r := g) da) as da'.
        rw eA decompose_app_mkApps // in da'. injection da' as eh _.
        destruct hdA; try discriminate. cbn in eh. injection eh as <- <-.
        apply decompose_app_inv in da. exact (e _ _ _ _ _ da hd). }
  3:{ cbn [rename map rename_nf].
      pose proof (nren_snoc (d := vass na A) hr (typing_wf_local (normal_derivation_type_sorting Σ _ h2))) as hr1.
      specialize (IHh3 _ _ hr). rw rename_subst10 in IHh3.
      eapply dn_spine_cons; [exact (IHh1 _ _ hr)|exact (IHh2 _ _ hr1)|exact IHh3]. }
  3:{ cbn [rename]. specialize (IHh _ _ hr). rw rename_subst10 in IHh.
      eapply dn_spine_let. exact IHh. }
  3:{ cbn [rename rename_nf].
      pose proof hr as [[wD u] [hi hb]].
      destruct (u i decl eq_refl e) as [decl' [hn' [_ [hty _]]]].
      assert (eq : rename g (lift0 (S i) (decl_type decl)) = lift0 (S (g i)) (decl_type decl')).
      { rw !lift0_rename rename_compose -hty. apply rename_ext. intro x. reflexivity. }
      rw eq. eapply dn_neutral_rel; [exact hn'|exact (IHh _ _ hr)|].
      rw -eq. exact (nren_typing hr t). }
  3:{ cbn [rename rename_nf]. rw rename_nf_normal_instance.
      assert (ec : rename g (cst_type decl)@[u] = (cst_type decl)@[u]).
      { apply rename_closed. rw closedn_subst_instance.
        exact (declared_constant_closed_type d). }
      pose proof (nren_typing hr t) as t'. cbn [rename] in t'. rw ec in t'.
      pose proof (nren_typing hr t0) as t0'. rw ec in t0'.
      rw ec. eapply dn_neutral_const; [exact d|exact t'|exact (IHh _ _ hr)|exact t0']. }
  3:{ cbn [rename rename_nf].
      pose proof (nren_snoc (d := vass na A) hr (typing_wf_local (normal_derivation_type_sorting Σ _ h4))) as hr1.
      specialize (IHh1 _ _ hr). specialize (IHh2 _ _ hr). cbn [rename] in IHh1, IHh2.
      rw rename_subst10.
      eapply dn_neutral_app; [exact IHh1|rw isFixApp_rename; exact e|exact IHh2|exact (IHh3 _ _ hr)|exact (IHh4 _ _ hr1)|exact (IHh5 _ _ hr)]. }
  3:{ cbn [rename rename_nf].
      specialize (IHh2 _ _ hr). specialize (IHh3 _ _ hr). specialize (IHh4 _ _ hr).
      rw rename_mkApps in IHh2, IHh4. cbn [rename] in IHh2, IHh4.
      rw (rename_proj_type _ _ _ _ _ _ _ _ _ d e) in IHh3 |- *.
      eapply dn_neutral_proj; [exact d|rw length_map; exact e|exact (IHh1 _ _ hr)|exact IHh2| |exact IHh4].
      exact IHh3. }
  3:{ destruct (case_typing_wf t) as (mdecl' & idecl' & hd' & wfp & wfb).
      destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd') (declared_inductive_to_gen (wfΣ := wfΣ) d)) as [<- <-].
      assert (hcl : forall i cdecl, nth_error (ind_ctors idecl) i = Some cdecl -> closed_constructor_body mdecl cdecl).
      { intros i cdecl hn. exact (declared_constructor_closed (c := (ci.(ci_ind), i)) (conj d hn)). }
      pose proof (nren_app _ hr (typing_wf_local (normal_derivation_type_sorting Σ _ h4))) as hr4.
      specialize (IHh2 _ _ hr). specialize (IHh3 _ _ hr). specialize (IHh4 _ _ hr4).
      specialize (IHh5 _ _ hr d wfp wfb hcl). specialize (IHh6 _ _ hr).
      specialize (IHh7 _ _ hr). specialize (IHh8 _ _ hr).
      rw (rename_closed_ind_type _ _ _ _ _ d) in IHh2. rw map_app in IHh2.
      rw (rename_case_predicate_context d wfp) in IHh3, IHh4.
      rw (case_predicate_context_length (ci := ci) wfp) in IHh4.
      rw rename_mkApps map_app in IHh6. cbn [rename] in IHh6.
      rw rename_nf_case (nf_len_context h3) (case_predicate_context_length (ci := ci) wfp).
      cbn [rename rename_nf]. rw rename_nf_normal_instance.
      rw (rename_case_result_type _ _ _ _ _ _ _ d wfp).
      pose proof (nren_typing hr t) as t'. rw (rename_case_result_type _ _ _ _ _ _ _ d wfp) in t'.
      refine (dn_neutral_case Σ D ci (rename_predicate g p) (rename g c) _ mdecl idecl ps si sE
        _ _ _ _ _ _ (rename g Tc) _ (rename g T) d t' e _ _ _ _ _ _ _ _ _).
      - exact (IHh1 _ _ hr).
      - exact IHh2.
      - exact IHh3.
      - exact IHh4.
      - exact IHh5.
      - exact IHh6.
      - exact IHh7.
      - exact IHh8.
      - rw rename_nf_eqb; [exact (fst (snd hr))|exact e0]. }
  3:{ destruct (irrelevant_case_facts d) as (wfp & wb & hcl & halpha & hclb).
      assert (edepth : nf_tests_depth nbs = #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1|).
      { inversion h6; subst. cbn. exact (nf_len_context X). }
      pose proof (rename_case_data_nren hr d) as hr'.
      pose proof (nren_app _ hr (typing_wf_local (normal_derivation_type_sorting Σ _ h5))) as hr5.
      specialize (IHh3 _ _ hr). specialize (IHh4 _ _ hr). specialize (IHh5 _ _ hr5). specialize (IHh7 _ _ hr).
      specialize (IHh6 _ _ hr (ic_declared d) wfp (Forall2_cons _ _ wb (Forall2_nil _))).
      forward IHh6. { intros [|[|i]] cdecl hn; cbn in hn; try discriminate. injection hn as <-. exact hcl. }
      rw (rename_closed_ind_type _ _ _ _ _ (ic_declared d)) in IHh3. rw map_app in IHh3.
      rw (rename_case_predicate_context (ic_declared d) wfp) in IHh4, IHh5.
      rw (case_predicate_context_length (ci := ci) wfp) in IHh5.
      rw rename_mkApps map_app in IHh7. cbn [rename map] in IHh7, IHh6.
      rw rename_nf_case (nf_len_context h4) (case_predicate_context_length (ci := ci) wfp) edepth.
      cbn [rename rename_nf]. rw rename_nf_normal_instance.
      rw (rename_case_result_type _ _ _ _ _ _ _ (ic_declared d) wfp).
      refine (dn_neutral_case_irrel Σ D ci (rename_predicate g p) (rename g c) _ (rename_case_data hr d) _ _ _ _ _ _ _ _ ps (rename g T) _ _ _ _ _ _ _ _).
      - rw rename_case_data_context rename_case_data_left. exact (IHh1 _ _ hr').
      - rw rename_case_data_context rename_case_data_right. exact (IHh2 _ _ hr').
      - rw rename_nf_eqb; [apply shiftn_injective, hr|exact e].
      - exact IHh3.
      - exact IHh4.
      - exact IHh5.
      - exact IHh6.
      - exact IHh7. }
  3:{ destruct (case_typing_wf t) as (mdecl' & idecl' & hd' & wfp & wfb).
      destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd') (declared_inductive_to_gen (wfΣ := wfΣ) d)) as [<- <-].
      pose proof (nren_app _ hr (typing_wf_local (normal_derivation_type_sorting Σ _ h3))) as hr3.
      specialize (IHh1 _ _ hr). specialize (IHh2 _ _ hr). specialize (IHh3 _ _ hr3). specialize (IHh4 _ _ hr).
      rw (rename_closed_ind_type _ _ _ _ _ d) in IHh1. rw map_app in IHh1.
      rw (rename_case_predicate_context d wfp) in IHh2, IHh3.
      rw (case_predicate_context_length (ci := ci) wfp) in IHh3.
      rw rename_mkApps map_app in IHh4. cbn [rename] in IHh4.
      rw rename_nf_case (nf_len_context h2) (case_predicate_context_length (ci := ci) wfp).
      cbn [rename rename_nf map]. rw rename_nf_normal_instance.
      rw (rename_case_result_type _ _ _ _ _ _ _ d wfp).
      pose proof (nren_typing hr t) as t'. rw (rename_case_result_type _ _ _ _ _ _ _ d wfp) in t'.
      refine (dn_neutral_case_empty Σ D ci (rename_predicate g p) (rename g c) mdecl idecl ps _ _ _ _ _ (rename g T) d e t' e0 _ _ _ _).
      - exact IHh1.
      - exact IHh2.
      - exact IHh3.
      - exact IHh4. }
  3:{ rw !rename_mkApps rename_nf_fix (nf_len_mfix h2). cbn [rename].
      specialize (IHh1 _ _ hr). specialize (IHh2 _ _ hr). specialize (IHh3 _ _ hr).
      rw rename_mkApps in IHh1. cbn [rename] in IHh1.
      rw fix_context_length -rename_fix_context in IHh2.
      pose proof (nren_typing hr t) as t'. rw !rename_mkApps in t'. cbn [rename] in t'.
      eapply dn_neutral_fix; [|exact t'|exact (nren_typing hr t0)|exact IHh1|exact IHh2|].
      - rw nth_error_map e. reflexivity.
      - exact IHh3. }
  3:{ rw rename_context_snoc0 rename_nf_ctx_cons (nf_len_context h1). cbn [rename_nf_decl].
      pose proof (nren_app Δ hr (typing_wf_local (normal_derivation_type_sorting Σ _ h2))) as hr2.
      eapply dn_context_assum; [exact (IHh1 _ _ hr)|exact (IHh2 _ _ hr2)]. }
  3:{ rw rename_context_snoc0 rename_nf_ctx_cons (nf_len_context h1). cbn [rename_nf_decl].
      pose proof (nren_app Δ hr (typing_wf_local (normal_derivation_type_sorting Σ _ h2))) as hr2.
      eapply dn_context_def; [exact (IHh1 _ _ hr)|exact (IHh2 _ _ hr2)|exact (IHh3 _ _ hr2)]. }
  3:{ intros hd wfp wfb hcl.
      assert (H : wf_branch cdecl br) by now inversion wfb.
      assert (wfb' : Forall2 wf_branch ctors brs) by now inversion wfb.
      assert (hc0 : closed_constructor_body mdecl cdecl) by exact (hcl 0 cdecl eq_refl).
      specialize (IHh4 _ _ hr hd wfp wfb' (fun i c0 hn => hcl (S i) c0 hn)).
      pose proof (rename_case_branch_result g ci mdecl idecl p br k cdecl hd wfp H hc0) as ecb.
      fold cbty in ecb.
      assert (elen : #|bcontext br| = #|cbty.1|).
      { rw /cbty case_branch_type_fst. now rw (case_branch_context_length H). }
      pose proof (nren_app cbty.1 hr (typing_wf_local (normal_derivation_type_sorting Σ _ h2))) as hr2.
      specialize (IHh1 _ _ hr). specialize (IHh2 _ _ hr2). specialize (IHh3 _ _ hr2).
      cbn [map rename_nf]. rw (nf_len_context h1).
      rw elen in ecb.
      refine (dn_branches_cons Σ D ci mdecl idecl (rename_predicate g p) k cdecl ctors (rename_branch g br) (map (rename_branch g) brs) s (rename_nf_ctx g nctx) _ _ _ _ _ _ IHh4); cbn zeta; rw ecb /=.
      - exact IHh1.
      - exact IHh2.
      - rw elen. exact IHh3. }
  3:{ cbn [map]. rw rename_nf_mfix_cons. cbn [rename_nf_def].
      pose proof (nren_app Ξ hr (typing_wf_local (normal_derivation_type_sorting Σ _ (normal_derivation_boundary Σ _ h2)))) as hr2.
      specialize (IHh2 _ _ hr2).
      replace (rename (shiftn #|Ξ| g) (lift0 #|Ξ| (dtype d))) with (lift0 #|rename_context g Ξ| (rename g (dtype d))) in IHh2.
      2:{ rw rename_context_length.
          replace (shiftn #|Ξ| g) with (shiftn (#|Ξ| + 0) g) by now rw Nat.add_0_r.
          rw rename_shiftnk. now rw (rename_ext _ _ (shiftn0 g)). }
      exact (dn_mfix_cons Σ D (rename_context g Ξ) (map_def (rename g) (rename (shiftn #|Ξ| g)) d) _ s _ _ _ _ (IHh1 _ _ hr) IHh2 (IHh3 _ _ hr)). }
  2:{ cbn [rename]. rw -(rename_case_data_reduct hr d).
      pose proof (rename_case_data_nren hr d) as hr'.
      eapply (dn_iota_irrel Σ D ci _ _ _ (rename_case_data hr d)).
      - rw rename_case_data_context rename_case_data_left. exact (IHh1 _ _ hr').
      - rw rename_case_data_context rename_case_data_right. exact (IHh2 _ _ hr').
      - rw rename_nf_eqb; [apply shiftn_injective, hr|exact e]. }
  (* dn_iota *)
  1:{ destruct (case_typing_inv t0) as (indices' & ps & mdecl & idecl & hd & hret & hc & hs & hb).
      assert (hpars : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pparams)).
      { pose proof (type_is_open_term hc) as h. move: h.
        rw on_free_vars_mkApps /= forallb_app. now move/andP=> []. }
      destruct (case_open_facts_typing (wf_local_closed_context (typing_wf_local hc))
                  hd hret hs hb hpars) as [_ _ hbrsf _].
      pose proof (nth_error_all e0 hbrsf) as hbr. cbn in hbr.
      move/andP: hbr => [] hbctx _.
      assert (hclb : closedn_ctx #|p.(pparams)| br.(bcontext)).
      { rw closedn_ctx_on_free_vars. now rw test_context_k_closed_on_free_vars_ctx in hbctx. }
      assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext)).
      { rw length_skipn e1. lia. }
      rw (rename_iota_red g p ci.(ci_npar) args br hskip hclb).
      cbn [rename]. rw rename_mkApps. cbn [rename].
      pose proof (nren_typing hr t) as t'. rw !rename_mkApps map_app in t'. cbn [rename] in t'.
      pose proof (nren_typing hr t0) as t0'. cbn [rename] in t0'. rw rename_mkApps in t0'. cbn [rename] in t0'.
      eapply dn_iota; [exact t'|exact t0'|exact e| |].
      - rw nth_error_map e0. reflexivity.
      - cbn. rw length_map e1. reflexivity. }
Qed.

End DerivationRename.

(** ** Weakening, as a renaming *)

Section Weakening.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma nren_weaken {Γ Ξ} : wf_local Σ (Γ ,,, Ξ) ->
  nren (Σ := Σ) Γ (Γ ,,, Ξ) (lift_renaming #|Ξ| 0).
Proof.
  intro wf. split; [split; [exact wf|]|split].
  - pose proof (u := PCUICWeakeningConv.weakening_renaming_P xpredT Γ [] Ξ).
    cbn in u. exact u.
  - intros i j. rw /lift_renaming /=. lia.
  - intros i h. rw /lift_renaming /=.
    rw nth_error_app_ge; [lia|].
    replace (#|Ξ| + i - #|Ξ|) with i by lia. exact h.
Qed.

Lemma deep_type_lift {Γ Ξ A nA s} : wf_local Σ (Γ ,,, Ξ) ->
  deep_type Σ Γ A nA s ->
  deep_type Σ (Γ ,,, Ξ) (lift0 #|Ξ| A) (rename_nf (lift_renaming #|Ξ| 0) nA) s.
Proof.
  intros wf h. rw lift_rename.
  exact (normal_derivation_rename h _ _ (nren_weaken wf)).
Qed.

Lemma whred_lift {Γ Ξ t u} : wf_local Σ (Γ ,,, Ξ) ->
  whred Σ Γ t u -> whred Σ (Γ ,,, Ξ) (lift0 #|Ξ| t) (lift0 #|Ξ| u).
Proof.
  intros wf h. rw !lift_rename.
  exact (normal_derivation_rename h _ _ (nren_weaken wf)).
Qed.

Lemma lift_renaming_injective n : injective (lift_renaming n 0).
Proof. intros i j. rw /lift_renaming /=. lia. Qed.

End Weakening.
