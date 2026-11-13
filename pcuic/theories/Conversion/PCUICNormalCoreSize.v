(* Distributed under the terms of the MIT license. *)
(** Lift-insensitive normal-form sizes used by comparison termination. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEraseAnnotations PCUICTyping
 PCUICGuardSpecification PCUICCumulativitySpec PCUICConversionChain PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate
 PCUICNormalComplete PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonSteps PCUICNormalComparisonInduction.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
(** Comparison weight, ignoring lifts and lambda annotations. The untyped
    lambda and eta comparisons descend into bodies, rather than comparing the
    stored domain and codomain annotations. Giving [nfLambda] the same weight
    as its [nfElFam] encoding preserves the argument bound at movable arity
    entries. Products and the other compared annotation fields still count.
    Positivity uses its separate full-annotation [nested_positive_size]. *)
Fixpoint nf_core_size (n : normal_form) : nat :=
  match n with
  | nfProof a => S (nf_core_size a)
  | nfProd _ _ _ a b => S (nf_core_size a + nf_core_size b)
  | nfLambda _ _ _ _ _ t => S (nf_core_size t)
  | nfConst _ u => S (nf_core_size u)
  | nfInd _ u a | nfIndV _ _ u a => S (nf_core_size u + nf_core_size a)
  | nfConstruct _ _ u a => S (nf_core_size u + nf_core_size a)
  | nfPrimArray u a d v => S (nf_core_size u + nf_core_size a + nf_core_size d + nf_core_size v)
  | nfApp _ _ _ g a b t => S (nf_core_size g + nf_core_size a + nf_core_size b + nf_core_size t)
  | nfCase _ _ _ _ u a ctx p bs c ts =>
      S (nf_core_size u + nf_core_size a + nf_core_size ctx + nf_core_size p + nf_core_size bs
         + nf_core_size c + nf_core_size ts)
  | nfProj _ u pars _ c => S (nf_core_size u + nf_core_size pars + nf_core_size c)
  | nfFix _ ds a | nfCoFix _ ds a => S (nf_core_size ds + nf_core_size a)
  | nfMfix _ _ _ t b => S (nf_core_size t + nf_core_size b)
  | nfBranch ctx t b => S (nf_core_size ctx + nf_core_size t + nf_core_size b)
  | nfAssum _ _ t => S (nf_core_size t)
  | nfDef _ _ t b => S (nf_core_size t + nf_core_size b)
  | nfArg _ _ _ a b t => S (nf_core_size a + nf_core_size b + nf_core_size t)
  | nfCons a b => S (nf_core_size a + nf_core_size b)
  | nfUp _ _ a => nf_core_size a
  | nfEl _ a | nfElFam _ a => S (nf_core_size a)
  | _ => 1
  end.

(** Encoding movable arguments never decreases their comparison weight. *)
Lemma nf_core_size_el_arg_le u ty n :
  nf_core_size n <= nf_core_size (el_arg u ty n).
Proof.
  unfold el_arg. destruct (up_core ty); try reflexivity.
  - cbn [nf_core_size]; lia.
  - destruct (up_core t1); try reflexivity.
    destruct (up_core t2); try reflexivity.
    destruct n; cbn [nf_core_size]; lia.
Qed.

Lemma nf_core_size_el_args_le u tel n :
  nf_core_size n <= nf_core_size (el_args u tel n).
Proof.
  induction tel as [|d tel ih] in n |- *; [reflexivity|].
  destruct n; try reflexivity.
  cbn [el_args nf_core_size].
  pose proof (nf_core_size_el_arg_le u d.(decl_type) n1).
  pose proof (ih n2). lia.
Qed.

Example nf_core_size_movable_arguments_lt i s inst args :
  nf_core_size args < nf_core_size (nfIndV i s inst args).
Proof. cbn [nf_core_size]; lia. Qed.

Example nf_core_size_el_child_lt s code :
  nf_core_size code < nf_core_size (nfEl s code).
Proof. cbn [nf_core_size]; lia. Qed.

Example nf_core_size_el_family_child_lt s body :
  nf_core_size body < nf_core_size (nfElFam s body).
Proof. cbn [nf_core_size]; lia. Qed.

Example nf_core_size_lambda_annotations r sa sb a b a' b' body :
  nf_core_size (nfLambda r sa sb a b body) =
  nf_core_size (nfLambda r sa sb a' b' body).
Proof. reflexivity. Qed.

Definition core_respecting (eqf : normal_form -> normal_form -> bool) (bound : nat) :=
  forall z w, nf_size z <= bound -> eqf z w = true -> nf_core_size z = nf_core_size w.

Ltac split_true :=
  repeat match goal with
  | h : (_ && _) = true |- _ => apply andb_and in h as [? ?]
  | h : is_true (_ && _) |- _ => apply andb_and in h as [? ?]
  end.

Lemma el_gen_core eqf phi bound x :
  nf_size x <= bound -> core_respecting eqf bound ->
  forall sx sy y, el_gen eqf phi sx x sy y = true -> nf_core_size x = nf_core_size y.
Proof.
  intros small hyp. induction x; intros sx sy y e.
  all: try (cbn [el_gen] in e; cbn [nf_core_size];
            eapply IHx; [cbn [nf_size] in small; lia|exact e]).
  all: cbn [el_gen] in e; induction y in sy, e |- *; cbn -[normal_sort_eqb] in e;
    try discriminate; split_true; unfold is_true in *.
  all: try (cbn [nf_core_size]; now eapply IHy).
  all: try (eapply hyp; [exact small|eassumption]).
  all: try (cbn [nf_core_size]; reflexivity).
  all: cbn [nf_size] in small; cbn [nf_core_size].
  all: match goal with
  | h1 : el_gen _ _ _ ?x1 _ ?a = true, h2 : el_gen _ _ _ ?x2 _ ?b = true |- _ =>
      rw (IHx1 ltac:(lia) _ _ _ h1) (IHx2 ltac:(lia) _ _ _ h2); reflexivity
  | respect : core_respecting ?eq ?bound,
    h1 : ?eq ?a ?a' = true, h2 : ?eq ?b ?b' = true |- _ =>
      rw (respect a a' ltac:(lia) h1) (respect b b' ltac:(lia) h2); reflexivity
  end.
Qed.

Lemma list_el_gen_core eqf phi bound x :
  nf_size x <= bound -> core_respecting eqf bound ->
  forall sx sy y, list_el_gen eqf phi sx x sy y = true -> nf_core_size x = nf_core_size y.
Proof.
  intros small hyp. induction x; intros sx sy y e; destruct y; cbn in e;
    try (eapply hyp; [exact small|exact e]).
  split_true. cbn [nf_size] in small. cbn [nf_core_size].
  match goal with
  | h1 : is_true (el_gen eqf phi _ x1 _ _), h2 : is_true (list_el_gen eqf phi _ x2 _ _) |- _ =>
      rw (el_gen_core _ _ bound x1 ltac:(lia) hyp _ _ _ h1) (IHx2 ltac:(lia) _ _ _ h2); reflexivity
  end.
Qed.

Lemma branches_el_gen_core eqf phi bound x :
  nf_size x <= bound -> core_respecting eqf bound ->
  forall sx sy y, branches_el_gen eqf phi sx x sy y = true -> nf_core_size x = nf_core_size y.
Proof.
  intros small hyp. induction x; intros sx sy y e; destruct y;
    try (cbn in e; eapply hyp; [exact small|exact e]).
  rw branches_el_gen_cons in e. split_true. cbn [nf_size] in small. cbn [nf_core_size].
  match goal with
  | h2 : is_true (branches_el_gen eqf phi _ x2 _ _) |- _ => rw (IHx2 ltac:(lia) _ _ _ h2)
  end.
  f_equal. f_equal.
  match goal with h : is_true (branch_el_gen _ _ _ _ _ _) |- _ => rename h into eh end.
  destruct x1, y1; cbn in eh; try (eapply hyp; [lia|exact eh]).
  split_true. cbn [nf_size] in small. cbn [nf_core_size].
  match goal with
  | h1 : is_true (eqf ?c _), h2 : is_true (el_gen eqf phi _ ?a _ _), h3 : is_true (eqf ?t _) |- _ =>
      rw (hyp c _ ltac:(lia) h1) (el_gen_core _ _ bound a ltac:(lia) hyp _ _ _ h2) (hyp t _ ltac:(lia) h3); reflexivity
  | |- ?g => idtac "GOAL" g; match goal with h : ?T |- _ => idtac h ":" T; fail end
  end.
Qed.

Lemma normal_form_eqb_core phi k : forall n m,
  nf_size n <= k -> normal_form_eqb phi n m = true -> nf_core_size n = nf_core_size m.
Proof.
  induction k as [|k ih]; intros n m small e; [destruct n; cbn in small; lia|].
  assert (hyp : core_respecting (normal_form_eqb phi) k) by (intros z w hz; now apply ih).
  destruct n, m; cbn [normal_form_eqb] in e; try discriminate; try reflexivity.
  all: split_true; unfold is_true in *; cbn [nf_size] in small; cbn [nf_core_size].
  all: repeat match goal with
    | h : is_true (normal_form_eqb ?p ?a ?b) |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b) by (apply (ih a b); [lia|exact h]); clear h
    | h : normal_form_eqb ?p ?a ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b) by (apply (ih a b); [lia|exact h]); clear h
    | h : el_gen _ ?p _ ?a _ ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b)
          by (exact (el_gen_core _ p k a ltac:(lia) hyp _ _ _ h)); clear h
    | h : list_el_gen _ ?p _ ?a _ ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b)
          by (exact (list_el_gen_core _ p k a ltac:(lia) hyp _ _ _ h)); clear h
    | h : branches_el_gen _ ?p _ ?a _ ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nf_core_size a = nf_core_size b)
          by (exact (branches_el_gen_core _ p k a ltac:(lia) hyp _ _ _ h)); clear h
    end; lia.
Qed.

Lemma nested_nf_eqb_core_size phi n m :
  normal_form_eqb phi n m = true -> nf_core_size n = nf_core_size m.
Proof. apply (normal_form_eqb_core phi (nf_size n)); lia. Qed.


Module C:=TypingCertificates.
Local Open Scope type_scope.
(** Types related by a chain have normal forms equal up to lifts, so their
    lift free sizes agree. *)
Lemma nested_chain_core_size {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ)(hNorm:C.DeepNormalizationIn Σ)
 (hCompare:DeclarativeComparisonInjectivity Σ) Γ A B n m s s'
 (hA:C.deep_type Σ Γ A n s)(hB:C.deep_type Σ Γ B m s')(ch:Chain Σ Γ A B) :
 nf_core_size n = nf_core_size m.
Proof.
 destruct(joint_comparison_induction wfΣ hNorm hInj hCompare (S (nf_size n))) as [types [terms _]].
 pose proof(el_comparison_below_of_type wfΣ hNorm hInj _ types terms n ltac:(lia) Γ Γ A B m s s'
   (normal_ctx_bridge_refl (typing_wf_local (C.deep_type_has_type Σ _ _ _ _ hA))) hA hB ch) as e.
 exact(el_gen_core (normal_form_eqb Σ) Σ (nf_size n) n ltac:(lia)
   (fun z w small e => normal_form_eqb_core Σ (nf_size n) z w small e) s s' m e).
Qed.

(** Removing root lifts preserves typability, with the inner assigned type. *)
Lemma strip_up_typed {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} {Γ t T} :
 typing Σ Γ t T -> ∑ T', typing Σ Γ (strip_up t) T'.
Proof.
 induction t in T |- *; intro h; cbn [strip_up]; try (now exists T).
 destruct (PCUICConversionBoundary.inversion_tUp h) as [code _]. exact (IHt _ code).
Qed.
