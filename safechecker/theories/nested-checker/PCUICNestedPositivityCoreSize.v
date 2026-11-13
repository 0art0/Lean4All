(* Distributed under the terms of the MIT license. *)

(** * PCUICNestedPositivityCoreSize *)

(** Positivity traverses lambda annotations as well as bodies. Its private
    rank therefore counts those annotations, unlike the conversion checker’s
    comparison weight. Lifts have no weight. Movable nodes count their stored
    encoded arguments; relating those encodings to original typed arguments
    requires a separate telescope argument, not untyped monotonicity. *)

From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEraseAnnotations PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICWfUniverses.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate PCUICNormalComplete PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonSteps PCUICNormalComparisonInduction.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Fixpoint nested_positive_size (n : normal_form) : nat :=
  match n with
  | nfProof a => S (nested_positive_size a)
  | nfProd _ _ _ a b => S (nested_positive_size a + nested_positive_size b)
  | nfLambda _ _ _ a b t => S (nested_positive_size a + nested_positive_size b + nested_positive_size t)
  | nfConst _ u => S (nested_positive_size u)
  | nfInd _ u a | nfIndV _ _ u a => S (nested_positive_size u + nested_positive_size a)
  | nfConstruct _ _ u a => S (nested_positive_size u + nested_positive_size a)
  | nfPrimArray u a d v => S (nested_positive_size u + nested_positive_size a + nested_positive_size d + nested_positive_size v)
  | nfApp _ _ _ g a b t => S (nested_positive_size g + nested_positive_size a + nested_positive_size b + nested_positive_size t)
  | nfCase _ _ _ _ u a ctx p bs c ts =>
      S (nested_positive_size u + nested_positive_size a + nested_positive_size ctx + nested_positive_size p + nested_positive_size bs
         + nested_positive_size c + nested_positive_size ts)
  | nfProj _ u pars _ c => S (nested_positive_size u + nested_positive_size pars + nested_positive_size c)
  | nfFix _ ds a | nfCoFix _ ds a => S (nested_positive_size ds + nested_positive_size a)
  | nfMfix _ _ _ t b => S (nested_positive_size t + nested_positive_size b)
  | nfBranch ctx t b => S (nested_positive_size ctx + nested_positive_size t + nested_positive_size b)
  | nfAssum _ _ t => S (nested_positive_size t)
  | nfDef _ _ t b => S (nested_positive_size t + nested_positive_size b)
  | nfArg _ _ _ a b t => S (nested_positive_size a + nested_positive_size b + nested_positive_size t)
  | nfCons a b => S (nested_positive_size a + nested_positive_size b)
  | nfUp _ _ a => nested_positive_size a
  | nfEl _ a | nfElFam _ a => S (nested_positive_size a)
  | _ => 1
  end.


Example nested_positive_lambda_domain_lt r sa sb a b body :
  nested_positive_size a <
  nested_positive_size (nfLambda r sa sb a b body).
Proof. cbn [nested_positive_size]; lia. Qed.

Example nested_positive_lambda_body_lt r sa sb a b body :
  nested_positive_size body <
  nested_positive_size (nfLambda r sa sb a b body).
Proof. cbn [nested_positive_size]; lia. Qed.

Definition positive_core_respecting (eqf : normal_form -> normal_form -> bool) (bound : nat) :=
  forall z w, nf_size z <= bound -> eqf z w = true -> nested_positive_size z = nested_positive_size w.

Ltac positive_split_true :=
  repeat match goal with
  | h : (_ && _) = true |- _ => apply andb_and in h as [? ?]
  | h : is_true (_ && _) |- _ => apply andb_and in h as [? ?]
  end.

Lemma nested_positive_el_gen_core eqf phi bound x :
  nf_size x <= bound -> positive_core_respecting eqf bound ->
  forall sx sy y, el_gen eqf phi sx x sy y = true -> nested_positive_size x = nested_positive_size y.
Proof.
  intros small hyp. induction x; intros sx sy y e.
  all: try (cbn [el_gen] in e; cbn [nested_positive_size];
            eapply IHx; [cbn [nf_size] in small; lia|exact e]).
  all: cbn [el_gen] in e; induction y in sy, e |- *; cbn -[normal_sort_eqb] in e;
    try discriminate; positive_split_true; unfold is_true in *.
  all: try (cbn [nested_positive_size]; now eapply IHy).
  all: try (eapply hyp; [exact small|eassumption]).
  all: try (cbn [nested_positive_size]; reflexivity).
  all: cbn [nf_size] in small; cbn [nested_positive_size].
  all: match goal with
  | h1 : el_gen _ _ _ ?x1 _ ?a = true, h2 : el_gen _ _ _ ?x2 _ ?b = true |- _ =>
      rw (IHx1 ltac:(lia) _ _ _ h1) (IHx2 ltac:(lia) _ _ _ h2); reflexivity
  | respect : positive_core_respecting ?eq ?bound,
    h1 : ?eq ?a ?a' = true, h2 : ?eq ?b ?b' = true |- _ =>
      rw (respect a a' ltac:(lia) h1) (respect b b' ltac:(lia) h2); reflexivity
  end.
Qed.

Lemma nested_positive_list_el_gen_core eqf phi bound x :
  nf_size x <= bound -> positive_core_respecting eqf bound ->
  forall sx sy y, list_el_gen eqf phi sx x sy y = true -> nested_positive_size x = nested_positive_size y.
Proof.
  intros small hyp. induction x; intros sx sy y e; destruct y; cbn in e;
    try (eapply hyp; [exact small|exact e]).
  positive_split_true. cbn [nf_size] in small. cbn [nested_positive_size].
  match goal with
  | h1 : is_true (el_gen eqf phi _ x1 _ _), h2 : is_true (list_el_gen eqf phi _ x2 _ _) |- _ =>
      rw (nested_positive_el_gen_core _ _ bound x1 ltac:(lia) hyp _ _ _ h1) (IHx2 ltac:(lia) _ _ _ h2); reflexivity
  end.
Qed.

Lemma nested_positive_branches_el_gen_core eqf phi bound x :
  nf_size x <= bound -> positive_core_respecting eqf bound ->
  forall sx sy y, branches_el_gen eqf phi sx x sy y = true -> nested_positive_size x = nested_positive_size y.
Proof.
  intros small hyp. induction x; intros sx sy y e; destruct y;
    try (cbn in e; eapply hyp; [exact small|exact e]).
  rw branches_el_gen_cons in e. positive_split_true. cbn [nf_size] in small. cbn [nested_positive_size].
  match goal with
  | h2 : is_true (branches_el_gen eqf phi _ x2 _ _) |- _ => rw (IHx2 ltac:(lia) _ _ _ h2)
  end.
  f_equal. f_equal.
  match goal with h : is_true (branch_el_gen _ _ _ _ _ _) |- _ => rename h into eh end.
  destruct x1, y1; cbn in eh; try (eapply hyp; [lia|exact eh]).
  positive_split_true. cbn [nf_size] in small. cbn [nested_positive_size].
  match goal with
  | h1 : is_true (eqf ?c _), h2 : is_true (el_gen eqf phi _ ?a _ _), h3 : is_true (eqf ?t _) |- _ =>
      rw (hyp c _ ltac:(lia) h1) (nested_positive_el_gen_core _ _ bound a ltac:(lia) hyp _ _ _ h2) (hyp t _ ltac:(lia) h3); reflexivity
  | |- ?g => idtac "GOAL" g; match goal with h : ?T |- _ => idtac h ":" T; fail end
  end.
Qed.

Lemma nested_positive_normal_form_eqb_core phi k : forall n m,
  nf_size n <= k -> normal_form_eqb phi n m = true -> nested_positive_size n = nested_positive_size m.
Proof.
  induction k as [|k ih]; intros n m small e; [destruct n; cbn in small; lia|].
  assert (hyp : positive_core_respecting (normal_form_eqb phi) k) by (intros z w hz; now apply ih).
  destruct n, m; cbn [normal_form_eqb] in e; try discriminate; try reflexivity.
  all: positive_split_true; unfold is_true in *; cbn [nf_size] in small; cbn [nested_positive_size].
  all: repeat match goal with
    | h : is_true (normal_form_eqb ?p ?a ?b) |- _ =>
        let s := fresh "size" in
        assert (s : nested_positive_size a = nested_positive_size b) by (apply (ih a b); [lia|exact h]); clear h
    | h : normal_form_eqb ?p ?a ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nested_positive_size a = nested_positive_size b) by (apply (ih a b); [lia|exact h]); clear h
    | h : el_gen _ ?p _ ?a _ ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nested_positive_size a = nested_positive_size b)
          by (exact (nested_positive_el_gen_core _ p k a ltac:(lia) hyp _ _ _ h)); clear h
    | h : list_el_gen _ ?p _ ?a _ ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nested_positive_size a = nested_positive_size b)
          by (exact (nested_positive_list_el_gen_core _ p k a ltac:(lia) hyp _ _ _ h)); clear h
    | h : branches_el_gen _ ?p _ ?a _ ?b = true |- _ =>
        let s := fresh "size" in
        assert (s : nested_positive_size a = nested_positive_size b)
          by (exact (nested_positive_branches_el_gen_core _ p k a ltac:(lia) hyp _ _ _ h)); clear h
    end; lia.
Qed.

Lemma nested_positive_nf_eqb_core_size phi n m :
  normal_form_eqb phi n m = true -> nested_positive_size n = nested_positive_size m.
Proof. apply (nested_positive_normal_form_eqb_core phi (nf_size n)); lia. Qed.


Local Open Scope type_scope.
(** Types related by a chain have normal forms equal up to lifts, so their
    lift free sizes agree. *)
Lemma nested_positive_chain_core_size {cf:checker_flags} {gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:DeepTypeCtorInjStatement Σ)(hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hCompare:DeclarativeComparisonInjectivity Σ) Γ A B n m s s'
 (hA:TypingCertificates.deep_type Σ Γ A n s)(hB:TypingCertificates.deep_type Σ Γ B m s')(ch:Chain Σ Γ A B) :
 nested_positive_size n = nested_positive_size m.
Proof.
 destruct(joint_comparison_induction wfΣ hNorm hInj hCompare (S (nf_size n))) as [types [terms _]].
 pose proof(el_comparison_below_of_type wfΣ hNorm hInj _ types terms n ltac:(lia) Γ Γ A B m s s'
   (normal_ctx_bridge_refl (typing_wf_local (TypingCertificates.deep_type_has_type Σ _ _ _ _ hA))) hA hB ch) as e.
 exact(nested_positive_el_gen_core (normal_form_eqb Σ) Σ (nf_size n) n ltac:(lia)
   (fun z w small e => nested_positive_normal_form_eqb_core Σ (nf_size n) z w small e) s s' m e).
Qed.
