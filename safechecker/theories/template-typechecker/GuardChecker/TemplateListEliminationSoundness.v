(* Distributed under the terms of the MIT license. *)
(** Operational soundness of the List.rec optimization. All equations
    below concern open Template terms, before closing mutual blocks. *)
From Partial Require Import PFix.
From MetaRocq.Utils Require Import PartialFixpoint.
From Stdlib Require Import List Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanListElimination.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversion
  TemplateConversionDeltaHeights TemplateBetaSpine.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard.
Import ListNotations TemplateDeltaHeights.
Set Default Goal Selector "!".

Module ListElimination.

(** [subst [] 0] flattens application spines. Successive beta steps
    perform this operation on each earlier argument. *)
Definition norm := Ast.subst [] 0.

Local Lemma beta_three n m k a b c body x y z :
  beta_apply (tLambda n a (tLambda m b (tLambda k c body))) [x; y; z] =
    Ast.subst [z; norm y; norm x] 0 body.
Proof.
  cbn [beta_apply]. rewrite !shared_subst_exact. cbn [Ast.subst beta_apply].
  rewrite !shared_subst_exact. cbn [Ast.subst beta_apply].
  rewrite !shared_subst_exact.
  rewrite (beta_subst_subst [z] [y] 0 1 _ eq_refl).
  rewrite (beta_subst_subst [z; norm y] [x] 0 2 _ eq_refl).
  reflexivity.
Qed.

Local Lemma unfold_five d n1 n2 n3 n4 n5 a b c e f body A Q base step xs :
  d.(B.dbody) = tLambda n1 a (tLambda n2 b (tLambda n3 c
    (tLambda n4 e (tLambda n5 f body)))) ->
  d.(B.rarg) = 4 ->
  option_map (fun p => (fst p, beta_apply (snd p) [A; Q; base; step; xs]))
    (template_unfold false [d] 0) =
  Some (4, Ast.subst [xs; norm step; norm base; norm Q; norm A;
                      norm (tFix [d] 0)] 0 body).
Proof.
  intros shape arg.
  unfold template_unfold, template_recursive_subst.
  cbn [nth_error option_map length fst snd].
  rewrite arg, shape.
  repeat (rewrite shared_subst_exact; cbn [Ast.subst beta_apply]).
  rewrite (beta_subst_subst [xs] [step] 0 1 _ eq_refl).
  rewrite (beta_subst_subst [xs; norm step] [base] 0 2 _ eq_refl).
  rewrite (beta_subst_subst [xs; norm step; norm base] [Q] 0 3 _ eq_refl).
  rewrite (beta_subst_subst [xs; norm step; norm base; norm Q] [A] 0 4 _ eq_refl).
  rewrite (beta_subst_subst [xs; norm step; norm base; norm Q; norm A]
    [tFix [d] 0] 0 5 _ eq_refl).
  reflexivity.
Qed.

(** The two branches obtained after unfolding and applying the fixpoint.
    Use the actual binder order for iota, newest field first. *)
Definition equations body ind A Q base step :=
  forall xs,
  exists defs fn ci p nilb consb,
    body = tFix defs 0 /\
    template_unfold false defs 0 = Some (4, fn) /\
    beta_apply fn [A; Q; base; step; xs] =
      tCase ci p xs [nilb; consb] /\
    ci.(ci_ind) = ind /\ ci.(ci_npar) = 1 /\
    nilb.(bcontext) = [] /\ #|consb.(bcontext)| = 2 /\
    nilb.(bbody) = norm base /\
    forall h t, Ast.subst [t; h] 0 consb.(bbody) =
      mkApps (norm step) [h; t;
        mkApps (norm body) [norm A; norm Q; norm base; norm step; t]].

Local Definition cons_code := tApp (tRel 3) [tRel 1; tRel 0;
  tApp (tRel 7) [tRel 6; tRel 5; tRel 4; tRel 3; tRel 0]].

Local Lemma cons_equation xs step base Q A body h t :
  Ast.subst [t; h] 0 (Ast.subst
    [xs; norm step; norm base; norm Q; norm A; norm body] 2 cons_code) =
  mkApps (norm step) [h; t;
    mkApps (norm body) [norm A; norm Q; norm base; norm step; t]].
Proof.
  rewrite beta_subst_subst by reflexivity.
  unfold norm. cbn [map]. rewrite !beta_norm_idem.
  match goal with |- _ = ?rhs => change (mkApps (lift 0 0 (norm step)) [lift 0 0 h; lift 0 0 t;
    mkApps (lift 0 0 (norm body)) [lift 0 0 (norm A); lift 0 0 (norm Q);
      lift 0 0 (norm base); lift 0 0 (norm step); lift 0 0 t]] = rhs) end.
  now rewrite !syntax_zero_lift.
Qed.

(** Invert just the syntax inspected by the recognizer. In particular
    no hypothesis about the name or the binder annotations is used. *)
Local Lemma recognized_shape body ind br :
  list_fold_case body = Some (ind, br) ->
  exists d n1 n2 n3 n4 n5 a b c e f ci p x y,
    body = tFix [d] 0 /\ d.(B.rarg) = 4 /\
    d.(B.dbody) = tLambda n1 a (tLambda n2 b (tLambda n3 c
      (tLambda n4 e (tLambda n5 f
        (tCase ci p (tRel 0)
          [{| bcontext := []; bbody := tRel 2 |};
           {| bcontext := [x; y]; bbody := cons_code |}]))))) /\
    ci.(ci_ind) = ind /\ ci.(ci_npar) = 1.
Proof.
  unfold list_fold_case.
  destruct body as [ | | | | | | | | | | | | | | defs idx | | | | | | | ];
    try discriminate.
  destruct defs as [|[name ty code arg] [|d rest]]; try discriminate.
  cbn [B.rarg B.dbody].
  repeat match goal with
    | |- (match ?v with _ => _ end = _) -> _ =>
      first [is_var v; destruct v | destruct v eqn:?]; try discriminate
  end.
  intros H. inversion H; subst ind br.
  repeat match goal with b : branch term |- _ => destruct b end.
  cbn in *. subst.
  do 15 eexists. repeat split; eauto.
Qed.

Local Lemma recognized_equations body ind br A Q base step :
  list_fold_case body = Some (ind, br) ->
  equations body ind A Q base step.
Proof.
  intro ok. destruct (recognized_shape _ _ _ ok) as
    (d & n1 & n2 & n3 & n4 & n5 & a & b & c & e & f & ci & p & x & y &
     -> & arg & shape & <- & pars).
  intro xs.
  pose proof (unfold_five _ _ _ _ _ _ _ _ _ _ _ _ A Q base step xs shape arg) as red.
  destruct (template_unfold false [d] 0) as [[i fn]|] eqn:unf; [|discriminate].
  cbn [option_map fst snd] in red. injection red as -> red.
  exists [d], fn, ci.
  cbn [Ast.subst map_branches_k map map_branch] in red.
  rewrite syntax_zero_lift in red.
  do 3 eexists. split; [reflexivity|]. split; [exact unf|].
  split; [exact red|]. repeat split; try assumption.
  - change (lift 0 0 (norm base) = norm base). apply syntax_zero_lift.
  - intros h t. apply cons_equation.
Qed.

Theorem list_fold_equations body ind br u A Q base step :
  list_fold_case body = Some (ind, br) ->
  equations (shared_instance u body) ind A Q base step /\
  equations (norm (shared_instance u body)) ind (norm A) (norm Q) (norm base) (norm step).
Proof.
  intro ok. destruct (recognized_shape _ _ _ ok) as
    (d & n1 & n2 & n3 & n4 & n5 & a & b & c & e & f & ci & p & x & y &
     -> & arg & shape & <- & pars).
  rewrite shared_instance_exact.
  destruct d as [name ty code r]. cbn in arg, shape. subst code r.
  split; eapply recognized_equations; unfold list_fold_case; cbn; rewrite pars; reflexivity.
Qed.

(** Inserting the induction hypothesis does not capture any variable
    of the original minor, even inside another binder. *)
Local Lemma skip_ih ih env k t :
  Ast.subst (ih :: env) k (lift 1 k t) = Ast.subst env k t.
Proof.
  induction t in k |- * using TemplateSyntaxEquality.term_forall_list_rect;
    cbn [Ast.subst Ast.lift]; beta_solve idtac.
  destruct (Nat.leb_spec k n) as [le|lt].
  - cbn. destruct (Nat.leb_spec k (S n)); [|lia].
    replace (S n - k) with (S (n - k)) by lia.
    cbn [nth_error length]. destruct (nth_error env (n - k)); reflexivity.
  - cbn. destruct (Nat.leb_spec k n); [lia|reflexivity].
Qed.

Lemma replay_step n m k a b c minor args h t ih :
  let step := tLambda n a (tLambda m b (tLambda k c
    (mkApps (tRel (S minor)) (map (lift 1 0) args ++ [tRel 0])))) in
  beta_apply (norm step) [h; t; ih] =
    mkApps (Ast.subst [norm t; norm h] 0 (mkApps (tRel minor) args)) [ih].
Proof.
  cbv zeta. unfold norm at 1. cbn [Ast.subst].
  rewrite beta_three, beta_subst_subst by reflexivity.
  rewrite List.app_nil_r.
  change (tRel (S minor)) with (lift 1 0 (tRel minor)).
  rewrite <- mkApps_app, <- beta_lift_mkApps, beta_subst_mkApps, skip_ih.
  cbn [map]. replace (Ast.subst [ih; norm t; norm h] 0 (tRel 0)) with ih
    by (symmetry; exact (syntax_zero_lift 0 ih)). reflexivity.
Qed.

Local Lemma deapp_subst env k t f args :
  deapp t = (f, args) ->
  Ast.subst env k t = mkApps (Ast.subst env k f) (map (Ast.subst env k) args).
Proof.
  revert f args. induction t; intros fn args0 D; cbn [deapp] in D;
    try solve [injection D as <- <-; reflexivity].
  destruct (deapp t) as [g us] eqn:E. injection D as <- <-.
  cbn [Ast.subst]. rewrite (IHt g us eq_refl), mkApps_app, map_app.
  reflexivity.
Qed.

(** Replacing the old recursive result by the IH is exact. The first
    equation permits an arbitrary IH. Supplying the original recursive
    call in the second reconstructs the whole original cons branch. *)
Definition preserves_rules self own prefix branches element actuals :=
  exists nilb consb motive step minor args call u,
    branches = [nilb; consb] /\
    actuals = [element; motive; bbody nilb; step; tRel 0] /\
    deapp (bbody consb) = (tRel minor, args ++ [call]) /\
    Instance.eqb u own = true /\
    deapp call = (tConst self u, vars prefix (prefix + 3) ++ [tRel 0]) /\
    forall h t,
      let open_fields := Ast.subst [norm t; norm h] 0 in
      (forall ih, beta_apply (norm step) [h; t; ih] =
        mkApps (open_fields (mkApps (tRel minor) args)) [ih]) /\
      beta_apply (norm step) [h; t; open_fields call] = open_fields (bbody consb).

Theorem list_rec_plan_sound self own ds result branches elem ty s args :
  list_rec_plan self own ds result branches elem ty = Some (s, args) ->
  preserves_rules self own (#|ds| - 1) branches elem args.
Proof.
  unfold list_rec_plan.
  repeat match goal with
    | |- (match ?v with _ => _ end = _) -> _ => first [is_var v; destruct v | destruct v eqn:?]; try discriminate
  end.
  injection 1 as <- <-.
  lazymatch goal with
  | R : rev ?actuals = ?call :: ?rest,
    D : deapp (bbody ?br) = (tRel ?i, ?actuals),
    C : _ && list_tail_call _ _ _ ?call = true |- _ =>
    rename D into branch; rename C into checked;
    apply (f_equal (@rev term)) in R; rewrite rev_invol, rev_cons in R;
    subst actuals;
    do 4 eexists; exists i, (rev rest), call
  end.
  apply andb_true_iff in checked as [_ tail].
  destruct (list_tail_call_arguments _ _ _ _ tail) as [u [instance_eq call_eq]].
  exists u. split; [reflexivity|]. split; [reflexivity|].
  split; [exact branch|]. split; [exact instance_eq|]. split; [exact call_eq|].
  intros head_value tail_value. cbv zeta. split.
  - intro ih. apply replay_step.
  - unfold app, rel, LeanQuotient.lift0. rewrite replay_step.
    rewrite (deapp_subst _ _ _ _ _ branch), beta_subst_mkApps, mkApps_app, map_app.
    reflexivity.
Qed.

(** Invert the actual staged lookup, so a forged name or a declaration
    unavailable at this stage cannot supply this reduction principle. *)
Theorem marked_fold_equations ds ctx f xs roots strict A Q base step :
  list_fold_head ds ctx f xs = Subterm roots strict ->
  exists k u c body ind,
    f = tConst k u /\ staged_completed_lookup ds k = Some (E.ConstantDecl c) /\
    c.(E.cst_opaque) = false /\ c.(E.cst_quot) = None /\
    c.(E.cst_body) = Some body /\
    equations (shared_instance u body) ind A Q base step /\
    equations (norm (shared_instance u body)) ind (norm A) (norm Q) (norm base) (norm step).
Proof.
  unfold list_fold_head. destruct f; try discriminate.
  repeat match goal with
    | |- (match ?v with _ => _ end = _) -> _ =>
      lazymatch v with
      | branch_slots _ _ _ _ _ => fail
      | _ => destruct v eqn:?; try discriminate
      end
  end.
  intro H. do 5 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  eapply list_fold_equations; eassumption.
Qed.

(** Invert successful executions of the actual optional translation.
    Quantifying over the recursive dispatcher also covers the translator
    with contracted recursor rules. *)
Section Execution.
Variable dispatch : forall c, orec call cret (cret c).
Local Definition returns {A} (tree : M A) (v : A) :=
  orec_returns dispatch tree (IOk v).

Local Lemma bind_success {A B} (tree : M A) (k : A -> M B) y :
  returns (mbind tree k) y -> exists x, returns tree x /\ returns (k x) y.
Proof.
  unfold returns, mbind. intro run.
  apply orec_returns_bind_inv in run as [r [exec next]].
  destruct r; [eauto| |]; apply orec_returns_ret_inv in next; discriminate.
Qed.

Local Lemma lift_success {A} (r : ires A) v :
  returns (mlift r) v -> r = IOk v.
Proof. exact (orec_returns_ret_inv dispatch _ _). Qed.

Local Lemma ret_success {A} (v w : A) :
  returns (mret v) w -> v = w.
Proof. intro exec. apply lift_success in exec. now injection exec. Qed.

Local Lemma recursor_reference syms mid us rect final i r :
  symbol_of syms list_rec_name = IOk (SymR i r) ->
  returns (reference syms mid list_rec_name us) (rect, final) ->
  exists u, instance_of us = IOk u /\
    rect = tConst (kn_rec_shared list_rec_name (sort_mask us)) u.
Proof.
  intros sym run. unfold reference in run.
  apply bind_success in run as [s [ref run]].
  apply lift_success in ref. rewrite sym in ref. injection ref as <-.
  destruct (negb _) eqn:arity; [apply orec_returns_ret_inv in run; discriminate|].
  apply bind_success in run as [u [inst run]].
  apply bind_success in run as [st' [_ ret]].
  apply ret_success in ret. injection ret as <- <-.
  exists u. split; [now apply lift_success|reflexivity].
Qed.

Theorem nested_list_rec_body_sound syms mask i env st r ty d final :
  returns (nested_list_rec_body syms mask i env st r ty) (d, final) ->
  exists orig mid, returns (nested_rec_body i env st r ty) (orig, mid) /\
  ((orig, mid) = (d, final) \/
   exists ds result ci p branches own elem list_ty s level args rect,
     products ty = (ds, result) /\
     strip_rec_lambdas #|ds| (B.dbody orig) = Some (tCase ci p (tRel 0) branches) /\
     instance_of (map snd env) = IOk own /\
     list_rec_plan (kn_rec (xrec_name r) mask) own ds result branches elem list_ty = Some (s, args) /\
     returns (reference syms mid list_rec_name [s; level]) (rect, final) /\
     (exists u, instance_of [s; level] = IOk u /\
       rect = tConst (kn_rec_shared list_rec_name (sort_mask [s; level])) u) /\
     d = {| B.dname := B.dname orig; B.dtype := ty;
            B.dbody := lambdas ds (app rect args); B.rarg := B.rarg orig |} /\
     preserves_rules (kn_rec (xrec_name r) mask) own (#|ds| - 1) branches elem args).
Proof.
  unfold nested_list_rec_body. intro run.
  apply bind_success in run as [[orig mid] [old next]].
  exists orig, mid. split; [exact old|].
  repeat match type of next with
  | returns (match ?v with _ => _ end) _ =>
    destruct v eqn:?; try solve [left; now apply ret_success in next]
  end.
  apply bind_success in next as [own [univ next]].
  apply lift_success in univ.
  repeat match type of next with
  | returns (match ?v with _ => _ end) _ =>
    destruct v eqn:?; try solve [left; now apply ret_success in next]
  end.
  apply bind_success in next as [[rect after] [ref ret]].
  apply ret_success in ret. injection ret as <- <-.
  right. do 12 eexists. split; [reflexivity|]. split; [eassumption|].
  split; [exact univ|]. split; [eassumption|]. split; [exact ref|].
  split; [eapply recursor_reference; eassumption|].
  split; [reflexivity|]. eapply list_rec_plan_sound; eassumption.
Qed.
End Execution.
End ListElimination.
