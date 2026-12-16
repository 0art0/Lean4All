(* Distributed under the terms of the MIT license. *)
(** The direct guard restricts functional access to a projected unit thunk.
    Its single beta step admits an unconditional termination argument.
    This result does not demand a size bound on the normal form of any
    subsequent user computation. *)
From Stdlib Require Import List Bool Lia Arith.Wf_nat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionDeltaHeights.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard
  TemplateDirectListGuard TemplateDirectListGuardSoundness.
Import ListNotations TemplateDeltaHeights DirectList DirectListSoundness.
Set Default Goal Selector "!".

Module ThunkSoundness.

Lemma thunk_shape ds p :
  thunk_field ds p = true ->
  exists na ty, known_field ds p = Some (tProd na ty (tRel 1)) /\
    unit_type ds ty = true /\ p.(proj_npars) = 1 /\ p.(proj_arg) = 0.
Proof.
  unfold thunk_field, known_field.
  repeat match goal with
    | |- (match ?s with _ => _ end = true) -> _ =>
      destruct s eqn:?; try discriminate
  end.
  intro H. exists na, t1. split; [|repeat split; assumption].
  cbn. repeat match goal with H : _ = _ |- _ => progress rewrite H; cbn end. reflexivity.
Qed.

(** Count application spines additively, so flattening with [mkApps]
    preserves the measure. A nullary constructor has the same cost as
    the bound variable which it replaces, even at multiple occurrences. *)
Fixpoint mass t :=
  match t with
  | tLambda _ _ body => S (mass body)
  | tApp f args => mass f + fold_right (fun x n => mass x + n) 0 args
  | _ => 1
  end.
Definition total := fold_right (fun x n => mass x + n) 0.

Lemma total_app xs ys : total (xs ++ ys) = total xs + total ys.
Proof. unfold total. induction xs; cbn; lia. Qed.

Lemma mass_spine t args : mass (mkApps t args) = mass t + total args.
Proof.
  destruct args; [unfold total; cbn; lia|].
  destruct t; try reflexivity.
  cbn [mkApps mass]. fold total. rewrite total_app. lia.
Qed.

Lemma subst_nullary ind u k t :
  mass (Ast.subst [tConstruct ind 0 u] k t) = mass t.
Proof.
  induction t in k |- * using term_forall_list_rect;
    cbn [Ast.subst mass]; try reflexivity.
  - destruct (Nat.leb k n); [destruct (n - k) as [|[|]]|]; reflexivity.
  - now rewrite IHt2.
  - rewrite mass_spine, IHt. f_equal.
    unfold total. induction X; [reflexivity|].
    cbn [map fold_right]. now rewrite p, IHX.
Qed.

Lemma field_lt args x :
  In x args -> mass x <= total args.
Proof.
  unfold total. induction args; cbn; [contradiction|].
  intros [<-|H]; [lia|specialize (IHargs H); lia].
Qed.

(** The argument is a nullary constructor. The particular unit
    inductive and universe instance are immaterial to the bound. *)
Inductive force : term -> nat -> term -> Prop :=
| beta na ty body ind u :
    force (tLambda na ty body) 1
      (beta_apply (tLambda na ty body) [tConstruct ind 0 u]).

Lemma force_lt f n v : force f n v -> mass v < mass f.
Proof.
  intro H. destruct H. cbn [beta_apply mass].
  rewrite shared_subst_exact, subst_nullary. lia.
Qed.

Theorem field_force_wf : well_founded (child_of force).
Proof.
  apply (well_founded_lt_compat _ mass).
  intros x v edge. destruct edge.
  - cbn [mass]. fold total. pose proof (field_lt _ _ H). lia.
  - eapply force_lt; eassumption.
Qed.

Theorem guard_force_wf outer ds defs :
  guard outer ds defs = true -> well_founded (block_call force defs).
Proof. apply (guard_well_founded force field_force_wf). Qed.

Definition denotes ds ty ind :=
  exists u, ty = tInd ind u \/
    exists k inst c, ty = tConst k inst /\
      staged_completed_lookup ds k = Some (E.ConstantDecl c) /\
      c.(E.cst_opaque) = false /\ c.(E.cst_quot) = None /\
      c.(E.cst_body) = Some (tInd ind u).

Lemma unit_type_sound ds ty :
  unit_type ds ty = true ->
  exists ind m b c, denotes ds ty ind /\
    known_inductive ds ind = Some (m, b) /\
    m.(E.ind_npars) = 0 /\ b.(E.ind_indices) = [] /\
    b.(E.ind_ctors) = [c] /\ c.(E.cstr_args) = [].
Proof.
  assert (view : unit_type ds ty = true ->
            exists ind, denotes ds ty ind /\ unit_domain ds ind = true).
  { unfold unit_type. destruct ty; try discriminate.
    - destruct (staged_completed_lookup ds _) as [[decl_body|]|] eqn:decl; try discriminate.
      destruct (E.cst_opaque decl_body) eqn:op; try discriminate.
      destruct (E.cst_quot decl_body) eqn:quot; try discriminate.
      destruct (E.cst_body decl_body) as [body|] eqn:code; try discriminate.
      destruct body; try discriminate.
      intro ok. eexists. split; [|exact ok].
      eexists. right. do 3 eexists.
      split; [reflexivity|]. split; [exact decl|].
      split; [exact op|]. split; [exact quot|exact code].
    - intro ok. eexists. split; [|exact ok]. eexists. now left. }
  intro yes. destruct (view yes) as (ind & den & test).
  unfold unit_domain in test.
  destruct (known_inductive ds ind) as [[m b]|] eqn:decl; try discriminate.
  destruct (E.ind_npars m) eqn:pars; try discriminate.
  destruct (E.ind_indices b) eqn:indices; try discriminate.
  destruct (E.ind_ctors b) as [|c [|]] eqn:ctors; try discriminate.
  destruct (E.cstr_args c) eqn:args; try discriminate.
  exists ind, m, b, c. repeat split; assumption.
Qed.

(** The actual projection, argument and beta reduct give a path to the
    child, strictly decreasing even if the body duplicates the argument. *)
Theorem force_record ds p t i values inst a na ty body ind u :
  access ds (tApp (tProj p t) [tRel i]) = true ->
  path force values t (tApp (tConstruct p.(proj_ind) 0 inst) [a; tLambda na ty body]) ->
  nth_error values i = Some (tConstruct ind 0 u) ->
  let v := beta_apply (tLambda na ty body) [nth i values a] in
  path force values (tApp (tProj p t) [tRel i]) v /\
  mass v < mass (tApp (tConstruct p.(proj_ind) 0 inst) [a; tLambda na ty body]).
Proof.
  cbn [access]. intros [ok _]%andb_true_iff read arg. rewrite (nth_error_nth _ _ a arg).
  destruct (thunk_shape _ _ ok) as (_ & _ & _ & _ & pars & index).
  split.
  - eapply applied with (f := tLambda na ty body).
    + eapply DirectListSoundness.projection; [exact read|].
      now rewrite pars, index.
    + constructor.
  - pose proof (force_lt _ _ _ (beta na ty body ind u)) as lt.
    cbn [mass fold_right] in *. lia.
Qed.
End ThunkSoundness.
