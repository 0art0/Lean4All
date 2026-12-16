(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool Lia Arith.Wf_nat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification TemplateRecursiveWellformed.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard
  TemplateNestedStructuralGuard TemplateListEliminationSoundness
  TemplateListGuardSoundness TemplateDirectListGuard.
Import ListNotations ListElimination ListGuard DirectList.
Set Default Goal Selector "!".

From Stdlib Require Import Relations.Relation_Operators Wellfounded.Inclusion Wellfounded.Transitive_Closure.
Module DirectListSoundness.
(** Constructor subtrees and results of functional fields. The relation
    [result f n v] ranges over all results of applying [f] to [n]
    arguments. It may be infinitely branching. *)
Section Values.
Variable result : term -> nat -> term -> Prop.

Inductive child_of : term -> term -> Prop :=
| field ind ctor u args x : In x args ->
    child_of x (tApp (tConstruct ind ctor u) args)
| application f n v : result f n v -> child_of v f.

Definition smaller := clos_trans term child_of.
Definition within x y := x = y \/ smaller x y.

Local Lemma inside x y z : smaller x y -> within y z -> smaller x z.
Proof. intros lt [->|lt']; [assumption|eapply t_trans; eauto]. Qed.

Local Lemma below x y z : within x y -> smaller y z -> smaller x z.
Proof. intros [->|lt] lt'; [assumption|eapply t_trans; eauto]. Qed.

Inductive path (values : list term) : term -> term -> Prop :=
| reference i v : nth_error values i = Some v -> path values (tRel i) v
| projection t p u args x :
    path values t (tApp (tConstruct p.(proj_ind) 0 u) args) ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some x ->
    path values (tProj p t) x
| applied t args f v :
    path values t f -> result f #|args| v -> path values (tApp t args) v.

Definition valid (major : nat -> term) (slot : guard_slot) (v : term) :=
  match slot with
  | Subterm roots strict =>
      (forall i, In i roots -> within v (major i)) /\
      (forall i, In i strict -> smaller v (major i))
  | FunctionalField _ strict =>
      forall i, In i strict -> smaller v (major i)
  | _ => True
  end.

Local Lemma inherited major parent x y :
  valid major parent x -> smaller y x ->
  valid major (strict_slot parent) y.
Proof.
  destruct parent; cbn [strict_slot]; try exact (fun _ _ => I).
  intros [weak strong] lt. split; [intros i H; contradiction|].
  intros i member. apply in_app_iff in member as [p|c].
  - exact (inside _ _ _ lt (weak i p)).
  - exact (inside _ _ _ lt (or_intror (strong i c))).
Qed.

Local Lemma strict_valid major slot parent child ty :
  valid major slot parent -> smaller child parent ->
  valid major (field_slot slot ty) child.
Proof.
  intros V L. pose proof (inherited _ _ _ _ V L) as H.
  unfold field_slot. destruct (strict_slot slot); try exact H.
  destruct (field_arity ty); [exact H|exact (proj2 H)].
Qed.

(** The values of branch binders are stored innermost first. Require
    only that they are fields and match the branch arity. *)
Theorem branch_values major ds ind ctor u args b fields slot :
  valid major slot (tApp (tConstruct ind ctor u) args) ->
  #|fields| = #|b.(bcontext)| -> incl fields args ->
  Forall2 (valid major) (branch_slots ds ind ctor b slot) fields.
Proof.
  intros source len included.
  assert (unknown : Forall2 (valid major) (repeat Unknown #|b.(bcontext)|) fields).
  { rewrite <- len. clear len included. induction fields;
      [constructor|constructor; [exact I|assumption]]. }
  unfold branch_slots.
  destruct (known_inductive ds ind) as [[m ib]|]; [|exact unknown].
  destruct (nth_error (E.ind_ctors ib) ctor) as [cd|]; [|exact unknown].
  destruct (Nat.eqb #|E.cstr_args cd| #|b.(bcontext)|) eqn:count; [|exact unknown].
  apply Nat.eqb_eq in count. rewrite <- len in count.
  clear unknown len. revert count included. generalize (E.cstr_args cd).
  induction fields as [|x fields IH]; intros [|d decls] eq inc; try discriminate.
  - constructor.
  - constructor.
    + destruct (B.decl_body d); [exact I|].
      eapply strict_valid; [exact source|]. apply t_step, field, inc. now left.
    + apply IH; [now injection eq|].
      intros t mem. apply inc. now right.
Qed.


Local Lemma observe_path ds major ctx values t x :
  Forall2 (valid major) ctx values -> path values t x ->
  valid major (observe ds ctx t) x.
Proof.
  intros env access. induction access in ctx, env |- *; cbn [observe].
  - induction env in i, H |- *.
    + destruct i; discriminate.
    + destruct i; [now injection H as <-|now apply IHenv].
  - destruct (known_field ds p); [|exact I].
    eapply strict_valid; [now apply IHaccess|].
    apply t_step, field. now eapply nth_error_In.
  - destruct (projected_thunk ds t); [|exact I].
    specialize (IHaccess _ env). unfold applied_slot. destruct (observe ds ctx t); try exact I.
    destruct (Nat.eqb _ _); [|exact I]. split; [intros i I; contradiction|].
    intros i I. eapply t_trans; [apply t_step; eapply application; exact H|].
    exact (IHaccess i I).
Qed.

Local Lemma head_below ind v h t :
  visits ind v h t -> smaller h v.
Proof.
  intro V. induction V.
  - apply t_step, field. now right; left.
  - eapply t_trans; [exact IHV|apply t_step, field]. now right; right; left.
Qed.

Local Lemma valid_head ds ctx f xs major v ind h t :
  valid major (observe ds ctx xs) v -> visits ind v h t ->
  valid major (list_fold_head ds ctx f xs) h.
Proof.
  intros input visit.
  destruct (list_head_cases ds ctx f xs) as [-> | (roots & strict & marked)].
  - exact I.
  - rewrite marked.
    destruct (list_fold_head_origin _ _ _ _ _ _ marked)
      as (parents & children & obs & -> & ->).
    rewrite obs in input.
    exact (inherited _ _ _ _ input (head_below _ _ _ _ visit)).
Qed.

Section Descent.
Context (outer : nat) (ds : template_staged_declarations) (arities : list nat) (root : term).

(** A certificate for *all* occurrences of a block in its body. Values
    contain only the local binders. A recursive reference is indexed from
    the end of those locals, in reverse order of the mutual definitions.
    The specification uses values, constructor fields and computation
    equations. It does not refer to marks, [observe], or [scan]. *)
Definition decreasing values n args :=
  (n < #|values|) \/
  (nth_error arities (n - #|values|) = None /\
   n - #|values| - #|arities| < outer) \/
  exists i x, nth_error arities (n - #|values|) = Some i /\
    nth_error args i = Some x /\ accessible ds #|values| x = true /\
    forall v, path values x v -> smaller v root.

Inductive safe : list term -> list term -> term -> Prop :=
| independent values t :
    closedn #|values| t = true -> safe values [] t
| abstraction values na ty body :
    closedn #|values| ty = true ->
    (forall x, safe (x :: values) [] body) ->
    safe values [] (tLambda na ty body)
| bind values x rest na ty body :
    closedn #|values| ty = true ->
    safe (x :: values) rest body ->
    safe values (x :: rest) (tLambda na ty body)
| apply_variable values n args :
    decreasing values n args ->
    (forall x, In x args -> safe values [] x) ->
    safe values [] (tApp (tRel n) args)
| apply_lambda values na ty body args :
    forallb (accessible ds #|values|) args = true ->
    (forall vs, Forall2 (path values) args vs ->
      safe values vs (tLambda na ty body)) ->
    safe values [] (tApp (tLambda na ty body) args)
| apply_fix values defs j args :
    forallb (accessible ds #|values|) args = true ->
    (forall vs, Forall2 (path values) args vs ->
      safe values vs (tFix defs j)) ->
    safe values [] (tApp (tFix defs j) args)
| helper values v vs d :
    guard (#|values| + #|arities| + outer) ds [d] = true ->
    #|v :: vs| = S d.(B.rarg) ->
    (forall self fixed major,
      #|fixed| = d.(B.rarg) ->
      within major (nth d.(B.rarg) (v :: vs) v) ->
      safe (self :: values) (fixed ++ [major]) d.(B.dbody)) ->
    safe values (v :: vs) (tFix [d] 0)
| eliminate values k u a q b s xs decl code ind :
    forallb (closedn #|values|) [a;q;b] = true ->
    accessible ds #|values| xs = true ->
    staged_completed_lookup ds k = Some (E.ConstantDecl decl) ->
    decl.(E.cst_opaque) = false -> decl.(E.cst_quot) = None ->
    decl.(E.cst_body) = Some code ->
    equations (shared_instance u code) ind a q b s ->
    (forall v h t, reaches ind (shared_instance u code) a q b s v h t <-> visits ind v h t) ->
    (forall li v head tail ih, path values xs v ->
      visits li v head tail ->
      safe values [head;tail;ih] s) ->
    safe values [] (tApp (tConst k u) [a;q;b;s;xs])
| split_case values ci p c bs :
    accessible ds #|values| c = true ->
    test_predicate_k (fun _ => true) closedn #|values| p = true ->
    (forall i br u args fields, nth_error bs i = Some br ->
      path values c (tApp (tConstruct ci.(ci_ind) i u) args) ->
      #|fields| = #|br.(bcontext)| -> incl fields args ->
      safe (fields ++ values) [] br.(bbody)) ->
    safe values [] (tCase ci p c bs).

Local Definition env := Forall2 (valid (fun _ => root)).

Local Lemma env_length ctx vs : env ctx vs -> #|ctx| = #|vs|.
Proof. intro H. induction H; cbn; congruence. Qed.

Local Lemma variable_ok ctx values n args :
  env ctx values -> call_ok outer ds arities ctx n args = true ->
  decreasing values n args.
Proof.
  intros V. unfold call_ok, decreasing. rewrite <- (env_length _ _ V).
  destruct (Nat.ltb n #|ctx|) eqn:L.
  - intros _. left. now apply Nat.ltb_lt.
  - destruct (nth_error arities _) as [i|] eqn:N.
    2: { intro O. right. left. split; [reflexivity|now apply Nat.ltb_lt]. }
    destruct (nth_error args i) as [x|] eqn:X; [|discriminate].
    intros [A D]%andb_true_iff. right. right. exists i, x. repeat split; auto.
    intros v P. pose proof (observe_path ds _ _ _ _ _ V P) as H.
    destruct (observe ds ctx x); cbn [descends] in D; try discriminate.
    apply existsb_exists in D as [j [I E]]. apply Nat.eqb_eq in E. subst j.
    exact (proj2 H 0 I).
Qed.

Local Lemma actuals_ok ctx values args vs :
  env ctx values -> Forall2 (path values) args vs ->
  env (map (observe ds ctx) args) vs.
Proof.
  intros V paths. induction paths; constructor; auto.
  eapply observe_path; eauto.
Qed.

Local Lemma inherit_valid marks vs i default major :
  env marks vs -> within major (nth i vs default) ->
  valid (fun _ => root) (nth i marks Unknown) major.
Proof.
  intro E. induction E in i |- *.
  - destruct i; exact (fun _ => I).
  - destruct i; [|apply IHE]. cbn [nth].
    destruct x; try exact (fun _ => I).
    + destruct H as [weak strong]. intro le. split; intros j I.
      * destruct (weak j I) as [eq|lt].
        -- now rewrite <- eq.
        -- right. exact (below _ _ _ le lt).
      * exact (below _ _ _ le (strong j I)).
    + intros le j I. exact (below _ _ _ le (H j I)).
Qed.

Local Definition sound t := forall ctx values marks vs,
  env ctx values -> env marks vs -> scan outer ds arities true ctx marks t = true ->
  safe values vs t.

Theorem scan_sound t : sound t.
Proof.
  induction t using term_forall_list_rect;
    unfold sound in *; intros ctx values marks vs V W H;
    destruct W as [|mark v marks vs ok W]; cbn [scan] in H;
    try discriminate; try solve [apply independent; now rewrite <- (env_length _ _ V)].
  - apply andb_true_iff in H as [T H]. apply abstraction.
    + now rewrite <- (env_length _ _ V).
    + intro x. eapply (IHt2 (Unknown :: ctx) _ []); [constructor; [exact I|exact V]|constructor|exact H].
  - apply andb_true_iff in H as [T H]. apply bind.
    + now rewrite <- (env_length _ _ V).
    + eapply (IHt2 (mark :: ctx)); [constructor; assumption|exact W|exact H].
  - destruct t; try solve [apply independent; now rewrite <- (env_length _ _ V)].
    + apply andb_true_iff in H as [N A]. apply apply_variable.
      * eapply variable_ok; eauto.
      * intros x I.
        destruct (All_In _ _ _ I X) as [IH].
        eapply (IH ctx values []); [assumption|constructor|].
        now apply (proj1 (forallb_forall _ _) A).
    + apply andb_true_iff in H as [A H]. apply apply_lambda.
      * now rewrite <- (env_length _ _ V).
      * intros vs paths. eapply IHt; [exact V|now apply (actuals_ok _ _ _ _ V paths)|exact H].
    + destruct l as [|a [|q [|b [|s [|xs [|extra rest]]]]]];
        try solve [apply independent; now rewrite <- (env_length _ _ V)].
      apply orb_true_iff in H as [free|step].
      * apply independent. rewrite <- (env_length _ _ V).
        cbn [closedn forallb] in *. repeat rewrite andb_true_iff in *. tauto.
      * repeat rewrite andb_true_iff in step.
        destruct step as [[[[ _ ABC] XS] _] [D S]].
        destruct (list_head_cases ds ctx (tConst c u) xs) as [U|(r & st & M)].
        { rewrite U in D. discriminate. }
        destruct (marked_fold_equations _ _ _ _ _ _ a q b s M)
          as (k & inst & decl & code & ind & eq & L & O & Q & C & E & N).
        injection eq as <- <-.
        eapply eliminate; [now rewrite <- (env_length _ _ V)|now rewrite <- (env_length _ _ V)|
          exact L|exact O|exact Q|exact C|exact E| |].
        { intros. now apply reaches_iff. }
        intros li v h t ih P R.
        assert (I : In s [a;q;b;s;xs]) by (cbn; tauto).
        destruct (All_In _ _ _ I X) as [IH].
        eapply (IH ctx values [list_fold_head ds ctx (tConst c u) xs;Unknown;Unknown]);
          [exact V| |exact S].
        constructor; [eapply valid_head; [eapply observe_path; eauto|exact R]|].
        repeat constructor.
    + apply andb_true_iff in H as [A H]. apply apply_fix.
      * now rewrite <- (env_length _ _ V).
      * intros vs paths. eapply IHt; [exact V|now apply (actuals_ok _ _ _ _ V paths)|exact H].
  - apply andb_true_iff in H as [[A B]%andb_true_iff H].
    apply split_case; [now rewrite <- (env_length _ _ V)|now rewrite <- (env_length _ _ V)|].
    intros i br u args fields member P len inc.
    unfold tCaseBrsType in X0.
    pose proof (@All_nth_error _ _ _ _ _ X0 member) as IH.
    eapply (IH (branch_slots ds ci.(ci_ind) i br (observe ds ctx t) ++ ctx)
                 (fields ++ values) []).
    + apply Forall2_app; [|exact V].
      eapply branch_values; [eapply observe_path; eauto|exact len|exact inc].
    + constructor.
    + clear - H member. revert H. replace i with (0 + i) at 1 by reflexivity.
      generalize 0 as start.
      induction l as [|b rest IH] in i, member |- *; intros start checked;
        destruct i; try discriminate.
      * injection member as ->. rewrite Nat.add_0_r.
        now apply andb_true_iff in checked as [checked _].
      * rewrite Nat.add_succ_r. apply (IH i member (S start)).
        now apply andb_true_iff in checked as [_ checked].
  - destruct m as [|d [|d' rest]]; try discriminate. destruct n; [|discriminate].
    repeat rewrite andb_true_iff in H.
    destruct H as [[[[[G T] O] L] inner] inherited].
    assert (args : env (mark :: marks) (v :: vs)) by (constructor; assumption).
    apply helper.
    + rewrite <- (env_length _ _ V). unfold guard. cbn [forallb].
      unfold check_body. rewrite G, T, O. cbn. now rewrite inner.
    + rewrite <- (env_length _ _ args). now apply Nat.eqb_eq.
    + intros self fixed major len size.
      unfold tFixType in X. inversion X as [|? ? [ty body] rest eq]; subst.
      eapply (body (Unknown :: ctx) (self :: values)
        (repeat Unknown d.(B.rarg) ++ [nth d.(B.rarg) (mark :: marks) Unknown])).
      * constructor; [exact I|assumption].
      * apply Forall2_app.
        -- rewrite <- len. clear len. induction fixed; cbn;
             [constructor|constructor; [exact I|assumption]].
        -- constructor; [eapply inherit_valid; eauto|constructor].
      * exact inherited.
Qed.
End Descent.

Definition certified outer ds (defs : B.mfixpoint term) :=
  forall d, In d defs ->
    guarded_definition ds d = true /\ closedn 0 d.(B.dtype) = true /\
    on_major ds d.(B.rarg) d.(B.dbody) = true /\
    forall fixed major, #|fixed| = d.(B.rarg) ->
      safe outer ds (List.rev (map (fun d => d.(B.rarg)) defs)) major []
        (fixed ++ [major]) d.(B.dbody).

Theorem guard_sound outer ds defs :
  guard outer ds defs = true -> certified outer ds defs.
Proof.
  unfold guard. intros [_ all]%andb_true_iff d member.
  apply forallb_forall with (x := d) in all; [|exact member].
  repeat rewrite andb_true_iff in all.
  destruct all as [[[G T] O] H]. split; [exact G|]. split; [exact T|].
  split; [exact O|]. intros fixed major len.
  unfold check_body in H.
  eapply scan_sound; [constructor| |exact H].
  unfold major_arguments. rewrite <- len. apply Forall2_app.
  - clear len. induction fixed; cbn; [constructor|constructor; [exact I|exact IHfixed]].
  - constructor; [|constructor]. split.
    + intros i _. now left.
    + intros i I. contradiction.
Qed.

(** The route exposes whether heads were needed. Both decisions must
    pass the same check, including the complete mutual block. *)
Lemma route_checked outer ds is_cofix defs :
  list_guard_route outer ds is_cofix defs = CasePath \/
  list_guard_route outer ds is_cofix defs = Eliminator ->
  is_cofix = false /\ template_fix_relevance_uniform defs = true /\
  template_structural_fix_guard ds defs = false /\ guard outer ds defs = true.
Proof.
  unfold list_guard_route.
  destruct is_cofix; [cbn; intuition discriminate|].
  destruct (template_fix_relevance_uniform defs); [|intuition discriminate].
  destruct (template_structural_fix_guard ds defs); [intuition discriminate|].
  destruct (guard outer ds defs); [intros _; repeat split|].
  intuition discriminate.
Qed.

Theorem case_path_sound outer ds is_cofix defs :
  list_guard_route outer ds is_cofix defs = CasePath ->
  cases_only outer ds defs = true /\ certified outer ds defs.
Proof.
  intro H. destruct (route_checked _ _ _ _ (or_introl H)) as (-> & U & F & G).
  unfold list_guard_route in H. rewrite U, F, G in H.
  destruct (cases_only outer ds defs); [split; [reflexivity|now apply guard_sound]|discriminate].
Qed.

Theorem eliminator_sound outer ds is_cofix defs :
  list_guard_route outer ds is_cofix defs = Eliminator ->
  is_cofix = false /\ template_fix_relevance_uniform defs = true /\
  template_structural_fix_guard ds defs = false /\ certified outer ds defs.
Proof.
  intro H. destruct (route_checked _ _ _ _ (or_intror H)) as (C & U & F & G).
  split; [exact C|]. split; [exact U|]. split; [exact F|now apply guard_sound].
Qed.

(** Paths to recursive calls in the certified syntax. A list callback
    may visit any cell and receive any accumulated result. A case may
    expose any matching sequence of fields. Both choices overapproximate
    the corresponding constructor computations. *)
Section Calls.
Context (arities : list nat) (child : term).
Inductive invokes : list term -> list term -> term -> Prop :=
| here values n args i x :
    #|values| <= n -> nth_error arities (n - #|values|) = Some i ->
    nth_error args i = Some x -> path values x child ->
    invokes values [] (tApp (tRel n) args)
| argument values n args x :
    In x args -> invokes values [] x ->
    invokes values [] (tApp (tRel n) args)
| in_abstraction values v na ty body :
    invokes (v :: values) [] body ->
    invokes values [] (tLambda na ty body)
| under values v vs na ty body :
    invokes (v :: values) vs body ->
    invokes values (v :: vs) (tLambda na ty body)
| redex values na ty body args vs :
    Forall2 (path values) args vs ->
    invokes values vs (tLambda na ty body) ->
    invokes values [] (tApp (tLambda na ty body) args)
| fix_redex values defs j args vs :
    Forall2 (path values) args vs ->
    invokes values vs (tFix defs j) ->
    invokes values [] (tApp (tFix defs j) args)
| enter_helper values v vs d self fixed major :
    #|fixed| = d.(B.rarg) ->
    within major (nth d.(B.rarg) (v :: vs) v) ->
    invokes (self :: values) (fixed ++ [major]) d.(B.dbody) ->
    invokes values (v :: vs) (tFix [d] 0)
| step values k u a q b s xs v li h t ih :
    path values xs v -> visits li v h t ->
    invokes values [h;t;ih] s ->
    invokes values [] (tApp (tConst k u) [a;q;b;s;xs])
| branch_call values ci p c bs i br u args fields :
    nth_error bs i = Some br ->
    path values c (tApp (tConstruct ci.(ci_ind) i u) args) ->
    #|fields| = #|br.(bcontext)| -> incl fields args ->
    invokes (fields ++ values) [] br.(bbody) ->
    invokes values [] (tCase ci p c bs).

Local Lemma invokes_open values vs t :
  invokes values vs t -> closedn #|values| t <> true.
Proof.
  intro call. induction call; cbn [closedn] in *; intro closed.
  - apply andb_true_iff in closed as [L _]. apply Nat.ltb_lt in L. lia.
  - apply andb_true_iff in closed as [_ A]. apply IHcall.
    now apply (proj1 (forallb_forall _ _) A).
  - apply IHcall. now apply andb_true_iff in closed as [_ closed].
  - apply IHcall. now apply andb_true_iff in closed as [_ closed].
  - apply IHcall. now apply andb_true_iff in closed as [closed _].
  - apply IHcall. now apply andb_true_iff in closed as [closed _].
  - apply IHcall. cbn [forallb test_def] in closed.
    now apply andb_true_iff in closed as [[_ closed]%andb_true_iff _].
  - apply IHcall. cbn [forallb] in closed. repeat rewrite andb_true_iff in closed. tauto.
  - apply andb_true_iff in closed as [_ B].
    apply nth_error_In in H. apply forallb_forall with (x := br) in B; [|exact H].
    apply IHcall. rewrite length_app, H1. exact B.
Qed.

Theorem invokes_smaller outer ds major values vs t :
  safe outer ds arities major values vs t -> invokes values vs t -> smaller child major.
Proof.
  intros cert call. induction call; inversion cert; subst;
    try solve [exfalso; eapply invokes_open; [econstructor; eauto|eassumption]].
  all: try solve [apply IHcall; eauto 9].
  - destruct H6 as [lt|[[outside _]|(j & y & N & Y & _ & S)]].
    + lia.
    + congruence.
    + rewrite H0 in N. injection N as <-. rewrite H1 in Y.
      injection Y as <-. now apply S.
Qed.
End Calls.

(** The relation allows the caller and callee to change at every step
    in a mutual block. Only the major value is needed as a measure. *)
Definition block_call (defs : B.mfixpoint term) (child major : term) :=
  exists d fixed, In d defs /\ #|fixed| = d.(B.rarg) /\
    invokes (List.rev (map (fun d => d.(B.rarg)) defs)) child []
      (fixed ++ [major]) d.(B.dbody).

Theorem guard_decreases outer ds defs :
  guard outer ds defs = true ->
  forall child major, block_call defs child major -> smaller child major.
Proof.
  intro check. pose proof (guard_sound _ _ _ check) as cert.
  intros child major (d & fixed & mem & len & call).
  destruct (cert d mem) as (_ & _ & _ & body).
  exact (invokes_smaller _ _ _ _ _ _ _ _ (body fixed major len) call).
Qed.

(** Accessibility is required only at the given major. No global
    termination hypothesis about arbitrary Template applications is
    needed. In particular, results may have unbounded constructor size. *)
Theorem guard_accessible outer ds defs major :
  guard outer ds defs = true ->
  Acc child_of major -> Acc (block_call defs) major.
Proof.
  intros G A. eapply (Acc_incl term _ smaller).
  - exact (guard_decreases _ _ _ G).
  - now apply Acc_clos_trans.
Qed.

Hypothesis wf : well_founded child_of.

Theorem guard_well_founded outer ds defs :
  guard outer ds defs = true -> well_founded (block_call defs).
Proof. intros G major. exact (guard_accessible _ _ _ _ G (wf major)). Qed.

(** Every re-entry of a local helper preserves the bound needed by
    [enter_helper]. The helper and the enclosing block use different
    decreasing arguments, even when they have the same arity. *)
Inductive reenters (d : B.def term) (first : term) : term -> Prop :=
| initial : reenters d first first
| again major child : reenters d first major -> block_call [d] child major ->
    reenters d first child.

Lemma reentry_bound outer ds d first major :
  guard outer ds [d] = true ->
  reenters d first major -> within major first.
Proof.
  intros G steps. induction steps as [|major child _ IH call]; [now left|].
  destruct call as (e & fixed & [eq|absurd] & len & call); [subst e|contradiction].
  destruct (guard_sound _ _ _ G d (or_introl eq_refl)) as (_ & _ & _ & body).
  pose proof (invokes_smaller _ _ _ _ _ _ _ _ (body fixed major len) call) as lt.
  right. exact (inside _ _ _ lt IH).
Qed.

Theorem helper_sound outer ds arities root values v vs d :
  safe outer ds arities root values (v :: vs) (tFix [d] 0) ->
  well_founded (block_call [d]) /\
  forall self fixed major, #|fixed| = d.(B.rarg) ->
    reenters d (nth d.(B.rarg) (v :: vs) v) major ->
    safe outer ds arities root (self :: values) (fixed ++ [major]) d.(B.dbody).
Proof.
  intro H. inversion H; subst. split.
  - eapply guard_well_founded; eassumption.
  - intros. eauto using reentry_bound.
Qed.

Theorem helper_accessible outer ds arities root values v vs d :
  safe outer ds arities root values (v :: vs) (tFix [d] 0) ->
  Acc child_of (nth d.(B.rarg) (v :: vs) v) ->
  forall major, reenters d (nth d.(B.rarg) (v :: vs) v) major ->
    Acc (block_call [d]) major.
Proof.
  intros H A major R. inversion H; subst.
  induction R as [|m x _ IH step].
  - eapply guard_accessible; eassumption.
  - eapply Acc_inv; [exact IH|exact step].
Qed.

End Values.

(** With just ordinary constructor edges the original numeric measure
    discharges accessibility for every value. *)
Definition no_results (_ : term) (_ : nat) (_ : term) := False.

Theorem constructor_well_founded : well_founded (child_of no_results).
Proof.
  eapply (well_founded_lt_compat _ weight).
  intros x v edge. destruct edge.
  - now apply ListGuard.field_smaller.
  - contradiction.
Qed.

Corollary ordinary_guard_well_founded outer ds defs :
  guard outer ds defs = true -> well_founded (block_call no_results defs).
Proof. apply (guard_well_founded no_results constructor_well_founded). Qed.

(** The actual Template entry point also checks the independent
    well-formedness restrictions. A success outside the original PCUIC
    guard has to carry the whole-block descent certificate. *)
Theorem recursive_guard_sound univs udecl retro ds co gamma defs :
  @template_recursive_guard list_template_guard univs udecl retro ds co gamma defs = true ->
  co = false /\ template_fix_relevance_uniform defs = true /\
  direct_wf_fixpoint ds defs = true /\
  (@template_recursive_guard structural_template_guard univs udecl retro ds false gamma defs = true \/
   (template_structural_fix_guard ds defs = false /\
    (forall result, certified result #|gamma| ds defs) /\
    well_founded (block_call no_results defs) /\
    forall result major, Acc (child_of result) major -> Acc (block_call result defs) major)).
Proof.
  unfold template_recursive_guard.
  intros [decision wf]%andb_true_iff.
  change ((match list_guard_route #|gamma| ds co defs with
           | Rejected => false | _ => true end) = true) in decision.
  unfold list_guard_route in decision.
  destruct co; [discriminate|].
  destruct (template_fix_relevance_uniform defs) eqn:U; [|discriminate].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact wf|].
  destruct (template_structural_fix_guard ds defs) eqn:F.
  - left. change (template_fix_relevance_uniform defs && template_structural_fix_guard ds defs &&
        direct_wf_fixpoint ds defs = true).
    now rewrite U, F, wf.
  - right. destruct (guard #|gamma| ds defs) eqn:G; [|discriminate].
    split; [reflexivity|]. split; [intro result; now apply guard_sound|].
    split; [exact (ordinary_guard_well_founded _ _ _ G)|].
    intros result major. exact (guard_accessible result _ _ _ _ G).
Qed.

End DirectListSoundness.
