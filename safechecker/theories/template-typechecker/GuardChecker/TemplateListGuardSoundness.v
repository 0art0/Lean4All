(* Distributed under the terms of the MIT license. *)
(** Local soundness of the step rule on constructor values. The enclosing
    guard must justify its observation of the scrutinee. *)
From Stdlib Require Import List Bool Lia Arith.Wf_nat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversion
  TemplateConversionDeltaHeights TemplateBetaSpine.
From MetaRocq.SafeChecker.GuardChecker Require Import
  TemplateNestedStructuralGuard TemplateListEliminationSoundness.
From MetaRocq.Export Require LeanTranslate LeanQuotient.
Import ListNotations TemplateDeltaHeights ListElimination.
Set Default Goal Selector "!".

Module ListGuard.

(** Count the constructor tree of a value. This measure is used after
    evaluation of the major argument, never on a variable naming it. *)
Fixpoint weight (v : term) : nat :=
  match v with
  | tApp (tConstruct _ _ _) args =>
      S (fold_right (fun a n => weight a + n) 0 args)
  | _ => 1
  end.

Definition smaller := ltof term weight.

Definition cell ind u A h t := tApp (tConstruct ind 1 u) [A; h; t].

(** An arbitrary finite prefix, including the first cell. No normality
    or termination of the rest of the spine is assumed. *)
Inductive visits (ind : inductive) : term -> term -> term -> Prop :=
| first u A h t : visits ind (cell ind u A h t) h t
| later u A x xs h t : visits ind xs h t -> visits ind (cell ind u A x xs) h t.

Lemma visit_smaller ind v h t :
  visits ind v h t -> smaller h v /\ smaller t v.
Proof.
  unfold smaller, ltof. intro V. induction V; cbn [cell weight fold_right]; lia.
Qed.

(** [at_cell] records the actual fix/beta/iota computation at the
    selected cell. The IH is the same normalized fixpoint on its tail. *)
Definition at_cell fn ind A Q base step v h t :=
  exists defs unfolded ci p nilb consb,
    fn = tFix defs 0 /\
    template_unfold false defs 0 = Some (4, unfolded) /\
    beta_apply unfolded [A; Q; base; step; v] = tCase ci p v [nilb; consb] /\
    ci.(ci_ind) = ind /\ ci.(ci_npar) = 1 /\ #|consb.(bcontext)| = 2 /\
    Ast.subst [t; h] 0 consb.(bbody) =
      mkApps (norm step) [h; t;
        mkApps (norm fn) [norm A; norm Q; norm base; norm step; t]].

Inductive reaches (ind : inductive) :
    term -> term -> term -> term -> term -> term -> term -> term -> Prop :=
| enter fn A Q b s u e h t :
    at_cell fn ind A Q b s (cell ind u e h t) h t ->
    reaches ind fn A Q b s (cell ind u e h t) h t
| follow fn A Q b s u e x xs h t :
    at_cell fn ind A Q b s (cell ind u e x xs) x xs ->
    reaches ind (norm fn) (norm A) (norm Q) (norm b) (norm s) xs h t ->
    reaches ind fn A Q b s (cell ind u e x xs) h t.

Local Lemma step_at fn ind A Q b s v h t :
  equations fn ind A Q b s -> at_cell fn ind A Q b s v h t.
Proof.
  intro E. destruct (E v) as
    (defs & unfolded & ci & p & nilb & consb & fixeq & unfold_eq & red &
     name & npars & _ & fields & _ & cons_eq).
  exists defs, unfolded, ci, p, nilb, consb. repeat split; auto.
Qed.

Theorem reaches_iff ind fn A Q b s v h t :
  equations fn ind A Q b s ->
  equations (norm fn) ind (norm A) (norm Q) (norm b) (norm s) ->
  (reaches ind fn A Q b s v h t <-> visits ind v h t).
Proof.
  intros E N. split.
  - intro R. clear E N. induction R; [constructor|now apply later].
  - intro V. induction V in fn, A, Q, b, s, E, N |- *.
    + apply enter, step_at, E.
    + apply follow; [now apply step_at|].
      apply IHV; [exact N|]. unfold norm. rewrite !beta_norm_idem. exact N.
Qed.

(** A semantic interpretation of the ordinary subterm marks. The
    enclosing call of each origin supplies its own major value. *)
Definition valid (major : nat -> term) (slot : guard_slot) (v : term) :=
  match slot with
  | Subterm roots strict =>
      (forall i, In i roots -> weight v <= weight (major i)) /\
      (forall i, In i strict -> smaller v (major i))
  | _ => True
  end.

Lemma callback_checked ds depth ctx pending f A Q b xs n m k a c e code :
  check_nested_using true ds depth ctx pending (tApp f
    [A; Q; b; tLambda n a (tLambda m c (tLambda k e code)); xs]) = true ->
  check_nested_using true ds depth
    (Unknown :: Unknown :: list_fold_head ds ctx f xs :: ctx) [] code = true.
Proof.
  cbn [check_nested_using].
  rewrite !andb_true_iff. tauto.
Qed.

Lemma list_head_cases ds ctx f xs :
  list_fold_head ds ctx f xs = Unknown \/
  exists roots strict, list_fold_head ds ctx f xs = Subterm roots strict.
Proof.
  unfold list_fold_head. destruct f; try now left.
  repeat match goal with
    | |- context [match ?v with _ => _ end] =>
      destruct v; try now left
  end.
  unfold list_fields.
  repeat match goal with
    | |- context [match ?v with _ => _ end] =>
      destruct v; try now left
  end.
  right. eauto.
Qed.

Lemma valid_head ds ctx f xs major v ind h t :
  valid major (observe ds ctx xs) v ->
  visits ind v h t ->
  valid major (list_fold_head ds ctx f xs) h.
Proof.
  intros input visit.
  destruct (list_head_cases ds ctx f xs) as [-> | (roots & strict & marked)].
  - exact I.
  - rewrite marked.
    destruct (list_fold_head_origin _ _ _ _ _ _ marked)
      as (parents & children & obs & -> & ->).
    rewrite obs in input. destruct input as [weak strong].
    destruct (visit_smaller _ _ _ _ visit) as [lt _].
    split; [intros i H; contradiction|].
    intros i member. apply in_app_iff in member as [p|c].
    + specialize (weak i p). unfold smaller, ltof in *. lia.
    + specialize (strong i c). unfold smaller, ltof in *. lia.
Qed.

(** The two new unknowns are the IH and the tail. Thus the assertion
    holds for an arbitrary computed IH, regardless of its size. *)
Theorem list_step_sound ds depth ctx pending f A Q b xs n m k a c e code major v :
  let step := tLambda n a (tLambda m c (tLambda k e code)) in
  let slot := list_fold_head ds ctx f xs in
  check_nested_using true ds depth ctx pending (tApp f [A; Q; b; step; xs]) = true ->
  valid major (observe ds ctx xs) v ->
  check_nested_using true ds depth (Unknown :: Unknown :: slot :: ctx) [] code = true /\
  (slot = Unknown \/
   exists name u decl body ind,
     f = tConst name u /\ staged_completed_lookup ds name = Some (E.ConstantDecl decl) /\
     decl.(E.cst_opaque) = false /\ decl.(E.cst_quot) = None /\
     decl.(E.cst_body) = Some body /\
     equations (shared_instance u body) ind A Q b step /\
     forall h t,
       (reaches ind (shared_instance u body) A Q b step v h t <-> visits ind v h t) /\
       (visits ind v h t ->
        forall ih values, List.Forall2 (valid major) ctx values ->
          List.Forall2 (valid major) (Unknown :: Unknown :: slot :: ctx)
                                    (ih :: t :: h :: values))).
Proof.
  intros step slot checked input.
  split; [exact (callback_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)|].
  destruct (list_head_cases ds ctx f xs) as [unknown | (roots & strict & marked)].
  - now left.
  - right. destruct (marked_fold_equations _ _ _ _ _ _ A Q b step marked)
      as (name & u & decl & body & ind & ref & lookup & opaque & quot & defn & E & N).
    exists name, u, decl, body, ind.
    split; [exact ref|]. split; [exact lookup|]. split; [exact opaque|].
    split; [exact quot|]. split; [exact defn|]. split; [exact E|].
    intros h t. split; [now apply reaches_iff|].
    intros V ih values ok.
    constructor; [exact I|]. constructor; [exact I|].
    constructor; [exact (valid_head _ _ _ _ _ _ _ _ _ input V)|exact ok].
Qed.

(** A recursive reference verified with these pending arguments
    selects a strictly smaller value at its declared position. *)
Theorem checked_call_smaller ds depth ctx pending n origin arg major values :
  nth n ctx Unknown = Recursive origin arg ->
  check_nested_using true ds depth ctx pending (tRel n) = true ->
  List.Forall2 (valid major) pending values ->
  exists v, nth_error values arg = Some v /\ smaller v (major origin).
Proof.
  intros ref ok args. cbn in ok. rewrite ref in ok.
  clear ref. induction args in arg, ok |- *.
  - destruct arg; discriminate.
  - destruct arg as [|arg]; [|now apply IHargs].
    cbn [nth] in ok. destruct x; try discriminate.
    apply existsb_exists in ok as [i [mem eq]].
    apply Nat.eqb_eq in eq. subst i.
    exists y. split; [reflexivity|]. exact (proj2 H origin mem).
Qed.

(** In particular, if the recursive argument is one of the three
    callback variables, the accepted call must select the head. This
    derives descent directly from the executable check, without
    assuming that the pending argument slots are valid. *)
Theorem callback_call_smaller ds depth ctx f xs major v ind h t
    n origin arg args j :
  let scope := Unknown :: Unknown :: list_fold_head ds ctx f xs :: ctx in
  nth n scope Unknown = Recursive origin arg ->
  check_nested_using true ds depth scope [] (tApp (tRel n) args) = true ->
  nth_error args arg = Some (tRel j) -> j < 3 ->
  valid major (observe ds ctx xs) v -> visits ind v h t ->
  j = 2 /\ smaller h (major origin).
Proof.
  intros scope ref checked selected bound input visit.
  cbn [check_nested_using] in checked.
  apply andb_true_iff in checked as [_ call].
  rewrite ref, List.app_nil_r in call.
  apply (f_equal (option_map (fun x => value (observe ds scope x)))) in selected.
  rewrite <- nth_error_map in selected.
  apply nth_error_nth with (d := Unknown) in selected.
  rewrite selected in call.
  destruct j as [|[|[|j]]]; [discriminate|discriminate| |lia].
  split; [reflexivity|].
  change (descends origin (value (list_fold_head ds ctx f xs)) = true) in call.
  pose proof (valid_head ds ctx f xs major v ind h t input visit) as valid_h.
  destruct (list_fold_head ds ctx f xs); try discriminate.
  apply existsb_exists in call as [i [mem eq]].
  apply Nat.eqb_eq in eq. subst i. exact (proj2 valid_h origin mem).
Qed.

(** Compute open branch results along a finite constructor spine. We
    evaluate the recursive result before contracting the callback. This
    describes just the list eliminator, leaving computation inside a
    user-supplied minor untouched. *)
Inductive runs (ind : inductive) :
    term -> term -> term -> term -> term -> term -> term -> Prop :=
| finish fn A Q b s u e defs unfolded ci p nilb consb :
    fn = tFix defs 0 ->
    template_unfold false defs 0 = Some (4, unfolded) ->
    let v := tApp (tConstruct ind 0 u) [e] in
    beta_apply unfolded [A; Q; b; s; v] = tCase ci p v [nilb; consb] ->
    ci.(ci_ind) = ind -> ci.(ci_npar) = 1 -> nilb.(bcontext) = [] ->
    runs ind fn A Q b s v nilb.(bbody)
| compute_cell fn A Q b s u e h t ih :
    at_cell fn ind A Q b s (cell ind u e h t) h t ->
    runs ind (norm fn) (norm A) (norm Q) (norm b) (norm s) t ih ->
    runs ind fn A Q b s (cell ind u e h t)
      (beta_apply (norm s) [h; t; ih]).

(** The result of the open computation is unique. In particular the
    finite-spine theorem below characterizes every [runs] derivation. *)
Lemma runs_unique ind fn A Q b s v result :
  runs ind fn A Q b s v result ->
  forall other, runs ind fn A Q b s v other -> other = result.
Proof.
  intro run. induction run; intros other alt; inversion alt; subst.
  - subst v v1. congruence.
  - now rewrite (IHrun ih0 ltac:(assumption)).
Qed.

Fixpoint spine ind u e (xs : list term) :=
  match xs with
  | [] => tApp (tConstruct ind 0 u) [e]
  | h :: rest => cell ind u e h (spine ind u e rest)
  end.

(** Interpretation of the original contracted minor with only its final
    recursive argument evaluated. Neither [fn] nor the generated callback
    occurs here. The other free variables stay in their open context. *)
Fixpoint open_rules ind u e base minor args (xs : list term) :=
  match xs with
  | [] => norm base
  | h :: rest =>
    let t := spine ind u e rest in
    mkApps (Ast.subst [norm t; norm h] 0 (mkApps (tRel minor) args))
      [open_rules ind u e base minor args rest]
  end.

Lemma run_spine ind u e base minor args xs fn A Q b step :
  equations fn ind A Q b step ->
  equations (norm fn) ind (norm A) (norm Q) (norm b) (norm step) ->
  norm b = norm base ->
  (forall h t ih, beta_apply (norm step) [h; t; ih] =
     mkApps (Ast.subst [norm t; norm h] 0 (mkApps (tRel minor) args)) [ih]) ->
  runs ind fn A Q b step (spine ind u e xs)
    (open_rules ind u e base minor args xs).
Proof.
  induction xs as [|h xs IH] in fn, A, Q, b, step |- *; intros E N nil_eq cons_eq.
  - destruct (E (spine ind u e [])) as
      (defs & unfolded & ci & p & nilb & consb & fixeq & unfold_eq & red &
       name & npars & fields & _ & result & _).
    cbn [open_rules]. rewrite <- nil_eq, <- result.
    eapply finish; eassumption.
  - cbn [open_rules spine]. rewrite <- cons_eq.
    apply compute_cell; [now apply step_at|].
    apply IH; [exact N| | |].
    + unfold norm. rewrite !beta_norm_idem. exact N.
    + unfold norm. rewrite beta_norm_idem. exact nil_eq.
    + unfold norm. rewrite beta_norm_idem. exact cons_eq.
Qed.

Theorem list_rec_plan_runs self own ds result branches elem ty s args body ind br u :
  LeanTranslate.list_rec_plan self own ds result branches elem ty = Some (s, args) ->
  list_fold_case body = Some (ind, br) ->
  exists nilb consb motive step minor prefix call inst,
    branches = [nilb; consb] /\
    args = [elem; motive; bbody nilb; step; tRel 0] /\
    LeanQuotient.deapp (bbody consb) = (tRel minor, prefix ++ [call]) /\
    Instance.eqb inst own = true /\
    LeanQuotient.deapp call = (tConst self inst,
      LeanQuotient.vars (#|ds| - 1) (#|ds| - 1 + 3) ++ [tRel 0]) /\
    forall us xs,
      runs ind (shared_instance u body) elem motive (bbody nilb) step
        (spine ind us elem xs) (open_rules ind us elem (bbody nilb) minor prefix xs).
Proof.
  intros plan fold.
  destruct (list_rec_plan_sound _ _ _ _ _ _ _ _ _ plan) as
    (nilb & consb & motive & step & minor & prefix & call & inst &
     branches_eq & args_eq & deapp_eq & levels & tail & replay).
  exists nilb, consb, motive, step, minor, prefix, call, inst.
  split; [exact branches_eq|]. split; [exact args_eq|]. split; [exact deapp_eq|].
  split; [exact levels|]. split; [exact tail|].
  intros us xs.
  destruct (list_fold_equations _ _ _ u elem motive (bbody nilb) step fold) as [E N].
  apply run_spine; [exact E|exact N|reflexivity|].
  intros h t. exact (proj1 (replay h t)).
Qed.

(** Discharge the premise on [observe] for a major obtained from an
    enclosing constructor, including through record projections. *)

Local Lemma strict_valid major slot parent child ty :
  valid major slot parent -> smaller child parent ->
  valid major (field_slot slot ty) child.
Proof.
  unfold field_slot. destruct slot; cbn [strict_slot]; try exact (fun _ _ => I).
  destruct (field_arity ty); [|exact (fun _ _ => I)].
  intros [weak strong] lt. split; [intros i H; contradiction|].
  intros i member. apply in_app_iff in member as [p|c].
  - specialize (weak i p). unfold smaller, ltof in *. lia.
  - specialize (strong i c). unfold smaller, ltof in *. lia.
Qed.

Lemma field_smaller ind ctor u args x :
  In x args -> smaller x (tApp (tConstruct ind ctor u) args).
Proof.
  unfold smaller, ltof. cbn [weight]. induction args as [|a args IH].
  - contradiction.
  - intros [->|mem]; cbn [fold_right]; [lia|specialize (IH mem); lia].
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
      eapply strict_valid; [exact source|]. apply field_smaller, inc. now left.
    + apply IH; [now injection eq|].
      intros t mem. apply inc. now right.
Qed.

(** Value paths used for list arguments. Functional applications
    require a separate semantic condition and are excluded here. *)
Inductive path : list term -> term -> term -> Prop :=
| variable values i x : nth_error values i = Some x -> path values (tRel i) x
| cast values t kind ty x : path values t x -> path values (tCast t kind ty) x
| local_value values name t ty b x y :
    path values t x -> path (x :: values) b y ->
    path values (tLetIn name t ty b) y
| project values t p u args x :
    path values t (tApp (tConstruct p.(proj_ind) 0 u) args) ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some x ->
    path values (tProj p t) x.

Theorem observe_path ds major ctx values t x :
  Forall2 (valid major) ctx values -> path values t x ->
  valid major (observe ds ctx t) x.
Proof.
  intros env access. induction access in ctx, env |- *; cbn [observe].
  - induction env in i, H |- *.
    + destruct i; discriminate.
    + destruct i; [now injection H as <-|now apply IHenv].
  - now apply IHaccess.
  - apply IHaccess2. constructor; [|exact env].
    specialize (IHaccess1 _ env). destruct (observe ds ctx t); exact IHaccess1.
  - destruct (known_field ds p); [|exact I].
    eapply strict_valid; [now apply IHaccess|].
    apply field_smaller. now eapply nth_error_In.
Qed.

(** In a branch of the enclosing fixpoint the initial mark is justified
    by the actual major. Compose field binding, observation of the list,
    the fold computation and the recursive-call check. *)
Theorem branch_callback_smaller ds depth ctx values major ind ctor u args br
    f xs v li h t n origin arg actuals j :
  let fields := branch_slots ds ind ctor br (Subterm [origin] []) in
  let scope := fields ++ ctx in
  let callback := Unknown :: Unknown :: list_fold_head ds scope f xs :: scope in
  major origin = tApp (tConstruct ind ctor u) args ->
  Forall2 (valid major) ctx values ->
  forall bound,
  #|bound| = #|br.(bcontext)| -> incl bound args ->
  path (bound ++ values) xs v -> visits li v h t ->
  nth n callback Unknown = Recursive origin arg ->
  check_nested_using true ds depth callback [] (tApp (tRel n) actuals) = true ->
  nth_error actuals arg = Some (tRel j) -> j < 3 ->
  j = 2 /\ smaller h (major origin).
Proof.
  intros fields scope callback maj env bound len inc access visit ref ok selected index.
  eapply callback_call_smaller;
    [exact ref|exact ok|exact selected|exact index| |exact visit].
  eapply observe_path; [|exact access].
  apply Forall2_app; [|exact env].
  eapply (branch_values _ _ _ _ u); [|exact len|exact inc].
  change (valid major (Subterm [origin] []) (tApp (tConstruct ind ctor u) args)).
  rewrite <- maj. split.
  - intros i [<-|no]; [apply Nat.le_refl|contradiction].
  - intros i no. contradiction.
Qed.

(** In the generated step the recursive application is a minor argument.
    Even a five-argument minor checks application arguments with no
    pending slots, since only a lambda can be a special step. *)
Local Lemma minor_argument ds depth ctx fn args callee actuals :
  check_nested_using true ds depth ctx [] (tApp fn args) = true ->
  In (tApp callee actuals) args ->
  check_nested_using true ds depth ctx [] (tApp callee actuals) = true.
Proof.
  intro checked. cbn [check_nested_using] in checked.
  apply andb_true_iff in checked as [checks _]. intro mem.
  destruct args as [|a [|b [|c [|d [|e [|f rest]]]]]];
    try solve [apply forallb_forall with (x := tApp callee actuals) in checks; assumption].
  repeat rewrite andb_true_iff in checks. cbn [In] in mem.
  destruct mem as [->|[->|[->|[->|[->|[]]]]]]; tauto.
Qed.

(** Start at the entire checked fold. A recursive call supplied to the
    minor can use any path through the callback environment as its major.
    Its value must be smaller for every IH, even one larger than the
    enclosing major. *)
Theorem fold_call_smaller ds depth ctx values pending f A Q base xs
    k l m a b c minor args n actuals origin arg selected
    major v ind h t ih child :
  let step := tLambda k a (tLambda l b (tLambda m c (tApp minor args))) in
  let scope := Unknown :: Unknown :: list_fold_head ds ctx f xs :: ctx in
  check_nested_using true ds depth ctx pending (tApp f [A; Q; base; step; xs]) = true ->
  Forall2 (valid major) ctx values -> path values xs v -> visits ind v h t ->
  In (tApp (tRel n) actuals) args ->
  nth n scope Unknown = Recursive origin arg ->
  nth_error actuals arg = Some selected ->
  path (ih :: t :: h :: values) selected child ->
  smaller child (major origin).
Proof.
  intros step scope fold env access visit member ref index select.
  pose proof (callback_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fold) as callback.
  pose proof (minor_argument ds depth scope _ _ _ _ callback member) as call.
  cbn [check_nested_using] in call.
  apply andb_true_iff in call as [_ call].
  rewrite ref, List.app_nil_r in call.
  apply (f_equal (option_map (fun x => value (observe ds scope x)))) in index.
  rewrite <- nth_error_map in index.
  apply nth_error_nth with (d := Unknown) in index.
  rewrite index in call.
  assert (bound : Forall2 (valid major) scope (ih :: t :: h :: values)).
  { constructor; [exact I|]. constructor; [exact I|]. constructor; [|exact env].
    eapply valid_head; [eapply observe_path; [exact env|exact access]|exact visit]. }
  pose proof (observe_path ds _ _ _ _ _ bound select) as ok.
  destruct (observe ds scope selected); try discriminate.
  apply existsb_exists in call as [i [mem eq]].
  apply Nat.eqb_eq in eq. subst i. exact (proj2 ok origin mem).
Qed.
End ListGuard.
