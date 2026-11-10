(* Distributed under the terms of the MIT license. *)
(** * Route (b1): an explicit compiler for MVP nested sources

    [mvp_compile Σ kn target md] compiles a nested source block [md] (named
    [kn], declared after [Σ]) into the mutual target block of
    [NestedMutualDeclarations.v], named [target]:

    - every source body becomes an original body; its fields are renamed
      [kn ↦ target];
    - every distinct nested occurrence [tInd (C,i) u args] of the source
      (the arguments lowered to the parameter context and renamed) gets one
      copy of every body of the container [C]; the occurrence becomes a
      reference to the copy of body [i];
    - a copy field is the container field with the container parameters
      replaced by the occurrence arguments ([subst (List.rev args) q]),
      recursive container references becoming copy references
      ([mvp_classify] mirrors [ModelNestedBlockRealization.classify_field]).

    No reduction, no typing: the compiler is a total function.  Its
    correctness with respect to the M5 certificate [nested_copy_certb] and
    [nested_mvp_targetb] is proved in [NestedMvpCompileCorrect.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From Stdlib Require Import ssreflect ssrbool.

(** The canonical parameter references at depth [depth] (as
    [ModelNestedContainerRealization.container_args]). *)
Definition mvp_params_at (n depth : nat) : list term := map (fun p => tRel (depth + (n - S p))) (seq 0 n).

(** A small, functor-free sufficient condition for model well-scopedness
    ([wfm (fun _ => true) k], see [mvp_wf_wfm]): used for the closed
    domain of a β-field. *)
Fixpoint mvp_wf (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => mvp_wf k A && mvp_wf (S k) B
  | tInd _ _ args => forallb (mvp_wf k) args
  | _ => false
  end.

(** G6 (A): a recognised β-field.  After substitution of a lambda key
    argument [fun _ : A => tInd (target, j) ...] for a container parameter
    [P], a field [Π ȳ. P x] becomes a product spine ending in a β-redex
    whose lambda body is a [target] reference; [mvp_beta] returns its
    β-reduct [Π ȳ. tInd (target, j) ...].  Nothing else is reduced: keys
    without lambda arguments never mention [target] under a lambda. *)
Fixpoint mvp_beta1 (target : kername) (t : term) : option term :=
  match t with
  | tProd na s1 s2 B T => option_map (tProd na s1 s2 B) (mvp_beta1 target T)
  | tApp _ _ _ _ _ (tLambda _ _ _ _ _ (tInd ind u pars)) x =>
    if ind.(inductive_mind) == target then Some (subst1 x 0 (tInd ind u pars)) else None
  | _ => None
  end.

(** G7c-3: multi-argument β-fields.  After substitution of a lambda
    telescope key argument [fun x1 .. xn => tInd (target, j) ...] a field
    [Π ȳ. P a1 .. an] ends in an application spine of [n] arguments whose
    head is a telescope of exactly [n] lambdas over a [target] reference;
    [mvp_beta] returns [Π ȳ. (tInd (target, j) ...){an .. a1}].
    [mvp_app_spine t acc] is the head of [t] and its applications
    (codomain sort, domain, argument), innermost first, before [acc];
    [mvp_lam_body n t] is the body of [t] under [n] lambdas.  The
    single-argument [mvp_beta1] (the pre-G7c-3 [mvp_beta]) is the case
    [n = 1] ([mvp_beta_of1]). *)
Fixpoint mvp_app_spine (t : term) (acc : list ((sort × term) × term)) : term × list ((sort × term) × term) :=
  match t with
  | tApp _ _ sB A _ f x => mvp_app_spine f ((sB, A, x) :: acc)
  | _ => (t, acc)
  end.

Fixpoint mvp_lam_body (n : nat) (t : term) : option term :=
  match n with
  | 0 => Some t
  | S n => match t with tLambda _ _ _ _ _ b => mvp_lam_body n b | _ => None end
  end.

Definition mvp_head (t : term) : term := (mvp_app_spine t []).1.
Definition mvp_args (t : term) : list ((sort × term) × term) := (mvp_app_spine t []).2.
(** The simultaneous substitution of the arguments of a spine. *)
Definition mvp_args_subst (args : list ((sort × term) × term)) : list term := List.rev (map snd args).

(** The β-step before E2 stage 3 (the body of the telescope is the block
    itself); kept as a reference, see [mvp_beta_of_s2]. *)
Definition mvp_beta_leaf_s2 (target : kername) (t : term) : option term :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some (tInd ind u pars) =>
    if ind.(inductive_mind) == target then Some (subst (mvp_args_subst (mvp_args t)) 0 (tInd ind u pars)) else None
  | _ => None
  end.

Fixpoint mvp_beta_s2 (target : kername) (t : term) : option term :=
  match t with
  | tProd na s1 s2 B T => option_map (tProd na s1 s2 B) (mvp_beta_s2 target T)
  | tApp _ _ _ _ _ _ _ => mvp_beta_leaf_s2 target t
  | _ => None
  end.

(** E2 stage 3 (K1): the body of the telescope is the block under outer
    lifts, [fun x1 .. xn => tUp b a (tInd (target, j) ...)]; the β-step drops
    the lifts, the reduct is the bare occurrence (typed at the source sort
    [b] of the innermost lift, [mvp_beta_src]). *)
Definition mvp_beta_leaf (target : kername) (t : term) : option term :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some b =>
    match mvp_strip_up b with
    | tInd ind u pars =>
      if ind.(inductive_mind) == target then Some (subst (mvp_args_subst (mvp_args t)) 0 (tInd ind u pars)) else None
    | _ => None
    end
  | None => None
  end.

Fixpoint mvp_beta (target : kername) (t : term) : option term :=
  match t with
  | tProd na s1 s2 B T => option_map (tProd na s1 s2 B) (mvp_beta target T)
  | tApp _ _ _ _ _ _ _ => mvp_beta_leaf target t
  | _ => None
  end.

(** The sort of the reduct of a β-field whose key body is lifted: only for
    an application at top level (no product above it). *)
Definition mvp_beta_src (target : kername) (t : term) : option sort :=
  match t with
  | tApp _ _ _ _ _ _ _ =>
    match mvp_lam_body #|mvp_args t| (mvp_head t) with
    | Some b =>
      match mvp_strip_up b with
      | tInd ind _ _ => if ind.(inductive_mind) == target then mvp_up_src b else None
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.

Lemma mvp_beta_leaf_of_s2 target t t' : mvp_beta_leaf_s2 target t = Some t' -> mvp_beta_leaf target t = Some t'.
Proof.
  rewrite /mvp_beta_leaf_s2 /mvp_beta_leaf. destruct (mvp_lam_body _ _) as [[]|]; try discriminate.
  cbn [mvp_strip_up]. exact id.
Qed.

Lemma mvp_beta_of_s2 target t t' : mvp_beta_s2 target t = Some t' -> mvp_beta target t = Some t'.
Proof.
  induction t in t' |- *; try discriminate.
  - cbn. destruct (mvp_beta_s2 target t2) as [b|]; [|discriminate]. intros e. rewrite (IHt2 b eq_refl). exact e.
  - cbn [mvp_beta_s2 mvp_beta]. apply mvp_beta_leaf_of_s2.
Qed.

Lemma mvp_beta_s2_of1 target t t' : mvp_beta1 target t = Some t' -> mvp_beta_s2 target t = Some t'.
Proof.
  induction t in t' |- *; try discriminate.
  - cbn. destruct (mvp_beta1 target t2) as [b|]; [|discriminate]. intros e. rewrite (IHt2 b eq_refl). exact e.
  - cbn [mvp_beta1]. destruct t3; try discriminate. destruct t3_3; try discriminate. intros e. exact e.
Qed.

Lemma mvp_beta_of1 target t t' : mvp_beta1 target t = Some t' -> mvp_beta target t = Some t'.
Proof. intros h. exact (mvp_beta_of_s2 _ _ _ (mvp_beta_s2_of1 _ _ _ h)). Qed.

(** A lifted β-field is one of the new β-step only. *)
Lemma mvp_beta_src_some target t s : mvp_beta_src target t = Some s ->
  mvp_beta_s2 target t = None /\ exists t', mvp_beta target t = Some t'.
Proof.
  destruct t; try discriminate. cbn [mvp_beta_src mvp_beta_s2 mvp_beta]. rewrite /mvp_beta_leaf_s2 /mvp_beta_leaf.
  destruct (mvp_lam_body _ _) as [b|]; [|discriminate].
  destruct b; try discriminate.
  - cbn [mvp_strip_up]. destruct (mvp_strip_up b) eqn:eb; try discriminate.
    destruct (inductive_mind ind == target); [|discriminate]. intros _. split; [reflexivity|]. by eexists.
  - cbn [mvp_strip_up mvp_up_src]. by destruct (inductive_mind ind == target).
Qed.

Lemma mvp_beta_src_none_s2 target t : mvp_beta_s2 target t = None -> mvp_beta_src target t = None ->
  match t with tProd _ _ _ _ _ => True | _ => mvp_beta target t = None end.
Proof.
  destruct t; try (intros; exact I); try reflexivity.
  cbn [mvp_beta_src mvp_beta_s2 mvp_beta]. rewrite /mvp_beta_leaf_s2 /mvp_beta_leaf.
  destruct (mvp_lam_body _ _) as [b|]; [|reflexivity].
  destruct b; try reflexivity.
  - cbn [mvp_strip_up mvp_up_src]. destruct (mvp_strip_up b) eqn:eb; try reflexivity.
    destruct (inductive_mind ind == target); [|reflexivity]. intros _. discriminate.
  - cbn [mvp_strip_up]. exact (fun h _ => h).
Qed.

Definition mvp_beta_or (target : kername) (t : term) : term :=
  match mvp_beta target t with Some t' => t' | None => t end.

(** The decidable side condition of a β-field: the application and the
    lambda are relevant, the lambda domain [A] is closed and is the
    application domain, and the argument [x] is either a variable bound by
    one of the spine's own products whose domain is syntactically [A]
    ([doms] lists the domains, innermost first), or accepted by the oracle
    [xok x A] (closed and checked against [A], see [mvp_xokb]).
    [mvp_beta_okb1] is the pre-G7c-3 single-argument check. *)
Fixpoint mvp_beta_okb1 (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match t with
  | tProd _ _ _ B T => mvp_beta_okb1 aok xok (B :: doms) T
  | tApp _ _ sB A _ (tLambda _ _ sB' A' _ (tInd _ _ _)) x =>
    negb (Sort.is_propositional sB) && negb (Sort.is_propositional sB') && (A == A') && aok A &&
    match x with
    | tRel i => (nth_error doms i == Some A) || xok x A
    | _ => xok x A
    end
  | _ => true
  end.

(** G7c-3: the same condition for every argument of the spine (the
    domains are closed, so the same [doms] serves every argument). *)
Definition mvp_beta_argb (aok : term -> bool) (xok : term -> term -> bool) (doms : list term)
  (sB sB' : sort) (A A' x : term) : bool :=
  negb (Sort.is_propositional sB) && negb (Sort.is_propositional sB') && (A == A') && aok A &&
  match x with
  | tRel i => (nth_error doms i == Some A) || xok x A
  | _ => xok x A
  end.

Fixpoint mvp_beta_argsb (aok : term -> bool) (xok : term -> term -> bool) (doms : list term)
  (l : term) (args : list ((sort × term) × term)) {struct args} : bool :=
  match args with
  | [] => true
  | (sB, A, x) :: args =>
    match l with
    | tLambda _ _ sB' A' _ body => mvp_beta_argb aok xok doms sB sB' A A' x && mvp_beta_argsb aok xok doms body args
    | _ => false
    end
  end.

Definition mvp_beta_leaf_okb (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some b =>
    match mvp_strip_up b with
    | tInd _ _ _ => mvp_beta_argsb aok xok doms (mvp_head t) (mvp_args t)
    | _ => true
    end
  | None => true
  end.

Fixpoint mvp_beta_okb (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match t with
  | tProd _ _ _ B T => mvp_beta_okb aok xok (B :: doms) T
  | tApp _ _ _ _ _ _ _ => mvp_beta_leaf_okb aok xok doms t
  | _ => true
  end.

(** On a single-argument β-field the two conditions agree. *)
Lemma mvp_beta_okb_of1 target aok xok t : forall doms t', mvp_beta1 target t = Some t' ->
  mvp_beta_okb aok xok doms t = mvp_beta_okb1 aok xok doms t.
Proof.
  induction t; intros doms t'; try discriminate.
  - cbn. destruct (mvp_beta1 target t2) as [b|] eqn:e; [|discriminate]. intros _. exact (IHt2 _ b eq_refl).
  - cbn [mvp_beta1]. destruct t3; try discriminate. destruct t3_3; try discriminate. intros _.
    cbn. rewrite /mvp_beta_argb andb_true_r. reflexivity.
Qed.

(** E2 stage 3 (K1): the side condition before stage 3 (the body of the
    telescope is the block itself), kept as a reference; the two agree on a
    field reduced by the previous β-step. *)
Definition mvp_beta_leaf_okb_s2 (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some (tInd _ _ _) => mvp_beta_argsb aok xok doms (mvp_head t) (mvp_args t)
  | _ => true
  end.

Fixpoint mvp_beta_okb_s2 (aok : term -> bool) (xok : term -> term -> bool) (doms : list term) (t : term) : bool :=
  match t with
  | tProd _ _ _ B T => mvp_beta_okb_s2 aok xok (B :: doms) T
  | tApp _ _ _ _ _ _ _ => mvp_beta_leaf_okb_s2 aok xok doms t
  | _ => true
  end.

Lemma mvp_beta_okb_of_s2 target aok xok t : forall doms t', mvp_beta_s2 target t = Some t' ->
  mvp_beta_okb aok xok doms t = mvp_beta_okb_s2 aok xok doms t.
Proof.
  induction t; intros doms t'; try discriminate.
  - cbn. destruct (mvp_beta_s2 target t2) as [b|] eqn:e; [|discriminate]. intros _. exact (IHt2 _ b eq_refl).
  - cbn [mvp_beta_s2 mvp_beta_okb mvp_beta_okb_s2]. rewrite /mvp_beta_leaf_s2 /mvp_beta_leaf_okb /mvp_beta_leaf_okb_s2.
    destruct (mvp_lam_body _ _) as [[]|]; try discriminate. reflexivity.
Qed.

(** Spine lemmas. *)
Lemma mvp_app_spine_acc t : forall acc,
  mvp_app_spine t acc = ((mvp_app_spine t []).1, (mvp_app_spine t []).2 ++ acc).
Proof.
  induction t; intros acc; try reflexivity. cbn [mvp_app_spine]. rewrite IHt3 (IHt3 [_]). cbn [fst snd].
  by rewrite -app_assoc.
Qed.

Lemma mvp_head_tApp na sA sB A B f x : mvp_head (tApp na sA sB A B f x) = mvp_head f.
Proof. rewrite /mvp_head. cbn [mvp_app_spine]. by rewrite mvp_app_spine_acc. Qed.

Lemma mvp_args_tApp na sA sB A B f x : mvp_args (tApp na sA sB A B f x) = mvp_args f ++ [(sB, A, x)].
Proof. rewrite /mvp_args. cbn [mvp_app_spine]. by rewrite mvp_app_spine_acc. Qed.

(** A predicate inherited by the function and the argument of an
    application holds of the head and of every argument of a spine. *)
Lemma mvp_app_spine_all (P : term -> bool) t :
  (forall na sA sB A B f x, P (tApp na sA sB A B f x) -> P f /\ P x) ->
  P t -> P (mvp_head t) /\ forallb (fun a => P a.2) (mvp_args t).
Proof.
  intros hP. induction t; intros h; try (split; [exact h|reflexivity]).
  rewrite mvp_head_tApp mvp_args_tApp forallb_app. destruct (hP _ _ _ _ _ _ _ h) as [hf hx].
  destruct (IHt3 hf) as [h1 h2]. split; [exact h1|]. rewrite h2. cbn. by rewrite hx.
Qed.

Lemma mvp_args_subst_length args : #|mvp_args_subst args| = #|args|.
Proof. by rewrite /mvp_args_subst List.length_rev length_map. Qed.

Lemma mvp_beta_leaf_inv target t t' : mvp_beta_leaf target t = Some t' ->
  ∑ b ind u pars, (mvp_lam_body #|mvp_args t| (mvp_head t) = Some b) × (mvp_strip_up b = tInd ind u pars) ×
    (ind.(inductive_mind) = target) × (t' = subst (mvp_args_subst (mvp_args t)) 0 (tInd ind u pars)).
Proof.
  rewrite /mvp_beta_leaf. destruct (mvp_lam_body _ _) as [b|] eqn:e; try discriminate.
  destruct (mvp_strip_up b) eqn:eb; try discriminate.
  destruct (inductive_mind ind == target) eqn:hk; [|discriminate]. intros [= <-].
  exists b, ind, ui, args. repeat split; [exact eb|exact (eqb_eq _ _ hk)].
Qed.

Lemma mvp_beta_leaf_okb_inv aok xok doms t b ind u pars :
  mvp_lam_body #|mvp_args t| (mvp_head t) = Some b -> mvp_strip_up b = tInd ind u pars ->
  mvp_beta_leaf_okb aok xok doms t = mvp_beta_argsb aok xok doms (mvp_head t) (mvp_args t).
Proof. intros e eb. by rewrite /mvp_beta_leaf_okb e eb. Qed.

(** Terms as field views: references to the original bodies of [target]
    become [nfv_recursive], products ending in such a reference become
    [nfv_product]; everything else is retained. *)
Fixpoint mvp_view_of_term (target : kername) (u : Instance.t) (t : term) : nested_field_view :=
  match t with
  | tInd ind ui args =>
    if (ind.(inductive_mind) == target) && (ui == u) then nfv_recursive ind.(inductive_ind) args
    else nfv_constant t
  | tProd na sA sB A B =>
    if no_ind_occ target A then
      match mvp_view_of_term target u B with
      | nfv_constant _ => nfv_constant t
      | v => nfv_product na sA sB A v
      end
    else nfv_constant t
  | _ => nfv_constant t
  end.

(** ** G7c-3 invariance of the compiler

    The spine [mvp_beta] extends the single-redex [mvp_beta1]
    ([mvp_beta_of1]).  A term reduced by [mvp_beta] mentions the target
    ([mvp_beta_occ]) and is read as a constant view ([mvp_beta_view]); hence a
    copy field reduced by [mvp_beta] and not by [mvp_beta1] had an invalid view
    before G7c-3 ([mvp_beta_new_invalid] in NestedMvpTarget.v), and on valid
    old views the reduction used by the compiler is the old one
    ([mvp_beta_or_of1], [mvp_beta_or_valid1]). *)
Definition mvp_beta_or1 (target : kername) (t : term) : term :=
  match mvp_beta1 target t with Some t' => t' | None => t end.
Definition mvp_beta_or_s2 (target : kername) (t : term) : term :=
  match mvp_beta_s2 target t with Some t' => t' | None => t end.

Lemma mvp_beta_or_of_s2 target t : (mvp_beta_s2 target t = None -> mvp_beta target t = None) ->
  mvp_beta_or target t = mvp_beta_or_s2 target t.
Proof.
  intros h. rewrite /mvp_beta_or /mvp_beta_or_s2. destruct (mvp_beta_s2 target t) eqn:e1.
  - by rewrite (mvp_beta_of_s2 _ _ _ e1).
  - by rewrite (h eq_refl).
Qed.

Lemma mvp_lam_body_occ target m : forall l b ind u pars, mvp_lam_body m l = Some b ->
  mvp_strip_up b = tInd ind u pars -> ind.(inductive_mind) = target -> no_ind_occ target l = false.
Proof.
  induction m as [|m IH]; intros l b ind u pars h eb e; cbn in h.
  - injection h as ->. rewrite -mvp_strip_up_occ eb. cbn. by rewrite e eqb_refl.
  - destruct l; try discriminate. cbn. by rewrite (IH _ _ _ _ _ h eb e) andb_false_r.
Qed.

Lemma mvp_head_occ target t : no_ind_occ target (mvp_head t) = false -> no_ind_occ target t = false.
Proof.
  induction t; try (intros h; exact h). rewrite mvp_head_tApp. intros h. cbn. by rewrite (IHt3 h).
Qed.

Lemma mvp_beta_occ target t : forall t', mvp_beta target t = Some t' -> no_ind_occ target t = false.
Proof.
  induction t; intros t' h; cbn [mvp_beta] in h; try discriminate.
  - destruct (mvp_beta target t2) eqn:e; [|discriminate]. cbn. by rewrite (IHt2 _ eq_refl) andb_false_r.
  - destruct (mvp_beta_leaf_inv _ _ _ h) as (b & ind & u & pars & hl & hb & hk & _).
    apply mvp_head_occ. exact (mvp_lam_body_occ target _ _ _ _ _ _ hl hb hk).
Qed.

Lemma mvp_beta_view target u t : forall t', mvp_beta target t = Some t' ->
  mvp_view_of_term target u t = nfv_constant t.
Proof.
  induction t; intros t' h; cbn [mvp_beta] in h; try discriminate.
  - destruct (mvp_beta target t2) eqn:e; [|discriminate]. cbn [mvp_view_of_term].
    rewrite (IHt2 _ eq_refl). by destruct (no_ind_occ target t1).
  - reflexivity.
Qed.

Lemma mvp_beta_or_of1 target t : (mvp_beta1 target t = None -> mvp_beta target t = None) ->
  mvp_beta_or target t = mvp_beta_or1 target t.
Proof.
  intros h. rewrite /mvp_beta_or /mvp_beta_or1. destruct (mvp_beta1 target t) eqn:e1.
  - by rewrite (mvp_beta_of1 _ _ _ e1).
  - by rewrite (h eq_refl).
Qed.

(** The view denotes the term back. *)
Lemma mvp_view_of_term_target target u originals t :
  nested_field_target target u originals (mvp_view_of_term target u t) = t.
Proof.
  induction t; cbn; try reflexivity.
  - destruct (no_ind_occ target t1); [|reflexivity].
    destruct (mvp_view_of_term target u t2) eqn:e; cbn; try reflexivity; now rewrite -IHt2.
  - destruct (eqb_spec (inductive_mind ind) target) as [e|]; cbn; [|reflexivity].
    destruct (eqb_spec ui u) as [->|]; cbn; [|reflexivity].
    destruct ind; cbn in *; now subst.
Qed.

(** Heads of a product spine name [target] only below index [o]. *)
Fixpoint mvp_spine_below (target : kername) (o : nat) (t : term) : bool :=
  match t with
  | tInd ind _ _ => negb (ind.(inductive_mind) == target) || (ind.(inductive_ind) <? o)
  | tProd _ _ _ _ B => mvp_spine_below target o B
  | _ => true
  end.

Lemma mvp_spine_below_lift target o n k t :
  mvp_spine_below target o (lift n k t) = mvp_spine_below target o t.
Proof.
  induction t in k |- *; cbn; try reflexivity.
  apply IHt2.
Qed.

Lemma mvp_spine_below_subst target o σ k t :
  forallb (mvp_spine_below target o) σ -> no_ind_occ target t ->
  mvp_spine_below target o (subst σ k t).
Proof.
  intros hσ. induction t in k |- *; cbn; try reflexivity.
  - intros _. destruct (Nat.leb k n); [|reflexivity].
    destruct (nth_error σ (n - k)) eqn:e; [|reflexivity].
    rewrite mvp_spine_below_lift. exact (proj1 (forallb_forall _ _) hσ _ (nth_error_In _ _ e)).
  - move/andP=> [_ h]. exact (IHt2 _ h).
  - move/andP=> [h _]. apply/orP; left.
    destruct (eqb_spec (inductive_mind ind) target) as [e|]; [|reflexivity].
    rewrite e eqb_refl in h. discriminate.
Qed.

(** Classification of a container field (mirrors [classify_field]; G5:
    mirrors [classify_ifield] of [ModelNestedIndexedRealization.v]).  A
    recursive reference [tInd (C,b) uv (params ++ idx)] carries its index
    arguments [idx]; it must have exactly [n + nth b ics 0] arguments, where
    [ics] lists the number of indices of every container body
    ([mvp_icounts]).  For an index-free container ([nth b ics 0 = 0]) this is
    the former classification, with [idx = []]. *)
Inductive mvp_field_kind :=
| mk_rec (b : nat) (idx : list term)
| mk_pi (na : aname) (s1 s2 : sort) (X : term) (b : nat) (idx : list term)
| mk_fixed.

Definition mvp_icounts (cmd : mutual_inductive_body) : list nat := map (fun b => #|b.(ind_indices)|) cmd.(ind_bodies).

Definition mvp_uniform_rec (C : kername) (uv : Instance.t) (n : nat) (ics : list nat) (depth : nat) (t : term)
  : option (nat * list term) :=
  match t with
  | tInd ind ui args =>
    if (ind.(inductive_mind) == C) && (ui == uv) && (firstn n args == mvp_params_at n depth) &&
       (#|args| == n + nth ind.(inductive_ind) ics 0)
    then Some (ind.(inductive_ind), skipn n args) else None
  | _ => None
  end.

Definition mvp_classify (C : kername) (uv : Instance.t) (n : nat) (ics : list nat) (depth : nat) (t : term)
  : mvp_field_kind :=
  match mvp_uniform_rec C uv n ics depth t with
  | Some (b, idx) => mk_rec b idx
  | None =>
    match t with
    | tProd na s1 s2 X B =>
      if Sort.is_propositional s2 then mk_fixed else
      match mvp_uniform_rec C uv n ics (S depth) B with
      | Some (b, idx) => mk_pi na s1 s2 X b idx
      | None => mk_fixed
      end
    | _ => mk_fixed
    end
  end.

(** ** G7e (E4, B13): the sort of a copy

    A capture becomes a field of every constructor of every copy of its
    key, so [check_ind_sorts] of the compiled block asks every capture sort
    to be below the sort of the copy.  [mvp_cap_sorts_okb] is the
    graph-free sufficient test of G6b (the capture sort is propositional,
    or [Set], or the container body's own sort): when it holds, the copy
    keeps the instantiated sort of the container body, as before G7e.
    Otherwise the copy is compiled at the supremum of that sort and the
    capture sorts ([mvp_sort_lift]), which dominates the captures by
    construction; no inequality is decided against the constraint graph. *)
Definition mvp_cap_sort_okb (s : sort) (nb : nested_binder) : bool :=
  Sort.is_propositional nb.(nb_sort) || (nb.(nb_sort) == Sort.type0) || (nb.(nb_sort) == s).

Definition mvp_cap_sorts_okb (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (mvp_cap_sort_okb bc.(ind_sort)@[ui]) caps) cmd.(ind_bodies).

Definition mvp_sort_lift (caps : list nested_binder) (s : sort) : sort :=
  match s with
  | sType _ => fold_left (fun a nb => Sort.sup a nb.(nb_sort)) caps s
  | _ => s
  end.

Definition mvp_cap_sort (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) (s : sort) : sort :=
  if mvp_cap_sorts_okb caps ui cmd then s else mvp_sort_lift caps s.

Lemma mvp_cap_sort_id caps ui cmd s : mvp_cap_sorts_okb caps ui cmd = true -> mvp_cap_sort caps ui cmd s = s.
Proof. rewrite /mvp_cap_sort. now intros ->. Qed.

Lemma mvp_cap_sorts_okb_nil ui cmd : mvp_cap_sorts_okb [] ui cmd = true.
Proof. rewrite /mvp_cap_sorts_okb. now apply forallb_forall. Qed.

Lemma mvp_sort_lift_type caps u : exists u', mvp_sort_lift caps (sType u) = sType u'.
Proof.
  cbn. induction caps as [|nb caps IH] in u |- *; cbn; [now exists u|].
  destruct nb.(nb_sort) as [| |w]; cbn; apply IH.
Qed.

Lemma mvp_sort_lift_propositional caps s : Sort.is_propositional (mvp_sort_lift caps s) = Sort.is_propositional s.
Proof.
  destruct s as [| |u]; try reflexivity. destruct (mvp_sort_lift_type caps u) as [u' ->]. reflexivity.
Qed.

Lemma mvp_cap_sort_propositional caps ui cmd s :
  Sort.is_propositional (mvp_cap_sort caps ui cmd s) = Sort.is_propositional s.
Proof. rewrite /mvp_cap_sort. destruct mvp_cap_sorts_okb; [reflexivity|apply mvp_sort_lift_propositional]. Qed.

(** Replacing the sort annotation of a declaration. *)
Definition mvp_set_sort (s : sort) (d : context_decl) : context_decl :=
  {| decl_name := d.(decl_name); decl_body := d.(decl_body); decl_type := d.(decl_type); decl_sort := s |}.

Lemma mvp_set_sort_id d : mvp_set_sort d.(decl_sort) d = d.
Proof. now destruct d. Qed.

Section Compile.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_rename (k : kername) : kername := if k == kn then target else k.
Definition mvp_npars : nat := #|md.(ind_params)|.
Definition mvp_instance : Instance.t := Instance.of_level_instance (abstract_instance md.(ind_universes)).

(** Lowering a term of depth [q] (not mentioning the [q] innermost locals)
    to the parameter context. *)
Definition mvp_lower (q : nat) (t : term) : term := subst (repeat (tRel 0) q) 0 t.

(** An occurrence: container name, instance, arguments in the target
    parameter context. *)
Definition mvp_key : Type := kername * Instance.t * list term.

(** A genuine nested occurrence: a nested occurrence whose arguments
    mention the block (at least one direct argument).  A field whose type
    does not mention the block is a plain (fixed) field. *)
Definition mvp_genuine (t : term) : bool := mvp_iocc Σ kn t && negb (no_ind_occ kn t).

(** The position of the first genuine occurrence among the fields [T]
    (outermost first), [#|T|] if there is none. *)
Fixpoint mvp_first_occ (T : context) : nat :=
  match T with
  | [] => 0
  | d :: T => if mvp_genuine d.(decl_type) then 0 else S (mvp_first_occ T)
  end.

(** G5: the number of (uniform) parameters of the container of an
    occurrence; only these arguments form the key, the remaining ones are the
    occurrence's indices. *)
Definition mvp_ind_npars (ind : inductive) (args : list term) : nat :=
  match lookup_global Σ ind.(inductive_mind) with
  | Some (InductiveDecl c) => c.(ind_npars)
  | _ => #|args|
  end.

(** The field at position [q] of a constructor whose first genuine
    occurrence is at position [g] is compiled to a copy iff it is a nested
    occurrence at or after [g].  Block-free fields before [g] (such as
    [n : nat] or [l : list nat]) stay fixed fields.  Block-free nested
    occurrences after [g] are still copied: a fixed field after a copy
    field would have to be typed in the context of the compiled fields,
    which needs typing strengthening (see [mvp_occ_orderb]). *)
(** ** G6b: captures

    An open key argument is a bare earlier field [tRel i] ([i < q]) of the
    constructor; the copy captures it.  The captured fields of an occurrence
    are listed in order of first use ([mvp_occ_captures]); the [j]-th one is
    [tRel j] in the abstracted key, which lives in the copy's context
    [params ,,, captures] (captures innermost, the parameters lifted over
    them).  Without captures, [mvp_abstract [] q] is [mvp_lower q]
    ([mvp_abstract_nil]).  A bare parameter key argument (rejected by
    [mvp_arg_okb]) would be abstracted like a capture; [mvp_caps_consistentb]
    rejects a block where two occurrences of a key disagree on captures. *)
Definition mvp_rel_var (q : nat) (a : term) : option nat :=
  match a with tRel i => if i <? q then Some i else None | _ => None end.

Fixpoint mvp_dedup_nat (l : list nat) : list nat :=
  match l with
  | [] => []
  | i :: l => i :: filter (fun j => negb (j =? i)) (mvp_dedup_nat l)
  end.

(** The pre-G7b-2 capture collection: the bare earlier fields among the
    key arguments, in order of first use. *)
Definition mvp_occ_captures_old (q : nat) (t : term) : list nat :=
  match t with
  | tInd ind u args =>
    mvp_dedup_nat (flat_map (fun a => match mvp_rel_var q a with Some i => [i] | None => [] end)
      (firstn (mvp_ind_npars ind args) args))
  | _ => []
  end.

(** The key-argument shape of the pre-G7b-2 dependency check: no earlier
    field at all, or a bare earlier field. *)
Definition mvp_key_dep_okb (q : nat) (a : term) : bool :=
  noccur_between 0 q a || match a with tRel j => j <? q | _ => false end.

(** G7b-2 (B9), design (c'): the captures of an occurrence are the old
    captures first (bare earlier fields, in order of first use), then every
    other earlier field that occurs free in some key argument (by
    increasing de Bruijn index).  So [i] is captured iff [i < q] and [i]
    occurs in some key argument ([mvp_occ_captures_spec]); on an occurrence
    whose key arguments all have the old shape [mvp_key_dep_okb] the list is
    the old one ([mvp_occ_captures_simple], the invariance lemma). *)
Definition mvp_key_freeb (keyargs : list term) (i : nat) : bool :=
  negb (forallb (noccur_between i 1) keyargs).

Definition mvp_occ_captures (q : nat) (t : term) : list nat :=
  match t with
  | tInd ind u args =>
    mvp_occ_captures_old q (tInd ind u args) ++
    filter (fun i => negb (existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args))) &&
                     mvp_key_freeb (firstn (mvp_ind_npars ind args) args) i) (seq 0 q)
  | _ => []
  end.

Fixpoint mvp_cap_index (cs : list nat) (i : nat) : nat :=
  match cs with [] => 0 | j :: cs => if i =? j then 0 else S (mvp_cap_index cs i) end.

Definition mvp_abstract (cs : list nat) (q : nat) (t : term) : term :=
  subst (map (fun i => if existsb (Nat.eqb i) cs then tRel (mvp_cap_index cs i) else tRel 0) (seq 0 q)) 0
    (lift #|cs| q t).

Lemma mvp_abstract_nil q t : mvp_abstract [] q t = mvp_lower q t.
Proof.
  unfold mvp_abstract, mvp_lower. rewrite lift0_id. f_equal.
  have h : forall n, map (fun i => if existsb (Nat.eqb i) [] then tRel (mvp_cap_index [] i) else tRel 0) (seq n q) = repeat (tRel 0) q.
  { induction q as [|q IH]; intros n; cbn; [reflexivity|]. f_equal. apply IH. }
  apply h.
Qed.

Lemma mvp_forallb_firstn {A} (p : A -> bool) n (l : list A) : forallb p l -> forallb p (firstn n l).
Proof.
  induction l as [|x l IH] in n |- *; destruct n; try reflexivity. cbn. move/andP => [hx hl].
  by rewrite hx (IH _ hl).
Qed.

Lemma mvp_noccur_between_sub t : forall k n k' n', noccur_between k n t ->
  k <= k' -> k' + n' <= k + n -> noccur_between k' n' t.
Proof.
  induction t using term_forall_list_ind; simpl; intros k0 n0 k' n' h l1 l2;
    unfold test_predicate_k, test_branch_k, test_def in *; rtoProp; try solve_all.
  all: try (apply/negP; move/andP => [/Nat.leb_le a /Nat.ltb_lt b];
    move/negP: h; apply; apply/andP; split; [apply/Nat.leb_le|apply/Nat.ltb_lt]; lia).
  all: try (repeat split; solve_all; eauto with arith).
  all: move/orP: h => [/Nat.ltb_lt a|/Nat.leb_le a]; apply/orP; [left; apply/Nat.ltb_lt|right; apply/Nat.leb_le]; lia.
Qed.

Lemma mvp_filter_nil {A} (p : A -> bool) (l : list A) : (forall x, In x l -> p x = false) -> filter p l = [].
Proof.
  induction l as [|x l IH]; cbn; [reflexivity|]. intros h. rewrite (h x (or_introl eq_refl)). apply IH.
  intros y hy. apply h. now right.
Qed.

Lemma mvp_forallb_false {A} (p : A -> bool) (l : list A) : forallb p l = false -> exists x, In x l /\ p x = false.
Proof.
  induction l as [|x l IH]; cbn; [discriminate|]. destruct (p x) eqn:hx; cbn.
  - intros h. destruct (IH h) as [y [hy hp]]. exists y. split; [now right|exact hp].
  - intros _. exists x. split; [now left|exact hx].
Qed.

(** Capture-free occurrences (every key argument avoids the fields): no
    captures, abstraction is lowering. *)
Lemma mvp_occ_captures_old_nil q ind u args :
  forallb (noccur_between 0 q) (firstn (mvp_ind_npars ind args) args) -> mvp_occ_captures_old q (tInd ind u args) = [].
Proof.
  rewrite /mvp_occ_captures_old. generalize (firstn (mvp_ind_npars ind args) args) => l.
  intros h. suff e : flat_map (fun a => match mvp_rel_var q a with Some i => [i] | None => [] end) l = [] by rewrite e.
  move: h. induction l as [|a l IH]; cbn; [reflexivity|]. move/andP => [ha hl]. rewrite (IH hl) app_nil_r.
  destruct a; try reflexivity. rewrite /mvp_rel_var. destruct (Nat.ltb_spec n q) as [hn|hn]; [|reflexivity].
  exfalso. cbn in ha. apply Nat.leb_le in ha. lia.
Qed.

(** A capturing occurrence (old collection) has a bare field variable among
    its key arguments; the first captured field is one. *)
Lemma mvp_occ_captures_old_rel q ind u args cs i : mvp_occ_captures_old q (tInd ind u args) = i :: cs ->
  In (tRel i) (firstn (mvp_ind_npars ind args) args) /\ i < q.
Proof.
  rewrite /mvp_occ_captures_old. generalize (firstn (mvp_ind_npars ind args) args) => l.
  intros h.
  have hd : forall l' i cs, mvp_dedup_nat l' = i :: cs -> In i l'.
  { intros [|a l'] i' cs'; cbn; [discriminate|]. intros [= <- _]. now left. }
  apply hd in h. apply in_flat_map in h as (a & ha & hi).
  destruct a; try (cbn in hi; easy). unfold mvp_rel_var in hi.
  destruct (Nat.ltb_spec n q) as [hn|hn]; cbn in hi; [|easy]. destruct hi as [<-|[]]. auto.
Qed.

Lemma mvp_dedup_nat_in l i : In i (mvp_dedup_nat l) -> In i l.
Proof.
  induction l as [|a l IH]; cbn; [easy|]. intros [->|h]; [now left|right]. apply IH.
  exact (proj1 (proj1 (filter_In _ _ _) h)).
Qed.

Lemma mvp_dedup_nat_complete l i : In i l -> In i (mvp_dedup_nat l).
Proof.
  induction l as [|a l IH]; cbn; [easy|]. intros [->|h]; [now left|].
  destruct (Nat.eqb_spec i a) as [->|ne]; [now left|right]. apply filter_In. split; [exact (IH h)|].
  by apply negb_true_iff, Nat.eqb_neq.
Qed.

(** Every bare earlier field among the key arguments is captured. *)
Lemma mvp_occ_captures_old_complete q ind u args i : In (tRel i) (firstn (mvp_ind_npars ind args) args) -> i < q ->
  In i (mvp_occ_captures_old q (tInd ind u args)).
Proof.
  intros hin hlt. rewrite /mvp_occ_captures_old. apply mvp_dedup_nat_complete. apply in_flat_map. exists (tRel i).
  split; [exact hin|]. have hl : (i <? q) = true by apply Nat.ltb_lt.
  cbn in hl |- *. rewrite hl. now left.
Qed.

Lemma mvp_occ_captures_old_mem q ind u args i : In i (mvp_occ_captures_old q (tInd ind u args)) ->
  In (tRel i) (firstn (mvp_ind_npars ind args) args) /\ i < q.
Proof.
  rewrite /mvp_occ_captures_old. generalize (firstn (mvp_ind_npars ind args) args) => l.
  intros h. apply mvp_dedup_nat_in in h. apply in_flat_map in h as (a & ha & hi).
  destruct a; try (cbn in hi; easy). unfold mvp_rel_var in hi.
  destruct (Nat.ltb_spec n q) as [hn|hn]; cbn in hi; [|easy]. destruct hi as [<-|[]]. auto.
Qed.

Lemma mvp_occ_captures_eq q ind u args : mvp_occ_captures q (tInd ind u args) =
  mvp_occ_captures_old q (tInd ind u args) ++
  filter (fun i => negb (existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args))) &&
                   mvp_key_freeb (firstn (mvp_ind_npars ind args) args) i) (seq 0 q).
Proof. reflexivity. Qed.

(** G7b-2: membership.  A field is captured iff it is an earlier field that
    occurs free in some key argument. *)
Lemma mvp_occ_captures_spec q ind u args i : In i (mvp_occ_captures q (tInd ind u args)) <->
  i < q /\ exists a, In a (firstn (mvp_ind_npars ind args) args) /\ noccur_between i 1 a = false.
Proof.
  rewrite mvp_occ_captures_eq in_app_iff filter_In in_seq. split.
  - intros [h|[hq h]].
    + destruct (mvp_occ_captures_old_mem _ _ _ _ _ h) as [hin hlt]. split; [exact hlt|].
      exists (tRel i). split; [exact hin|]. cbn [noccur_between].
      apply orb_false_iff. split; [apply Nat.ltb_ge; lia|apply Nat.leb_gt; lia].
    + split; [lia|]. move/andP: h => [_ h]. rewrite /mvp_key_freeb in h. apply negb_true_iff in h.
      exact (mvp_forallb_false _ _ h).
  - intros [hq [a [ha hn]]].
    destruct (existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args))) eqn:he.
    + left. apply existsb_exists in he as [j [hj e]]. apply Nat.eqb_eq in e. now subst j.
    + right. split; [lia|]. cbn. rewrite /mvp_key_freeb. apply negb_true_iff.
      destruct (forallb (noccur_between i 1) (firstn (mvp_ind_npars ind args) args)) eqn:hf; [|reflexivity].
      rewrite (proj1 (forallb_forall _ _) hf a ha) in hn. discriminate.
Qed.

Lemma mvp_occ_captures_old_incl q t i : In i (mvp_occ_captures_old q t) -> In i (mvp_occ_captures q t).
Proof.
  destruct t; try (cbn; easy). rewrite mvp_occ_captures_eq in_app_iff. now left.
Qed.

(** G7b-2, invariance: on an occurrence whose key arguments all have the
    pre-G7b-2 shape (no earlier field, or a bare earlier field: what the
    dependency check [mvp_deps_okb] of every block accepted before G7b-2
    imposes) the capture list is the old one.  So the compiled target of
    every such block is unchanged. *)
Lemma mvp_occ_captures_simple q ind u args :
  forallb (mvp_key_dep_okb q) (firstn (mvp_ind_npars ind args) args) ->
  mvp_occ_captures q (tInd ind u args) = mvp_occ_captures_old q (tInd ind u args).
Proof.
  intros h. rewrite mvp_occ_captures_eq. rewrite mvp_filter_nil; [|by rewrite app_nil_r].
  intros i hi. apply in_seq in hi.
  destruct (existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args))) eqn:he; [reflexivity|]. cbn.
  rewrite /mvp_key_freeb. apply negb_false_iff. apply forallb_forall. intros a ha.
  move: (proj1 (forallb_forall _ _) h a ha). rewrite /mvp_key_dep_okb. move/orP => [h0|h0].
  - apply (mvp_noccur_between_sub a 0 q i 1 h0); lia.
  - destruct a; try discriminate. apply Nat.ltb_lt in h0.
    destruct (Nat.eq_dec n i) as [->|ne].
    + exfalso. have hin := mvp_occ_captures_old_complete q ind u args i ha h0.
      have : existsb (Nat.eqb i) (mvp_occ_captures_old q (tInd ind u args)) = true.
      { apply existsb_exists. exists i. split; [exact hin|apply Nat.eqb_refl]. }
      by rewrite he.
    + cbn [noccur_between]. apply orb_true_iff. destruct (Nat.ltb_spec n i); [now left|right]. apply Nat.leb_le. lia.
Qed.

Lemma mvp_occ_captures_nil q ind u args :
  forallb (noccur_between 0 q) (firstn (mvp_ind_npars ind args) args) -> mvp_occ_captures q (tInd ind u args) = [].
Proof.
  intros h. rewrite mvp_occ_captures_simple; [|exact (mvp_occ_captures_old_nil _ _ _ _ h)].
  refine (forallb_impl _ _ _ _ h). intros a _ ha. by rewrite /mvp_key_dep_okb ha.
Qed.

(** Every bare earlier field among the key arguments is captured. *)
Lemma mvp_occ_captures_complete q ind u args i : In (tRel i) (firstn (mvp_ind_npars ind args) args) -> i < q ->
  In i (mvp_occ_captures q (tInd ind u args)).
Proof. intros hin hlt. apply mvp_occ_captures_old_incl. exact (mvp_occ_captures_old_complete _ _ _ _ _ hin hlt). Qed.

Lemma mvp_abstract_rel cs q i : In i cs -> i < q -> mvp_abstract cs q (tRel i) = tRel (mvp_cap_index cs i).
Proof.
  intros hi hq. rewrite /mvp_abstract /=. destruct (Nat.leb_spec q i); [lia|].
  rewrite /= Nat.sub_0_r nth_error_map nth_error_seq.
  destruct (Nat.ltb_spec i q); [|lia]. cbn.
  have -> : existsb (Nat.eqb i) cs = true.
  { apply (proj2 (existsb_exists _ _)). exists i. split; [exact hi|apply Nat.eqb_refl]. }
  reflexivity.
Qed.

Lemma mvp_cap_index_le cs i : mvp_cap_index cs i <= #|cs|.
Proof. induction cs as [|j cs IH]; cbn; [lia|]. destruct (i =? j); lia. Qed.

Lemma mvp_abstract_closed cs q m a : closedn (q + m) a -> closedn (S (#|cs| + m)) (mvp_abstract cs q a).
Proof.
  intros h. rewrite /mvp_abstract. replace (S (#|cs| + m)) with (S (#|cs| + m) + 0) by lia. apply closedn_subst.
  - apply forallb_forall. intros x hx. apply in_map_iff in hx as [i [<- _]].
    pose proof (mvp_cap_index_le cs i). destruct existsb; cbn; [apply Nat.leb_le; lia|reflexivity].
  - rewrite length_map length_seq. eapply closed_upwards; [apply closedn_lift; exact h|lia].
Qed.

Lemma mvp_occ_captures_in q ind u args : forall cs, mvp_occ_captures q (tInd ind u args) = cs ->
  forall i, In i cs -> i < q.
Proof. intros cs <- i hi. exact (proj1 (proj1 (mvp_occ_captures_spec _ _ _ _ _) hi)). Qed.

(** The capture arguments passed to a copy at depth [d] (outermost first:
    the capture [tRel j] of the key is the field [tRel (d + j)]). *)
Definition mvp_cap_args (m d : nat) : list term := List.rev (map (fun j => tRel (d + j)) (seq 0 m)).

Lemma mvp_cap_args_noccur m d k n : k + n <= d -> forallb (noccur_between k n) (mvp_cap_args m d).
Proof.
  intros le. rewrite /mvp_cap_args forallb_rev forallb_map. apply forallb_forall. intros j _. cbn.
  apply orb_true_iff. right. apply Nat.leb_le. lia.
Qed.

Definition mvp_dummy_binder : nested_binder :=
  {| nb_name := {| binder_name := nAnon; binder_relevance := Relevant |}; nb_sort := Sort.type0; nb_type := tSort Sort.type0 |}.

(** The capture telescope of an occurrence at depth [q] among the fields
    [Tc] (outermost first): the type of the captured field [tRel i] (the
    field at position [q - 1 - i], lowered to the parameters, v1 requires it
    closed up to the parameters) lifted over the earlier capture binders;
    outermost first, i.e. the reverse of the order of first use. *)
Definition mvp_cap_binders (Tc : context) (q : nat) (cs : list nat) : list nested_binder :=
  mapi (fun p i => match nth_error Tc (q - 1 - i) with
    | Some d => {| nb_name := d.(decl_name); nb_sort := d.(decl_sort);
                   nb_type := lift0 p (nested_map_names mvp_rename (mvp_lower (q - 1 - i) d.(decl_type))) |}
    | None => mvp_dummy_binder
    end) (List.rev cs).

Definition mvp_occurrence (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => nested_map_names mvp_rename (mvp_abstract (mvp_occ_captures q (tInd ind u args)) q a))
          (firstn (mvp_ind_npars ind args) args)))
    | _ => None
    end
  else None.

(** G5: the index arguments of an occurrence (renamed, at the field's own
    depth); empty for an index-free container. *)
Definition mvp_occ_indices (t : term) : list term :=
  match t with
  | tInd ind u args => map (nested_map_names mvp_rename) (skipn (mvp_ind_npars ind args) args)
  | _ => []
  end.

(** The pre-G7b-2 shape of an occurrence: every key argument mentions no
    earlier field or is a bare earlier field ([mvp_key_dep_okb]).  The
    closed-mode dependency check [mvp_deps_okb] imposes it on every
    occurrence ([mvp_deps_okb_simple] in NestedMvpTarget.v). *)
Definition mvp_occ_simpleb (q : nat) (t : term) : bool :=
  match t with
  | tInd ind u args => forallb (mvp_key_dep_okb q) (firstn (mvp_ind_npars ind args) args)
  | _ => true
  end.

Lemma mvp_occ_captures_simpleb q t : mvp_occ_simpleb q t -> mvp_occ_captures q t = mvp_occ_captures_old q t.
Proof. destruct t; try reflexivity. exact (mvp_occ_captures_simple _ _ _ _). Qed.

(** Bridging lemmas: a simple occurrence whose key mentions no bare variable
    has no captures, and its key is the lowered key prefix (the pre-G6b
    key).  (Since G7b-2 simplicity is needed: [list (T n)] has the capture
    [n] and no bare variable in its key.) *)
Lemma mvp_occurrence_rel_free g q t ind k : mvp_occurrence g q t = Some (ind, k) -> mvp_occ_simpleb q t ->
  (forall j, ~ In (tRel j) k.2) -> mvp_occ_captures q t = [].
Proof.
  rewrite /mvp_occurrence. destruct (mvp_iocc Σ kn t && (g <=? q)); [|discriminate].
  destruct t as [| | | | | | | | | | ind' u args| | | | | |]; try discriminate.
  remember (mvp_occ_captures q (tInd ind' u args)) as caps eqn:ec. intros [= <- <-] hs hno.
  have es : caps = mvp_occ_captures_old q (tInd ind' u args).
  { rewrite ec. exact (mvp_occ_captures_simple _ _ _ _ hs). }
  clear ec. destruct caps as [|i cs]; [reflexivity|].
  exfalso. destruct (mvp_occ_captures_old_rel _ _ _ _ _ _ (eq_sym es)) as [hin hlt].
  apply (hno (mvp_cap_index (i :: cs) i)). cbv beta iota zeta.
  apply in_map_iff. exists (tRel i). split; [|exact hin].
  cbv beta. rewrite (mvp_abstract_rel (i :: cs) q i); [now left|exact hlt|reflexivity].
Qed.

Lemma mvp_occurrence_capfree g q t ind k : mvp_occurrence g q t = Some (ind, k) -> mvp_occ_captures q t = [] ->
  exists u args, (t = tInd ind u args) /\
    (k = (ind.(inductive_mind), u, map (fun a => nested_map_names mvp_rename (mvp_lower q a)) (firstn (mvp_ind_npars ind args) args))) /\
    mvp_iocc Σ kn t /\ g <= q.
Proof.
  rewrite /mvp_occurrence. destruct (mvp_iocc Σ kn t && (g <=? q)) eqn:hc; [|discriminate].
  destruct t as [| | | | | | | | | | ind' u args| | | | | |]; try discriminate.
  remember (mvp_occ_captures q (tInd ind' u args)) as caps eqn:ec0. intros [= <- <-] ec. exists u, args.
  rewrite ec.
  move/andP: hc => [hio /Nat.leb_le hg]. split; [reflexivity|]. split; [|split; [exact hio|exact hg]].
  f_equal. apply map_ext => a. by rewrite mvp_abstract_nil.
Qed.

Fixpoint mvp_field_keys (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T =>
    match mvp_occurrence g q d.(decl_type) with
    | Some (_, k) => k :: mvp_field_keys g (S q) T
    | None => mvp_field_keys g (S q) T
    end
  end.

(** The keys of the fields [T] of a constructor. *)
Definition mvp_ctor_keys (T : context) : list mvp_key := mvp_field_keys (mvp_first_occ T) 0 T.

Fixpoint mvp_dedup (l : list mvp_key) : list mvp_key :=
  match l with
  | [] => []
  | k :: l => k :: filter (fun k' => negb (k == k')) (mvp_dedup l)
  end.

Definition mvp_keys : list mvp_key :=
  mvp_dedup (concat (map (fun b => concat (map (fun c => mvp_ctor_keys (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

Definition mvp_container (k : mvp_key) : option mutual_inductive_body :=
  match lookup_global Σ k.1.1 with Some (InductiveDecl c) => Some c | _ => None end.

Definition mvp_width (k : mvp_key) : nat :=
  match mvp_container k with Some c => #|c.(ind_bodies)| | None => 0 end.

(** The first copy of the occurrence [k] among the copies. *)
Fixpoint mvp_base_in (keys : list mvp_key) (k : mvp_key) : nat :=
  match keys with
  | [] => 0
  | k' :: keys => if k == k' then 0 else mvp_width k' + mvp_base_in keys k
  end.
Definition mvp_base (k : mvp_key) : nat := mvp_base_in mvp_keys k.

(** G6b: the capture telescope of a key is the one of its first occurrence
    (every occurrence of the key must agree: [mvp_caps_consistentb]). *)
Fixpoint mvp_fields_caps (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_occurrence g q d.(decl_type) with
    | Some (_, k') =>
      if k == k' then Some (mvp_cap_binders Tc q (mvp_occ_captures q d.(decl_type)))
      else mvp_fields_caps Tc g (S q) T k
    | None => mvp_fields_caps Tc g (S q) T k
    end
  end.

Definition mvp_ctor_caps (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps Tc (mvp_first_occ Tc) 0 Tc k.

Fixpoint mvp_first_some {A} (l : list (option A)) : option A :=
  match l with [] => None | Some a :: _ => Some a | None :: l => mvp_first_some l end.

Definition mvp_key_caps (k : mvp_key) : list nested_binder :=
  match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_caps c k) b.(ind_ctors)) md.(ind_bodies))) with
  | Some caps => caps
  | None => []
  end.

(** G7e (E4): the sort at which the copies of the key [k] read a sort of
    the container [cmd] (identity when [mvp_cap_sorts_okb] holds). *)
Definition mvp_key_sort (k : mvp_key) (cmd : mutual_inductive_body) (s : sort) : sort :=
  mvp_cap_sort (mvp_key_caps k) k.1.2 cmd s.

Lemma mvp_key_sort_id k cmd s : mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true -> mvp_key_sort k cmd s = s.
Proof. apply mvp_cap_sort_id. Qed.

(** Every occurrence of the block is simple ([mvp_occ_simpleb]). *)
Fixpoint mvp_fields_simpleb (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (if isSome (mvp_occurrence g q d.(decl_type)) then mvp_occ_simpleb q d.(decl_type) else true) &&
    mvp_fields_simpleb g (S q) T
  end.

Definition mvp_keys_simpleb : bool :=
  forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
    mvp_fields_simpleb (mvp_first_occ Tc) 0 Tc) b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_simpleb_nth g q T i d ik : mvp_fields_simpleb g q T -> nth_error T i = Some d ->
  mvp_occurrence g (q + i) d.(decl_type) = Some ik -> mvp_occ_simpleb (q + i) d.(decl_type).
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi ho; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. rewrite Nat.add_0_r in ho |- *. by rewrite ho in h.
  - cbn in h. move/andP: h => [_ h]. rewrite -Nat.add_succ_comm in ho |- *. exact (IH (S q) i h hi ho).
Qed.

Lemma mvp_keys_simpleb_spec b c i d ik : mvp_keys_simpleb -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence (mvp_first_occ (List.rev c.(cstr_args))) i d.(decl_type) = Some ik ->
  mvp_occ_simpleb i d.(decl_type).
Proof.
  move=> /forallb_forall h hb hc hi ho. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  exact (mvp_fields_simpleb_nth _ 0 _ i d ik hcc hi ho).
Qed.

(** The capture telescope of a key without bare variables is empty, in a
    block whose occurrences are simple. *)
Lemma mvp_fields_caps_nil Tc g q T k caps : mvp_fields_simpleb g q T -> (forall j, ~ In (tRel j) k.2) ->
  mvp_fields_caps Tc g q T k = Some caps -> caps = [].
Proof.
  intros hs hno. induction T as [|d T IH] in q, hs |- *; cbn; [discriminate|].
  cbn in hs. move/andP: hs => [hd hs].
  destruct (mvp_occurrence g q (decl_type d)) as [[ind k']|] eqn:ho; [|exact (IH _ hs)].
  match goal with |- context [if ?b then _ else _] => destruct b eqn:hk end; [|exact (IH _ hs)].
  apply eqb_eq in hk. subst k'.
  intros [= <-]. by rewrite (mvp_occurrence_rel_free _ _ _ _ _ ho hd hno).
Qed.

Lemma mvp_first_some_in {A} (l : list (option A)) a : mvp_first_some l = Some a -> In (Some a) l.
Proof. induction l as [|[x|] l IH]; cbn; [discriminate|intros [= <-]; now left|intros h; right; exact (IH h)]. Qed.

Lemma mvp_key_caps_nil k : mvp_keys_simpleb -> (forall j, ~ In (tRel j) k.2) -> mvp_key_caps k = [].
Proof.
  intros hs hno. rewrite /mvp_key_caps. destruct mvp_first_some as [caps|] eqn:hf; [|reflexivity].
  apply mvp_first_some_in in hf. apply in_concat in hf as [l [hl hf]]. apply in_map_iff in hl as [b [<- hb]].
  apply in_map_iff in hf as [c [hc hcin]].
  move: hs => /forallb_forall /(_ b hb) /forallb_forall /(_ c hcin) hsc.
  exact (mvp_fields_caps_nil _ _ _ _ _ _ hsc hno hc).
Qed.

(** G6b: capture consistency. Every occurrence of key [k] in the source
    block must read the capture telescope recorded on [k]'s copies
    ([mvp_key_caps k], taken from the first occurrence). Decidable; part of
    [mvp_copies_validb]. *)
Definition mvp_binder_eqb (b b' : nested_binder) : bool :=
  (b.(nb_name) == b'.(nb_name)) && (b.(nb_sort) == b'.(nb_sort)) && (b.(nb_type) == b'.(nb_type)).

Lemma mvp_binder_eqb_eq b b' : mvp_binder_eqb b b' -> b = b'.
Proof.
  destruct b, b'. rewrite /mvp_binder_eqb /=.
  move/andP => [/andP [h1 h2] h3]. apply eqb_eq in h1, h2, h3. subst. reflexivity.
Qed.

Lemma mvp_binders_eqb_eq l l' : forallb2 mvp_binder_eqb l l' -> l = l'.
Proof.
  induction l as [|b l IH] in l' |- *; destruct l' as [|b' l']; cbn; try discriminate; [reflexivity|].
  move/andP => [h1 h2]. apply mvp_binder_eqb_eq in h1. apply IH in h2. subst. reflexivity.
Qed.

Fixpoint mvp_fields_caps_okb (Tc : context) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    match mvp_occurrence g q d.(decl_type) with
    | Some (_, k) => forallb2 mvp_binder_eqb (mvp_cap_binders Tc q (mvp_occ_captures q d.(decl_type))) (mvp_key_caps k)
    | None => true
    end && mvp_fields_caps_okb Tc g (S q) T
  end.

Definition mvp_ctor_caps_okb (c : constructor_body) : bool :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps_okb Tc (mvp_first_occ Tc) 0 Tc.

Definition mvp_caps_okb : bool :=
  forallb (fun b => forallb mvp_ctor_caps_okb b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_caps_okb_nth Tc g q T i d ind k : mvp_fields_caps_okb Tc g q T -> nth_error T i = Some d ->
  mvp_occurrence g (q + i) d.(decl_type) = Some (ind, k) ->
  mvp_cap_binders Tc (q + i) (mvp_occ_captures (q + i) d.(decl_type)) = mvp_key_caps k.
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi ho; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. rewrite Nat.add_0_r in ho |- *. rewrite ho in h.
    exact (mvp_binders_eqb_eq _ _ h).
  - cbn in h. move/andP: h => [_ h]. rewrite -Nat.add_succ_comm in ho |- *. exact (IH (S q) i h hi ho).
Qed.

Lemma mvp_caps_okb_spec b c i d ind k : mvp_caps_okb -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  mvp_occurrence (mvp_first_occ (List.rev c.(cstr_args))) i d.(decl_type) = Some (ind, k) ->
  mvp_cap_binders (List.rev c.(cstr_args)) i (mvp_occ_captures i d.(decl_type)) = mvp_key_caps k.
Proof.
  move=> /forallb_forall h hb hc hi ho. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  exact (mvp_fields_caps_okb_nth _ _ 0 _ i d ind k hcc hi ho).
Qed.

Lemma mvp_cap_binders_length Tc q cs : #|mvp_cap_binders Tc q cs| = #|cs|.
Proof. by rewrite /mvp_cap_binders mapi_length List.length_rev. Qed.

(** ** Fields *)

Definition mvp_original_field (g q : nat) (t : term) : nested_field_view :=
  match mvp_occurrence g q t with
  | Some (ind, k) =>
    nfv_container ind (k.1.2) k.2 (mvp_params_at mvp_npars q)
      (map tRel (List.rev (mvp_occ_captures q t)) ++ mvp_occ_indices t) (mvp_base k + ind.(inductive_ind))
  | None => mvp_view_of_term target mvp_instance (nested_map_names mvp_rename t)
  end.

(** G6b: a copy field of a container field at container depth [q] sits at
    copy depth [m + q] below the [m] capture fields; the key substitution
    stays at depth [q] (the key's captures [tRel j] land on the capture
    fields [tRel (q + j)]), recursive references pass the captures along. *)
Definition mvp_copy_field_m (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_key_sort k cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    (* G6 (A): a recognised β-field is read at its β-reduct *)
    mvp_view_of_term target mvp_instance (mvp_beta_or target (subst (List.rev k.2) q (subst_instance k.1.2 tc)))
  end.

Definition mvp_copy_field (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view := mvp_copy_field_m C cmd k #|mvp_key_caps k| q tc.

(** G2: the fields of a copy are the container's fields read at the
    occurrence instance [k.1.2].  Classification reads the raw field (whose
    recursive references carry the container's abstract instance), the
    produced types and sorts are instantiated; [mvp_inst_sorts] instantiates
    only the sorts of a context, so that the raw types stay available to the
    classification in [mvp_fields]. *)
Definition mvp_inst_sorts (u : Instance.t) (T : context) : context :=
  map (fun d => {| decl_name := d.(decl_name); decl_body := d.(decl_body); decl_type := d.(decl_type);
                   decl_sort := subst_instance u d.(decl_sort) |}) T.

(** G7e (E4): the sort annotations that follow the sort of a copy.  In a
    source constructor an occurrence field is typed at the sort of its copy;
    in a container constructor (sorts already instantiated) a recursive
    field is typed at the sort of the copy it refers to, a function field
    at the product sort.  All are the identity when [mvp_cap_sorts_okb]
    holds for the key. *)
Definition mvp_orig_sort (g q : nat) (d : context_decl) : sort :=
  match mvp_occurrence g q d.(decl_type) with
  | Some (_, k) =>
    match mvp_container k with
    | Some cmd => mvp_key_sort k cmd d.(decl_sort)
    | None => d.(decl_sort)
    end
  | None => d.(decl_sort)
  end.

Fixpoint mvp_orig_sorts (g q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_orig_sort g q d) d :: mvp_orig_sorts g (S q) T
  end.

Definition mvp_copy_sort (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_key_sort k cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_key_sort k cmd (subst_instance k.1.2 s2))
  | mk_fixed =>
    (* E2 stage 3 (K1): the reduct of a lifted β-field lives at the source sort of the lift *)
    match mvp_beta_src target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) with
    | Some b => b
    | None => d.(decl_sort)
    end
  end.

Fixpoint mvp_copy_sorts (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort C cmd k q d) d :: mvp_copy_sorts C cmd k (S q) T
  end.

Lemma mvp_orig_sorts_length g q T : #|mvp_orig_sorts g q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.

Lemma mvp_orig_sorts_nth g q T i d : nth_error (mvp_orig_sorts g q T) i = Some d ->
  { d0 : context_decl | nth_error T i = Some d0 /\ d = mvp_set_sort (mvp_orig_sort g (q + i) d0) d0 }.
Proof.
  induction T as [|d0 T IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rewrite Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rewrite -Nat.add_succ_comm.
Qed.

Lemma mvp_orig_sorts_nth_some g q T i d0 : nth_error T i = Some d0 ->
  nth_error (mvp_orig_sorts g q T) i = Some (mvp_set_sort (mvp_orig_sort g (q + i) d0) d0).
Proof.
  induction T as [|d1 T IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. now rewrite Nat.add_0_r.
  - intros h. rewrite (IH _ _ h). now rewrite -Nat.add_succ_comm.
Qed.

Lemma mvp_orig_sorts_app g q T1 T2 :
  mvp_orig_sorts g q (T1 ++ T2) = mvp_orig_sorts g q T1 ++ mvp_orig_sorts g (q + #|T1|) T2.
Proof.
  induction T1 as [|d T1 IH] in q |- *; cbn; [now rewrite Nat.add_0_r|]. now rewrite IH -Nat.add_succ_comm.
Qed.

Lemma mvp_orig_sorts_types g q T : map decl_type (mvp_orig_sorts g q T) = map decl_type T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.

Lemma mvp_copy_sorts_length C cmd k q T : #|mvp_copy_sorts C cmd k q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.

Lemma mvp_copy_sorts_nth C cmd k q T i d : nth_error (mvp_copy_sorts C cmd k q T) i = Some d ->
  { d0 : context_decl | nth_error T i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort C cmd k (q + i) d0) d0 }.
Proof.
  induction T as [|d0 T IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rewrite Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rewrite -Nat.add_succ_comm.
Qed.

Lemma mvp_copy_sorts_app C cmd k q T1 T2 :
  mvp_copy_sorts C cmd k q (T1 ++ T2) = mvp_copy_sorts C cmd k q T1 ++ mvp_copy_sorts C cmd k (q + #|T1|) T2.
Proof.
  induction T1 as [|d T1 IH] in q |- *; cbn; [now rewrite Nat.add_0_r|]. now rewrite IH -Nat.add_succ_comm.
Qed.

Lemma mvp_copy_sorts_types C cmd k q T : map decl_type (mvp_copy_sorts C cmd k q T) = map decl_type T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.

(** E2 stage 3 (K1): no field of the container is a lifted β-field at the
    key (then the sort annotations of the fixed fields are the source's). *)
Fixpoint mvp_fields_noupb (k : mvp_key) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => negb (isSome (mvp_beta_src target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))))) &&
              mvp_fields_noupb k (S q) T
  end.

Definition mvp_key_noupb (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => mvp_fields_noupb k 0 (List.rev c.(cstr_args))) b.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_fields_noupb_types k q T T' : map decl_type T = map decl_type T' ->
  mvp_fields_noupb k q T = mvp_fields_noupb k q T'.
Proof.
  induction T as [|d T IH] in q, T' |- *; destruct T' as [|d' T']; cbn; try discriminate; [reflexivity|].
  intros [= e1 e2]. by rewrite e1 (IH _ _ e2).
Qed.

Lemma mvp_fields_noupb_nth k q T i d : mvp_fields_noupb k q T -> nth_error T i = Some d ->
  mvp_beta_src target (subst (List.rev k.2) (q + i) (subst_instance k.1.2 d.(decl_type))) = None.
Proof.
  induction T as [|d0 T IH] in q, i |- *; [destruct i; discriminate|]. cbn [mvp_fields_noupb].
  move=> /andP [h0 hT]. destruct i as [|i]; cbn.
  - intros [= <-]. rewrite Nat.add_0_r. by destruct (mvp_beta_src _ _).
  - intros h. rewrite -Nat.add_succ_comm. exact (IH _ _ hT h).
Qed.

(** When the capture sort test holds for the key and no field is a lifted
    β-field, nothing changes. *)
Lemma mvp_copy_sorts_id C cmd k q T : mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true ->
  mvp_fields_noupb k q T ->
  mvp_copy_sorts C cmd k q T = T.
Proof.
  intros h. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. move=> /andP [h0 hT]. rewrite (IH _ hT). f_equal.
  rewrite /mvp_copy_sort h. destruct (mvp_beta_src _ _); [discriminate|].
  destruct mvp_classify; rewrite ?mvp_key_sort_id //; apply mvp_set_sort_id.
Qed.

Lemma mvp_orig_sorts_id g q T :
  (forall i d ind k cmd, nth_error T i = Some d -> mvp_occurrence g (q + i) d.(decl_type) = Some (ind, k) ->
     mvp_container k = Some cmd -> mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true) ->
  mvp_orig_sorts g q T = T.
Proof.
  induction T as [|d T IH] in q |- *; intros h; cbn; [reflexivity|]. rewrite IH.
  - intros i d' ind k cmd hi ho hc. apply (h (S i) d' ind k cmd hi); [|exact hc]. now rewrite -Nat.add_succ_comm.
  - f_equal. rewrite /mvp_orig_sort.
    destruct (mvp_occurrence g q d.(decl_type)) as [[ind k]|] eqn:ho; [|apply mvp_set_sort_id].
    destruct (mvp_container k) as [cmd|] eqn:hc; [|apply mvp_set_sort_id].
    rewrite mvp_key_sort_id; [|apply mvp_set_sort_id].
    apply (h 0 d ind k cmd eq_refl); [|exact hc]. now rewrite Nat.add_0_r.
Qed.

(** ** Constructors and bodies *)

Fixpoint mvp_fields (field : nat -> term -> nested_field_view) (q : nat) (T : context)
  (result : nat -> list term) : nested_constructor_view :=
  match T with
  | [] => ncv_result (result q)
  | d :: T => ncv_argument d.(decl_name) d.(decl_sort) Sort.type0 (field q d.(decl_type))
      (mvp_fields field (S q) T result)
  end.

Definition mvp_original_constructor (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field (mvp_first_occ (List.rev c.(cstr_args)))) 0
     (mvp_orig_sorts (mvp_first_occ (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
     (fun q => mvp_params_at mvp_npars q ++ map (nested_map_names mvp_rename) c.(cstr_indices))).

Definition mvp_elimination (b : one_inductive_body) : allowed_eliminations :=
  match b.(ind_kelim) with Some e => e | None => IntoAny end.

(** G4: the compiled originals keep the indices of the source bodies
    (renamed like the constructor results); the copies stay index-free. *)
Definition mvp_index_binder (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := d.(decl_sort); nb_type := nested_map_names mvp_rename d.(decl_type) |}.
Definition mvp_original_indices (b : one_inductive_body) : list nested_binder :=
  List.rev (map mvp_index_binder b.(ind_indices)).

Definition mvp_original_body (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_original_constructor b.(ind_ctors) |}.

(** G5: the copy of a constructor of an indexed container has the container
    result indices under the key substitution (at the instance of the key). *)
Definition mvp_copy_cindices (k : mvp_key) (c : constructor_body) (q : nat) : list term :=
  map (fun t => subst (List.rev k.2) q (subst_instance k.1.2 t)) c.(cstr_indices).

(** G6b: the copy constructor starts with the capture fields (the key's
    telescope, as fixed fields), its result passes them as the leading
    indices of the copy. *)
Definition mvp_copy_constructor C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|mvp_key_caps k| in
  (c.(cstr_name), nested_parameters_prepend (mvp_key_caps k)
     (mvp_fields (mvp_copy_field C cmd k) 0 (mvp_copy_sorts C cmd k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at mvp_npars (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

(** G5: the copy of an indexed container body has the container indices
    under the key substitution; the [i]-th index (outermost first) lies
    below [i] earlier indices. *)
Definition mvp_copy_index_binder (k : mvp_key) (i : nat) (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := subst_instance k.1.2 d.(decl_sort);
     nb_type := subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type)) |}.
Definition mvp_copy_indices (k : mvp_key) (b : one_inductive_body) : list nested_binder :=
  mapi (mvp_copy_index_binder k) (List.rev b.(ind_indices)).

Definition mvp_copy_body C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := mvp_key_caps k; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_key_sort k cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor C cmd k) b.(ind_ctors) |}.

Definition mvp_copies_of (k : mvp_key) : list nested_body_view :=
  match mvp_container k with
  | Some cmd => map (mvp_copy_body k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_param_binder (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := d.(decl_sort); nb_type := d.(decl_type) |}.
Definition mvp_params : list nested_binder := List.rev (map mvp_param_binder md.(ind_params)).
Definition mvp_originals : list nested_body_view := map mvp_original_body md.(ind_bodies).
Definition mvp_copies : list nested_body_view := concat (map mvp_copies_of mvp_keys).

Definition mvp_compile : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) mvp_params mvp_originals mvp_copies.

(** ** G7e (E4): the compiler as it was before the sort of a copy could be lifted

    [mvp_compile_ref] is the compiler of G7e-1 and before: a copy has the
    instantiated sort of its container body, and every field keeps the
    sort annotation of the source.  It is a reference only (nothing is
    proved about its output); [mvp_compile_ref_eq] says that [mvp_compile]
    is this very block as soon as every key passes [mvp_cap_sorts_okb],
    which the capture gate required before E4. *)
Definition mvp_ref_copy_field_m (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (subst_instance k.1.2 s2)
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    mvp_view_of_term target mvp_instance (mvp_beta_or target (subst (List.rev k.2) q (subst_instance k.1.2 tc)))
  end.
Definition mvp_ref_copy_field (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view := mvp_ref_copy_field_m C cmd k #|mvp_key_caps k| q tc.
Definition mvp_ref_original_constructor (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field (mvp_first_occ (List.rev c.(cstr_args)))) 0 (List.rev c.(cstr_args))
     (fun q => mvp_params_at mvp_npars q ++ map (nested_map_names mvp_rename) c.(cstr_indices))).
Definition mvp_ref_original_body (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_ref_original_constructor b.(ind_ctors) |}.
Definition mvp_ref_copy_constructor C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|mvp_key_caps k| in
  (c.(cstr_name), nested_parameters_prepend (mvp_key_caps k)
     (mvp_fields (mvp_ref_copy_field C cmd k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))
       (fun q => mvp_params_at mvp_npars (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).
Definition mvp_ref_copy_body C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := mvp_key_caps k; nbv_indices := mvp_copy_indices k b;
     nbv_sort := subst_instance k.1.2 b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_ref_copy_constructor C cmd k) b.(ind_ctors) |}.
Definition mvp_ref_copies_of (k : mvp_key) : list nested_body_view :=
  match mvp_container k with
  | Some cmd => map (mvp_ref_copy_body k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.
Definition mvp_ref_originals : list nested_body_view := map mvp_ref_original_body md.(ind_bodies).
Definition mvp_ref_copies : list nested_body_view := concat (map mvp_ref_copies_of mvp_keys).
Definition mvp_compile_ref : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) mvp_params mvp_ref_originals mvp_ref_copies.

Lemma mvp_fields_ext (f f' : nat -> term -> nested_field_view) q T res :
  (forall q t, f q t = f' q t) -> mvp_fields f q T res = mvp_fields f' q T res.
Proof. intros h. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite h IH. Qed.

Lemma mvp_copy_field_ref C cmd k q tc : mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true ->
  mvp_copy_field C cmd k q tc = mvp_ref_copy_field C cmd k q tc.
Proof.
  intros h. rewrite /mvp_copy_field /mvp_ref_copy_field /mvp_copy_field_m /mvp_ref_copy_field_m.
  destruct mvp_classify; rewrite ?(mvp_key_sort_id _ _ _ h) //.
Qed.

Lemma mvp_inst_sorts_types u T : map decl_type (mvp_inst_sorts u T) = map decl_type T.
Proof. rewrite /mvp_inst_sorts map_map. reflexivity. Qed.

Lemma mvp_fields_noupb_inst k q u T :
  mvp_fields_noupb k q (List.rev (mvp_inst_sorts u T)) = mvp_fields_noupb k q (List.rev T).
Proof. apply mvp_fields_noupb_types. by rewrite !map_rev mvp_inst_sorts_types. Qed.

Lemma mvp_copy_body_ref C cmd k b : mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true ->
  forallb (fun c => mvp_fields_noupb k 0 (List.rev c.(cstr_args))) b.(ind_ctors) ->
  mvp_copy_body C cmd k b = mvp_ref_copy_body C cmd k b.
Proof.
  intros h hn. rewrite /mvp_copy_body /mvp_ref_copy_body (mvp_key_sort_id _ _ _ h). f_equal.
  apply map_ext_in. intros c hc. rewrite /mvp_copy_constructor /mvp_ref_copy_constructor (mvp_copy_sorts_id _ _ _ _ _ h).
  { rewrite mvp_fields_noupb_inst. exact (proj1 (forallb_forall _ _) hn c hc). }
  f_equal. f_equal. apply mvp_fields_ext. intros q t. exact (mvp_copy_field_ref C cmd k q t h).
Qed.

Lemma mvp_copies_ref :
  (forall k cmd, In k mvp_keys -> mvp_container k = Some cmd -> mvp_cap_sorts_okb (mvp_key_caps k) k.1.2 cmd = true) ->
  (forall k cmd, In k mvp_keys -> mvp_container k = Some cmd -> mvp_key_noupb k cmd) ->
  mvp_copies = mvp_ref_copies.
Proof.
  intros h hn. rewrite /mvp_copies /mvp_ref_copies. f_equal. apply map_ext_in. intros k hk.
  rewrite /mvp_copies_of /mvp_ref_copies_of. destruct (mvp_container k) as [cmd|] eqn:hc; [|reflexivity].
  apply map_ext_in. intros b hb. apply (mvp_copy_body_ref _ _ _ _ (h k cmd hk hc)).
  exact (proj1 (forallb_forall _ _) (hn k cmd hk hc) b hb).
Qed.

(** ** E2 stage 3 (K1): the previous compiler, kept as a reference

    Textual copy of the compilation chain as it stood before stage 3: the
    recogniser is [mvp_iocc_s2], a β-field is read through [mvp_beta_or_s2]
    and the sort annotation of a fixed copy field is the declared one.
    [mvp_compile_eq_s2] below proves that the stage 3 compiler produces the
    same target whenever the two recognisers agree on the source fields and
    no copy field is a β-field of the new compiler only. *)

Definition mvp_genuine_s2 (t : term) : bool := mvp_iocc_s2 Σ kn t && negb (no_ind_occ kn t).

Fixpoint mvp_first_occ_s2 (T : context) : nat :=
  match T with
  | [] => 0
  | d :: T => if mvp_genuine_s2 d.(decl_type) then 0 else S (mvp_first_occ_s2 T)
  end.

Definition mvp_occurrence_s2 (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc_s2 Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => nested_map_names mvp_rename (mvp_abstract (mvp_occ_captures q (tInd ind u args)) q a))
          (firstn (mvp_ind_npars ind args) args)))
    | _ => None
    end
  else None.

Fixpoint mvp_field_keys_s2 (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T =>
    match mvp_occurrence_s2 g q d.(decl_type) with
    | Some (_, k) => k :: mvp_field_keys_s2 g (S q) T
    | None => mvp_field_keys_s2 g (S q) T
    end
  end.

Definition mvp_ctor_keys_s2 (T : context) : list mvp_key := mvp_field_keys_s2 (mvp_first_occ_s2 T) 0 T.

Definition mvp_keys_s2 : list mvp_key :=
  mvp_dedup (concat (map (fun b => concat (map (fun c => mvp_ctor_keys_s2 (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

Definition mvp_base_s2 (k : mvp_key) : nat := mvp_base_in mvp_keys_s2 k.

Fixpoint mvp_fields_caps_s2 (Tc : context) (g q : nat) (T : context) (k : mvp_key) : option (list nested_binder) :=
  match T with
  | [] => None
  | d :: T =>
    match mvp_occurrence_s2 g q d.(decl_type) with
    | Some (_, k') =>
      if k == k' then Some (mvp_cap_binders Tc q (mvp_occ_captures q d.(decl_type)))
      else mvp_fields_caps_s2 Tc g (S q) T k
    | None => mvp_fields_caps_s2 Tc g (S q) T k
    end
  end.

Definition mvp_ctor_caps_s2 (c : constructor_body) (k : mvp_key) : option (list nested_binder) :=
  let Tc := List.rev c.(cstr_args) in mvp_fields_caps_s2 Tc (mvp_first_occ_s2 Tc) 0 Tc k.

Definition mvp_key_caps_s2 (k : mvp_key) : list nested_binder :=
  match mvp_first_some (concat (map (fun b => map (fun c => mvp_ctor_caps_s2 c k) b.(ind_ctors)) md.(ind_bodies))) with
  | Some caps => caps
  | None => []
  end.

Definition mvp_key_sort_s2 (k : mvp_key) (cmd : mutual_inductive_body) (s : sort) : sort :=
  mvp_cap_sort (mvp_key_caps_s2 k) k.1.2 cmd s.

Definition mvp_original_field_s2 (g q : nat) (t : term) : nested_field_view :=
  match mvp_occurrence_s2 g q t with
  | Some (ind, k) =>
    nfv_container ind (k.1.2) k.2 (mvp_params_at mvp_npars q)
      (map tRel (List.rev (mvp_occ_captures q t)) ++ mvp_occ_indices t) (mvp_base_s2 k + ind.(inductive_ind))
  | None => mvp_view_of_term target mvp_instance (nested_map_names mvp_rename t)
  end.

Definition mvp_copy_field_m_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base_s2 k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_key_sort_s2 k cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    mvp_view_of_term target mvp_instance (mvp_beta_or_s2 target (subst (List.rev k.2) q (subst_instance k.1.2 tc)))
  end.

Definition mvp_copy_field_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view := mvp_copy_field_m_s2 C cmd k #|mvp_key_caps_s2 k| q tc.

Definition mvp_orig_sort_s2 (g q : nat) (d : context_decl) : sort :=
  match mvp_occurrence_s2 g q d.(decl_type) with
  | Some (_, k) =>
    match mvp_container k with
    | Some cmd => mvp_key_sort_s2 k cmd d.(decl_sort)
    | None => d.(decl_sort)
    end
  | None => d.(decl_sort)
  end.

Fixpoint mvp_orig_sorts_s2 (g q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_orig_sort_s2 g q d) d :: mvp_orig_sorts_s2 g (S q) T
  end.

Definition mvp_copy_sort_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_key_sort_s2 k cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb (mvp_key_caps_s2 k) k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_key_sort_s2 k cmd (subst_instance k.1.2 s2))
  | mk_fixed =>
    d.(decl_sort)
  end.

Fixpoint mvp_copy_sorts_s2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_s2 C cmd k q d) d :: mvp_copy_sorts_s2 C cmd k (S q) T
  end.

Definition mvp_original_constructor_s2 (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field_s2 (mvp_first_occ_s2 (List.rev c.(cstr_args)))) 0
     (mvp_orig_sorts_s2 (mvp_first_occ_s2 (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
     (fun q => mvp_params_at mvp_npars q ++ map (nested_map_names mvp_rename) c.(cstr_indices))).

Definition mvp_original_body_s2 (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_original_constructor_s2 b.(ind_ctors) |}.

Definition mvp_copy_constructor_s2 C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|mvp_key_caps_s2 k| in
  (c.(cstr_name), nested_parameters_prepend (mvp_key_caps_s2 k)
     (mvp_fields (mvp_copy_field_s2 C cmd k) 0 (mvp_copy_sorts_s2 C cmd k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at mvp_npars (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_s2 C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := mvp_key_caps_s2 k; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_key_sort_s2 k cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_s2 C cmd k) b.(ind_ctors) |}.

Definition mvp_copies_of_s2 (k : mvp_key) : list nested_body_view :=
  match mvp_container k with
  | Some cmd => map (mvp_copy_body_s2 k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_originals_s2 : list nested_body_view := map mvp_original_body_s2 md.(ind_bodies).

Definition mvp_copies_s2 : list nested_body_view := concat (map mvp_copies_of_s2 mvp_keys_s2).

Definition mvp_compile_s2 : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) mvp_params mvp_originals_s2 mvp_copies_s2.

(** No copy field of the key is a β-field of the stage 3 compiler only. *)
Fixpoint mvp_fields_nonewb (k : mvp_key) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (isSome (mvp_beta_s2 target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)))) ||
     negb (isSome (mvp_beta target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)))))) &&
    mvp_fields_nonewb k (S q) T
  end.

Definition mvp_key_nonewb (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => mvp_fields_nonewb k 0 (List.rev c.(cstr_args))) b.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_fields_nonewb_types k q T T' : map decl_type T = map decl_type T' ->
  mvp_fields_nonewb k q T = mvp_fields_nonewb k q T'.
Proof.
  induction T as [|d T IH] in q, T' |- *; destruct T' as [|d' T']; cbn; try discriminate; [reflexivity|].
  intros [= e1 e2]. by rewrite e1 (IH _ _ e2).
Qed.

(** Without a new β-field, no field crosses a lift. *)
Lemma mvp_fields_nonewb_noup k q T : mvp_fields_nonewb k q T -> mvp_fields_noupb k q T.
Proof.
  induction T as [|d T IH] in q |- *; [done|]. cbn [mvp_fields_nonewb mvp_fields_noupb].
  move=> /andP [h0 hT]. rewrite (IH _ hT) andb_true_r.
  destruct (mvp_beta_src target _) as [s|] eqn:es; [|reflexivity].
  destruct (mvp_beta_src_some _ _ _ es) as [e1 [t' e2]]. by rewrite e1 e2 in h0.
Qed.

(** The two recognisers agree on every field of the source block. *)
Definition mvp_src_iocc_eq : Prop :=
  forall b c d, In b md.(ind_bodies) -> In c b.(ind_ctors) -> In d c.(cstr_args) ->
  mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type).

Lemma mvp_fields_ext_in (f f' : nat -> term -> nested_field_view) q T res :
  (forall d, In d T -> forall q, f q d.(decl_type) = f' q d.(decl_type)) ->
  mvp_fields f q T res = mvp_fields f' q T res.
Proof.
  induction T as [|d T IH] in q |- *; intros h; cbn; [reflexivity|].
  have hT : forall d', In d' T -> forall q, f q d'.(decl_type) = f' q d'.(decl_type) by (intros d' hd; apply h; now right).
  by rewrite (h d (or_introl eq_refl)) (IH (S q) hT).
Qed.

Section K1Invariance.
Context (hi : mvp_src_iocc_eq).

Lemma mvp_src_iocc_rev b c : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  forall d, In d (List.rev c.(cstr_args)) -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type).
Proof. intros hb hc d hd. apply In_rev in hd. exact (hi b c d hb hc hd). Qed.

Lemma mvp_first_occ_eq_s2 T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type)) ->
  mvp_first_occ T = mvp_first_occ_s2 T.
Proof.
  induction T as [|d T IH]; intros h; [reflexivity|]. cbn [mvp_first_occ mvp_first_occ_s2].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_s2 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  by rewrite /mvp_genuine /mvp_genuine_s2 (h d (or_introl eq_refl)) (IH hT).
Qed.

Lemma mvp_occurrence_eq_s2 g q t : mvp_iocc Σ kn t = mvp_iocc_s2 Σ kn t ->
  mvp_occurrence g q t = mvp_occurrence_s2 g q t.
Proof. intros h. by rewrite /mvp_occurrence /mvp_occurrence_s2 h. Qed.

Lemma mvp_field_keys_eq_s2 g q T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type)) ->
  mvp_field_keys g q T = mvp_field_keys_s2 g q T.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_field_keys mvp_field_keys_s2].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_s2 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  by rewrite (mvp_occurrence_eq_s2 _ _ _ (h d (or_introl eq_refl))) (IH (S q) hT).
Qed.

(** I1 (recognition): the key set is the previous one. *)
Lemma mvp_keys_eq_s2 : mvp_keys = mvp_keys_s2.
Proof.
  rewrite /mvp_keys /mvp_keys_s2. f_equal. f_equal. apply map_ext_in => b hb. f_equal. apply map_ext_in => c hc.
  rewrite /mvp_ctor_keys /mvp_ctor_keys_s2 (mvp_first_occ_eq_s2 _ (mvp_src_iocc_rev b c hb hc)).
  exact (mvp_field_keys_eq_s2 _ _ _ (mvp_src_iocc_rev b c hb hc)).
Qed.

Lemma mvp_base_eq_s2 k : mvp_base k = mvp_base_s2 k.
Proof. by rewrite /mvp_base /mvp_base_s2 mvp_keys_eq_s2. Qed.

Lemma mvp_fields_caps_eq_s2 Tc g q T k :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type)) ->
  mvp_fields_caps Tc g q T k = mvp_fields_caps_s2 Tc g q T k.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_fields_caps mvp_fields_caps_s2].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_s2 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  by rewrite (mvp_occurrence_eq_s2 _ _ _ (h d (or_introl eq_refl))) (IH (S q) hT).
Qed.

Lemma mvp_key_caps_eq_s2 k : mvp_key_caps k = mvp_key_caps_s2 k.
Proof.
  rewrite /mvp_key_caps /mvp_key_caps_s2.
  have -> : concat (map (fun b => map (fun c => mvp_ctor_caps c k) b.(ind_ctors)) md.(ind_bodies)) =
            concat (map (fun b => map (fun c => mvp_ctor_caps_s2 c k) b.(ind_ctors)) md.(ind_bodies)); [|reflexivity].
  f_equal. apply map_ext_in => b hb. apply map_ext_in => c hc.
  rewrite /mvp_ctor_caps /mvp_ctor_caps_s2. cbv zeta. rewrite (mvp_first_occ_eq_s2 _ (mvp_src_iocc_rev b c hb hc)).
  exact (mvp_fields_caps_eq_s2 _ _ _ _ _ (mvp_src_iocc_rev b c hb hc)).
Qed.

Lemma mvp_key_sort_eq_s2 k cmd s : mvp_key_sort k cmd s = mvp_key_sort_s2 k cmd s.
Proof. by rewrite /mvp_key_sort /mvp_key_sort_s2 mvp_key_caps_eq_s2. Qed.

Lemma mvp_original_field_eq_s2 g q t : mvp_iocc Σ kn t = mvp_iocc_s2 Σ kn t ->
  mvp_original_field g q t = mvp_original_field_s2 g q t.
Proof.
  intros h. rewrite /mvp_original_field /mvp_original_field_s2 (mvp_occurrence_eq_s2 _ _ _ h).
  destruct (mvp_occurrence_s2 g q t) as [[ind k]|]; [|reflexivity]. by rewrite mvp_base_eq_s2.
Qed.

Lemma mvp_orig_sorts_eq_s2 g q T :
  (forall d, In d T -> mvp_iocc Σ kn d.(decl_type) = mvp_iocc_s2 Σ kn d.(decl_type)) ->
  mvp_orig_sorts g q T = mvp_orig_sorts_s2 g q T.
Proof.
  induction T as [|d T IH] in q |- *; intros h; [reflexivity|]. cbn [mvp_orig_sorts mvp_orig_sorts_s2].
  have hT : forall d', In d' T -> mvp_iocc Σ kn d'.(decl_type) = mvp_iocc_s2 Σ kn d'.(decl_type) by (intros d' hd; apply h; now right).
  rewrite (IH (S q) hT). f_equal. f_equal.
  rewrite /mvp_orig_sort /mvp_orig_sort_s2 (mvp_occurrence_eq_s2 _ _ _ (h d (or_introl eq_refl))).
  destruct (mvp_occurrence_s2 g q _) as [[ind k]|]; [|reflexivity].
  destruct (mvp_container k); [|reflexivity]. apply mvp_key_sort_eq_s2.
Qed.

Lemma mvp_original_constructor_eq_s2 b c : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  mvp_original_constructor c = mvp_original_constructor_s2 c.
Proof.
  intros hb hc. have h := mvp_src_iocc_rev b c hb hc.
  rewrite /mvp_original_constructor /mvp_original_constructor_s2.
  rewrite -(mvp_first_occ_eq_s2 _ h) -(mvp_orig_sorts_eq_s2 _ _ _ h). f_equal.
  apply mvp_fields_ext_in. intros d' hd' q.
  have hin : In d'.(decl_type) (map decl_type (List.rev c.(cstr_args))).
  { rewrite -(mvp_orig_sorts_types (mvp_first_occ (List.rev c.(cstr_args))) 0). now apply in_map. }
  apply in_map_iff in hin as [d [e hd]]. rewrite -e. apply mvp_original_field_eq_s2. exact (h d hd).
Qed.

Lemma mvp_originals_eq_s2 : mvp_originals = mvp_originals_s2.
Proof.
  apply map_ext_in => b hb. rewrite /mvp_original_body /mvp_original_body_s2. f_equal.
  apply map_ext_in => c hc. exact (mvp_original_constructor_eq_s2 b c hb hc).
Qed.

Lemma mvp_copy_fields_eq_s2 C cmd k T res : forall q, mvp_fields_nonewb k q T ->
  mvp_fields (mvp_copy_field C cmd k) q (mvp_copy_sorts C cmd k q T) res =
  mvp_fields (mvp_copy_field_s2 C cmd k) q (mvp_copy_sorts_s2 C cmd k q T) res.
Proof.
  induction T as [|d T IH]; intros q; [reflexivity|]. cbn [mvp_fields_nonewb]. move=> /andP [h0 hT].
  cbn [mvp_copy_sorts mvp_copy_sorts_s2 mvp_fields mvp_set_sort decl_name decl_sort decl_type]. rewrite (IH _ hT).
  have hb : mvp_beta_s2 target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) = None ->
            mvp_beta target (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) = None.
  { intros e. rewrite e in h0. cbn in h0. by destruct (mvp_beta target _). }
  f_equal.
  - rewrite /mvp_copy_sort /mvp_copy_sort_s2. destruct mvp_classify; rewrite ?mvp_key_sort_eq_s2 ?mvp_key_caps_eq_s2 //.
    destruct (mvp_beta_src target _) as [s|] eqn:es; [|reflexivity].
    destruct (mvp_beta_src_some _ _ _ es) as [e1 [t' e2]]. by rewrite (hb e1) in e2.
  - rewrite /mvp_copy_field /mvp_copy_field_s2 /mvp_copy_field_m /mvp_copy_field_m_s2. cbv zeta. rewrite -mvp_key_caps_eq_s2.
    destruct mvp_classify; rewrite -?mvp_base_eq_s2 -?mvp_key_sort_eq_s2 -?mvp_key_caps_eq_s2 //.
    by rewrite (mvp_beta_or_of_s2 _ _ hb).
Qed.

Lemma mvp_copy_body_eq_s2 C cmd k b :
  forallb (fun c => mvp_fields_nonewb k 0 (List.rev c.(cstr_args))) b.(ind_ctors) ->
  mvp_copy_body C cmd k b = mvp_copy_body_s2 C cmd k b.
Proof.
  intros h. rewrite /mvp_copy_body /mvp_copy_body_s2 -mvp_key_caps_eq_s2 -mvp_key_sort_eq_s2. f_equal.
  apply map_ext_in => c hc. rewrite /mvp_copy_constructor /mvp_copy_constructor_s2. cbv zeta.
  rewrite -mvp_key_caps_eq_s2. f_equal. f_equal. apply mvp_copy_fields_eq_s2.
  rewrite (mvp_fields_nonewb_types _ _ _ (List.rev c.(cstr_args))); [by rewrite !map_rev mvp_inst_sorts_types|].
  exact (proj1 (forallb_forall _ _) h c hc).
Qed.

Lemma mvp_copies_eq_s2 :
  (forall k cmd, In k mvp_keys_s2 -> mvp_container k = Some cmd -> mvp_key_nonewb k cmd) ->
  mvp_copies = mvp_copies_s2.
Proof.
  intros hn. rewrite /mvp_copies /mvp_copies_s2 mvp_keys_eq_s2. f_equal. apply map_ext_in => k hk.
  rewrite /mvp_copies_of /mvp_copies_of_s2. destruct (mvp_container k) as [cmd|] eqn:hc; [|reflexivity].
  apply map_ext_in => b hb. apply mvp_copy_body_eq_s2. exact (proj1 (forallb_forall _ _) (hn k cmd hk hc) b hb).
Qed.

(** I2 (compiler): the compiled target is the previous one. *)
Theorem mvp_compile_eq_s2 :
  (forall k cmd, In k mvp_keys_s2 -> mvp_container k = Some cmd -> mvp_key_nonewb k cmd) ->
  mvp_compile = mvp_compile_s2.
Proof. intros hn. by rewrite /mvp_compile /mvp_compile_s2 mvp_originals_eq_s2 (mvp_copies_eq_s2 hn). Qed.

End K1Invariance.

End Compile.

(** ** G5: index-free containers compile as before *)

Lemma mvp_ind_npars_occ Σ kn ind u args : nested_occ Σ kn (tInd ind u args) -> mvp_ind_npars Σ ind args = #|args|.
Proof.
  rewrite /mvp_ind_npars /nested_occ. move/andP => [_].
  destruct lookup_global as [[|c]|]; try reflexivity; try discriminate.
  destruct nth_error; [|discriminate]. move/andP => [hc _].
  move: hc. rewrite /nested_container. move/andP => [/andP [/andP [/andP [/Nat.eqb_eq -> _] _] _] _].
  reflexivity.
Qed.

Lemma mvp_occ_indices_occ Σ kn target t : nested_occ Σ kn t -> mvp_occ_indices Σ kn target t = [].
Proof.
  destruct t; try reflexivity. intros h. rewrite /mvp_occ_indices (mvp_ind_npars_occ _ _ _ _ _ h).
  now rewrite skipn_all.
Qed.

Lemma mvp_firstn_occ Σ kn ind u args : nested_occ Σ kn (tInd ind u args) ->
  firstn (mvp_ind_npars Σ ind args) args = args.
Proof. intros h. rewrite (mvp_ind_npars_occ _ _ _ _ _ h). apply firstn_all. Qed.

Lemma mvp_uniform_rec_spec C uv n ics d t b idx : mvp_uniform_rec C uv n ics d t = Some (b, idx) ->
  t = tInd (mkInd C b) uv (mvp_params_at n d ++ idx) /\ #|idx| = nth b ics 0.
Proof.
  destruct t; try discriminate. cbn.
  destruct (eqb_spec (inductive_mind ind) C) as [e1|]; cbn; [|discriminate].
  destruct (eqb_spec ui uv) as [->|]; cbn; [|discriminate].
  destruct (eqb_spec (firstn n args) (mvp_params_at n d)) as [e3|]; cbn; [|discriminate].
  destruct (eqb_spec #|args| (n + nth (inductive_ind ind) ics 0)) as [e4|]; cbn; [|discriminate].
  intros [= <- <-]. destruct ind; cbn in *; subst. rewrite -e3 firstn_skipn. split; [reflexivity|].
  rewrite length_skipn e4. have := f_equal (@length _) e3. rewrite length_firstn.
  unfold mvp_params_at. rewrite length_map length_seq. lia.
Qed.

Lemma mvp_uniform_rec_canonical C uv n ics d j : nth j ics 0 = 0 ->
  mvp_uniform_rec C uv n ics d (tInd (mkInd C j) uv (mvp_params_at n d)) = Some (j, []).
Proof.
  intros h. cbn. rewrite !eqb_refl h. cbn.
  have hl : #|mvp_params_at n d| = n by rewrite /mvp_params_at length_map length_seq.
  rewrite firstn_all2; [lia|]. rewrite eqb_refl hl Nat.add_0_r eqb_refl skipn_all2; [lia|]. reflexivity.
Qed.

Definition mvp_index_free (cmd : mutual_inductive_body) : Prop := forall b, nth b (mvp_icounts cmd) 0 = 0.

Lemma mvp_index_free_of cmd : forallb (fun b => is_nil b.(ind_indices)) cmd.(ind_bodies) -> mvp_index_free cmd.
Proof.
  rewrite /mvp_index_free /mvp_icounts. intros h b.
  destruct (nth_in_or_default b (map (fun b => #|ind_indices b|) (ind_bodies cmd)) 0) as [hin|e]; [|now rewrite e].
  apply in_map_iff in hin as [x [<- hx]]. move/forallb_forall: h => /(_ x hx). by destruct (ind_indices x).
Qed.

Lemma mvp_classify_rec C uv n ics d t b idx : mvp_classify C uv n ics d t = mk_rec b idx ->
  t = tInd (mkInd C b) uv (mvp_params_at n d ++ idx) /\ #|idx| = nth b ics 0.
Proof.
  unfold mvp_classify. destruct (mvp_uniform_rec C uv n ics d t) as [[b' idx']|] eqn:e.
  - intros [= <- <-]. now apply mvp_uniform_rec_spec.
  - destruct t; try discriminate. destruct Sort.is_propositional; [discriminate|].
    destruct (mvp_uniform_rec C uv n ics (S d) t2) as [[]|]; discriminate.
Qed.

Lemma mvp_classify_pi C uv n ics d t na s1 s2 X b idx : mvp_classify C uv n ics d t = mk_pi na s1 s2 X b idx ->
  t = tProd na s1 s2 X (tInd (mkInd C b) uv (mvp_params_at n (S d) ++ idx)) /\ Sort.is_propositional s2 = false /\
  #|idx| = nth b ics 0.
Proof.
  unfold mvp_classify. destruct (mvp_uniform_rec C uv n ics d t) as [[]|]; [discriminate|].
  destruct t; try discriminate. destruct Sort.is_propositional eqn:p; [discriminate|].
  destruct (mvp_uniform_rec C uv n ics (S d) t2) as [[b' idx']|] eqn:e; [|discriminate].
  intros [= <- <- <- <- <- <-]. destruct (mvp_uniform_rec_spec _ _ _ _ _ _ _ _ e) as [-> h].
  now split.
Qed.

Lemma mvp_classify_rec_free C uv n ics d t b idx : (forall b, nth b ics 0 = 0) -> mvp_classify C uv n ics d t = mk_rec b idx ->
  t = tInd (mkInd C b) uv (mvp_params_at n d) /\ idx = [].
Proof.
  intros hf h. destruct (mvp_classify_rec _ _ _ _ _ _ _ _ h) as [-> hl]. rewrite hf in hl.
  destruct idx; [|discriminate]. now rewrite app_nil_r.
Qed.

Lemma mvp_classify_pi_free C uv n ics d t na s1 s2 X b idx : (forall b, nth b ics 0 = 0) ->
  mvp_classify C uv n ics d t = mk_pi na s1 s2 X b idx ->
  t = tProd na s1 s2 X (tInd (mkInd C b) uv (mvp_params_at n (S d))) /\ Sort.is_propositional s2 = false /\ idx = [].
Proof.
  intros hf h. destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ h) as [-> [hp hl]]. rewrite hf in hl.
  destruct idx; [|discriminate]. now rewrite app_nil_r.
Qed.

Lemma mvp_copy_indices_nil k b : b.(ind_indices) = [] -> mvp_copy_indices k b = [].
Proof. intros h. now rewrite /mvp_copy_indices h. Qed.

Lemma mvp_copy_cindices_nil k c q : c.(cstr_indices) = [] -> mvp_copy_cindices k c q = [].
Proof. intros h. now rewrite /mvp_copy_cindices h. Qed.

Lemma nested_container_body_indices cmd n b : nested_container cmd n -> In b cmd.(ind_bodies) ->
  b.(ind_indices) = [] /\ forall c, In c b.(ind_ctors) -> c.(cstr_indices) = [].
Proof.
  move/andP => [_ /forallb_forall h] hb. move: (h b hb) => /andP [/andP [hi _] /forallb_forall hc].
  split; [by destruct (ind_indices b)|]. intros c hc'. move: (hc c hc') => /andP [hci _].
  by destruct (cstr_indices c).
Qed.

Lemma nested_container_index_free cmd n : nested_container cmd n -> mvp_index_free cmd.
Proof.
  intros h. apply mvp_index_free_of. apply/forallb_forall => b hb.
  by rewrite (proj1 (nested_container_body_indices _ _ _ h hb)).
Qed.

(** G5: an indexed occurrence splits at the container's parameter count. *)
Lemma mvp_iocc_split Σ kn ind u args : mvp_iocc Σ kn (tInd ind u args) ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\ mvp_icontainer cdecl /\
    mvp_ind_npars Σ ind args = cdecl.(ind_npars) /\ #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    forallb (mvp_key_arg kn) (firstn cdecl.(ind_npars) args) /\ forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args) /\
    inductive_mind ind <> kn.
Proof.
  intros h. destruct (proj1 (mvp_iocc_spec _ _ _) h) as (ind' & u' & args' & cdecl & idecl & e & hk & hl & hb & hc & hn & ha & hi).
  injection e as <- <- <-. exists cdecl, idecl. rewrite /mvp_ind_npars hl.
  repeat split; try assumption. exact (proj2 (mvp_icontainer_spec _) hc).
Qed.

Lemma mvp_iocc_split_at Σ kn ind u args cdecl idecl : mvp_iocc Σ kn (tInd ind u args) ->
  lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) ->
  nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  mvp_icontainer cdecl /\
    mvp_ind_npars Σ ind args = cdecl.(ind_npars) /\ #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    forallb (mvp_key_arg kn) (firstn cdecl.(ind_npars) args) /\ forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args) /\
    inductive_mind ind <> kn.
Proof.
  intros h hl hb. destruct (mvp_iocc_split _ _ _ _ _ h) as (c & i & hl' & hb' & r).
  rewrite hl in hl'. injection hl' as <-. rewrite hb in hb'. injection hb' as <-. exact r.
Qed.

Lemma mvp_iocc_lookup Σ kn ind u args : mvp_iocc Σ kn (tInd ind u args) ->
  match lookup_global Σ ind.(inductive_mind) with
  | Some (InductiveDecl cdecl) => nth_error cdecl.(ind_bodies) ind.(inductive_ind) <> None
  | _ => False
  end.
Proof.
  intros h. destruct (mvp_iocc_split _ _ _ _ _ h) as (c & i & hl & hb & _). rewrite hl hb. discriminate.
Qed.

