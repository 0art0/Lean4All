(* Distributed under the terms of the MIT license. *)
(** The checker may infer convertible, rather than syntactically equal, sorts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateEnvUniverses TemplateDirectInductiveSorts TemplateDirectConstructorCheck
  TemplateDirectBlockConstructors TemplateConstructorReadback PCUICTelescopeType.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma direct_eq_sort_propositional constraints s t (same : eq_sort constraints s t) :
  Sort.is_propositional s = Sort.is_propositional t.
Proof. destruct s, t; cbn in *; contradiction || reflexivity. Qed.

Lemma direct_propositional_sorts constraints ss tt
    (same : Forall2 (eq_sort constraints) ss tt) :
  forallb Sort.is_propositional ss = forallb Sort.is_propositional tt.
Proof. induction same; cbn; [reflexivity|now rw (direct_eq_sort_propositional _ _ _ H) IHsame]. Qed.

Lemma direct_prop_elimination_sorts constraints finite ss tt
    (same : Forall2 (Forall2 (eq_sort constraints)) ss tt) :
  elim_sort_prop_ind finite ss = elim_sort_prop_ind finite tt.
Proof.
  destruct same as [|s t ss tt head tail]; [reflexivity|].
  destruct tail; cbn [elim_sort_prop_ind]; [now rw (direct_propositional_sorts _ _ _ head)|reflexivity].
Qed.

Lemma direct_smaller_sorts constraints ss tt s
    (same : Forall2 (Forall2 (eq_sort constraints)) ss tt) :
  check_constructors_smaller constraints ss s -> check_constructors_smaller constraints tt s.
Proof.
  assert (each : forall xs ys, Forall2 (eq_sort constraints) xs ys ->
    Forall (fun x => constructor_arg_smaller constraints x s) xs ->
    Forall (fun y => constructor_arg_smaller constraints y s) ys).
  { intros xs ys related. induction related; intros small; inversion small; subst; constructor.
    - eapply eq_constructor_arg_smaller; eassumption.
    - now apply IHrelated. }
  intros small. induction same as [|x y xs ys head tail ih]; inversion small; subst; constructor.
  - eapply each; eassumption.
  - now apply ih.
Qed.

Lemma direct_sortss_symmetric constraints ss tt :
  Forall2 (Forall2 (eq_sort constraints)) ss tt -> Forall2 (Forall2 (eq_sort constraints)) tt ss.
Proof.
  intros same. induction same; constructor; [|assumption].
  induction H; constructor; [now symmetry|assumption].
Qed.

Lemma direct_inductive_sorts_transport constraints kelim ctors ss tt finite s
    (same : Forall2 (Forall2 (eq_sort constraints)) ss tt) :
  direct_inductive_sorts constraints kelim ctors ss finite s =
  direct_inductive_sorts constraints kelim ctors tt finite s.
Proof.
  assert (empty : match kelim, ss with None, [] => true | _, _ => false end =
    match kelim, tt with None, [] => true | _, _ => false end).
  { destruct same; destruct kelim; reflexivity. }
  unfold direct_inductive_sorts, direct_prepared_inductive_sorts. rw empty.
  destruct (Sort.to_family s); [reflexivity| |].
  - now rw (direct_prop_elimination_sorts _ _ _ _ same).
  - destruct (prepared_constructors_smaller_dec (prepare_universes constraints) ss s) as [left|left],
      (prepared_constructors_smaller_dec (prepare_universes constraints) tt s) as [right|right]; try reflexivity.
    + exfalso. apply right. exact (direct_smaller_sorts _ _ _ _ same left).
    + exfalso. apply left. exact (direct_smaller_sorts _ _ _ _ (direct_sortss_symmetric _ _ _ same) right).
Qed.

Lemma direct_assumption_sorts_compare constraints args ss
    (same : Forall2 (eq_sort constraints) (map decl_sort args) ss) :
  exists tt, direct_assumption_sorts (trans_local args) ss = Some tt /\
    Forall2 (eq_sort constraints) (assumption_sorts args) tt.
Proof.
  induction args as [|[na b A s] args ih] in ss, same |- *; inversion same; subst.
  - exists []. split; [reflexivity|constructor].
  - match goal with H : Forall2 _ (map decl_sort args) ?rest |- _ =>
      destruct (ih rest H) as [tt [computed tail]] end.
    destruct b; cbn [trans_local map direct_assumption_sorts trans_decl assumption_sorts]; rw computed; cbn.
    + exists tt. now split.
    + exists (y :: tt). split; [reflexivity|constructor; assumption].
Qed.

Lemma direct_constructor_sortss_compare constraints kn ninds npars u cds datas
    (same : Forall2 (fun cd data => trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
      Forall2 (eq_sort constraints) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas) :
  exists sortss, direct_constructor_sortss datas = Some sortss /\
    Forall2 (Forall2 (eq_sort constraints)) (map (fun cd => assumption_sorts cd.(cstr_args)) cds) sortss.
Proof.
  induction same as [|cd data cds datas [erased sorts] same ih].
  - exists []. split; [reflexivity|constructor].
  - destruct ih as [tail [computedTail sameTail]].
    destruct (direct_assumption_sorts_compare _ _ _ sorts) as [head [computed sameHead]].
    exists (head :: tail). split; [|constructor; assumption].
    cbn [direct_constructor_sortss]. rw -erased.
    change (match direct_assumption_sorts
      (abstract_block_context kn ninds npars u (trans_local cd.(cstr_args))) data.(direct_constructor_sorts),
      direct_constructor_sortss datas with Some a, Some b => Some (a :: b) | _, _ => None end = Some (head :: tail)).
    unfold abstract_block_context, mapi. rw direct_assumption_sorts_mapi computed computedTail. reflexivity.
Qed.

Theorem direct_block_sorts_complete_comparison {cf : checker_flags} (Σ : global_env_ext)
    kn ninds npars u kelim cds datas finite s
    (same : Forall2 (fun cd data => trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
      Forall2 (eq_sort Σ) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas)
    (valid : check_ind_sorts Σ kelim cds (map (fun cd => assumption_sorts cd.(cstr_args)) cds) finite s) :
  direct_block_sorts kn ninds npars u Σ kelim datas finite s = true.
Proof.
  destruct (direct_constructor_sortss_compare _ _ _ _ _ _ _ same) as [sortss [computed sorts]].
  assert (names : map (fun data => direct_name_constructor kn ninds npars u data.(direct_constructor_checked)) datas =
    map direct_named_constructor_erasure cds).
  { clear -same. induction same as [|cd data cds datas [erased _] same ih]; cbn; [reflexivity|].
    now rw -erased direct_name_constructor_trans ih. }
  unfold direct_block_sorts, direct_prepared_block_sorts. rw computed names. fold (direct_inductive_sorts Σ).
  rw -(direct_inductive_sorts_transport _ _ _ _ _ _ _ sorts).
  apply (proj2 (direct_inductive_sorts_spec _ _ _ _ _ _)). now apply sq.
Qed.

(** Completeness up to smaller inferred sorts (TO_REVIEW.md, note 68): the
    erasure forgets lifts, so the checker may infer an argument sort below the
    declared one. The sort check is monotone in the argument sorts. *)
Definition direct_sort_below constraints (s r : sort) := leq_sort constraints r s.

Lemma direct_below_propositional constraints s r (below : direct_sort_below constraints s r) :
  Sort.is_propositional s = Sort.is_propositional r.
Proof.
  apply Bool.eq_iff_eq_true. split; intros h; apply (@leq_prop_is_propositonal constraints _ _ below); exact h.
Qed.

Lemma direct_propositional_sorts_below constraints ss tt
    (below : Forall2 (direct_sort_below constraints) ss tt) :
  forallb Sort.is_propositional ss = forallb Sort.is_propositional tt.
Proof. induction below; cbn; [reflexivity|now rw (direct_below_propositional _ _ _ H) IHbelow]. Qed.

Lemma direct_prop_elimination_sorts_below constraints finite ss tt
    (below : Forall2 (Forall2 (direct_sort_below constraints)) ss tt) :
  elim_sort_prop_ind finite ss = elim_sort_prop_ind finite tt.
Proof.
  destruct below as [|s t ss tt head tail]; [reflexivity|].
  destruct tail; cbn [elim_sort_prop_ind]; [now rw (direct_propositional_sorts_below _ _ _ head)|reflexivity].
Qed.

Lemma direct_smaller_sorts_below constraints ss tt s
    (below : Forall2 (Forall2 (direct_sort_below constraints)) ss tt) :
  check_constructors_smaller constraints ss s -> check_constructors_smaller constraints tt s.
Proof.
  assert (each : forall xs ys, Forall2 (direct_sort_below constraints) xs ys ->
    Forall (fun x => constructor_arg_smaller constraints x s) xs ->
    Forall (fun y => constructor_arg_smaller constraints y s) ys).
  { intros xs ys related. induction related as [|x y xs ys hxy _ ih]; intros small; inversion small; subst; constructor.
    - match goal with h : constructor_arg_smaller _ x s |- _ => destruct h as [prop|leq] end.
      + left. now rw -(direct_below_propositional _ _ _ hxy).
      + right. unfold direct_sort_below in hxy. etransitivity; eassumption.
    - now apply ih. }
  intros small. induction below as [|x y xs ys head tail ih]; inversion small; subst; constructor.
  - eapply each; eassumption.
  - now apply ih.
Qed.

Lemma direct_inductive_sorts_below constraints kelim ctors ss tt finite s
    (below : Forall2 (Forall2 (direct_sort_below constraints)) ss tt) :
  direct_inductive_sorts constraints kelim ctors ss finite s = true ->
  direct_inductive_sorts constraints kelim ctors tt finite s = true.
Proof.
  assert (empty : match kelim, ss with None, [] => true | _, _ => false end =
    match kelim, tt with None, [] => true | _, _ => false end).
  { destruct below; destruct kelim; reflexivity. }
  unfold direct_inductive_sorts, direct_prepared_inductive_sorts. rw empty.
  destruct (Sort.to_family s); [now auto| |].
  - now rw (direct_prop_elimination_sorts_below _ _ _ _ below).
  - destruct (prepared_constructors_smaller_dec (prepare_universes constraints) ss s) as [left|left],
      (prepared_constructors_smaller_dec (prepare_universes constraints) tt s) as [right|right]; try now auto.
    exfalso. apply right. exact (direct_smaller_sorts_below _ _ _ _ below left).
Qed.

Lemma direct_assumption_sorts_below constraints args ss
    (below : Forall2 (direct_sort_below constraints) (map decl_sort args) ss) :
  exists tt, direct_assumption_sorts (trans_local args) ss = Some tt /\
    Forall2 (direct_sort_below constraints) (assumption_sorts args) tt.
Proof.
  induction args as [|[na b A s] args ih] in ss, below |- *; inversion below; subst.
  - exists []. split; [reflexivity|constructor].
  - match goal with H : Forall2 _ (map decl_sort args) ?rest |- _ =>
      destruct (ih rest H) as [tt [computed tail]] end.
    destruct b; cbn [trans_local map direct_assumption_sorts trans_decl assumption_sorts]; rw computed; cbn.
    + exists tt. now split.
    + exists (y :: tt). split; [reflexivity|constructor; assumption].
Qed.

Lemma direct_constructor_sortss_below constraints kn ninds npars u cds datas
    (same : Forall2 (fun cd data => trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below constraints) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas) :
  exists sortss, direct_constructor_sortss datas = Some sortss /\
    Forall2 (Forall2 (direct_sort_below constraints)) (map (fun cd => assumption_sorts cd.(cstr_args)) cds) sortss.
Proof.
  induction same as [|cd data cds datas [erased sorts] same ih].
  - exists []. split; [reflexivity|constructor].
  - destruct ih as [tail [computedTail sameTail]].
    destruct (direct_assumption_sorts_below _ _ _ sorts) as [head [computed sameHead]].
    exists (head :: tail). split; [|constructor; assumption].
    cbn [direct_constructor_sortss]. rw -erased.
    change (match direct_assumption_sorts
      (abstract_block_context kn ninds npars u (trans_local cd.(cstr_args))) data.(direct_constructor_sorts),
      direct_constructor_sortss datas with Some a, Some b => Some (a :: b) | _, _ => None end = Some (head :: tail)).
    unfold abstract_block_context, mapi. rw direct_assumption_sorts_mapi computed computedTail. reflexivity.
Qed.

Theorem direct_block_sorts_complete_below {cf : checker_flags} (Σ : global_env_ext)
    kn ninds npars u kelim cds datas finite s
    (same : Forall2 (fun cd data => trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below Σ) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas)
    (valid : check_ind_sorts Σ kelim cds (map (fun cd => assumption_sorts cd.(cstr_args)) cds) finite s) :
  direct_block_sorts kn ninds npars u Σ kelim datas finite s = true.
Proof.
  destruct (direct_constructor_sortss_below _ _ _ _ _ _ _ same) as [sortss [computed sorts]].
  assert (names : map (fun data => direct_name_constructor kn ninds npars u data.(direct_constructor_checked)) datas =
    map direct_named_constructor_erasure cds).
  { clear -same. induction same as [|cd data cds datas [erased _] same ih]; cbn; [reflexivity|].
    now rw -erased direct_name_constructor_trans ih. }
  unfold direct_block_sorts, direct_prepared_block_sorts. rw computed names. fold (direct_inductive_sorts Σ).
  apply (direct_inductive_sorts_below _ _ _ _ _ _ _ sorts).
  apply (proj2 (direct_inductive_sorts_spec _ _ _ _ _ _)). now apply sq.
Qed.
