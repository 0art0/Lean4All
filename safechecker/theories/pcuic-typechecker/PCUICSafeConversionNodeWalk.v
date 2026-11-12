(* Distributed under the terms of the MIT license. *)
(** * The walk of the arguments of two nodes of a movable block

    Two nodes of a block whose instances agree up to the irrelevant
    universes are compared argument by argument (TO_REVIEW notes 140.2 and
    143). The walk follows the declared telescope: an entry that is a sort
    is compared up to lifts, an entry that is an arity over an earlier sort
    entry is compared under one binder, and any other entry is compared by
    ordinary conversion. The three comparisons are parameters here, so that
    the conversion view supplies them from its own recursion; this file
    holds the bookkeeping, which is the telescope recursion, the coverage of
    each argument by the certificate of its node, and the assembly and the
    refutation of the walked goal. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICWfUniverses PCUICConversionChain PCUICConversionBoundary
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICTelescopeWf PCUICTelescopeType
  PCUICContextSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalCertificate
  PCUICNormalSound PCUICNormalComplete PCUICChainCollapse PCUICIndMovable
  PCUICNormalComparisonInduction PCUICNormalInjectivity PCUICNormalStructuralComplete
  PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICWeakeningTyp PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder PCUICSafeConversion
  PCUICSafeConversionElChains.
From Stdlib Require Import Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The three kinds of entry, read off the declared type. *)
Definition entry_kind (ty : term) :
  (∑ l, ty = tSort l) + (∑ na sA sB j l, ty = tProd na sA sB (tRel j) (tSort l)) +
  (other_entry ty = true).
Proof.
  destruct ty; try (right; reflexivity).
  - left. left. eexists. reflexivity.
  - destruct ty1; try (right; reflexivity).
    destruct ty2; try (right; reflexivity).
    left. right. do 5 eexists. reflexivity.
Defined.

Section NodeWalk.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (sw : ∥ wf Σ ∥).
Context (norm : C.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ).
Context (hComp : DeclarativeComparisonInjectivity Σ).

Definition csize {j} (d : C.certified_derivation Σ j) : nat :=
  comparison_certificate_size (pack_comparison_certificate d).

Lemma deep_args_transport Γ args Δ Δ' n (e : Δ = Δ') (t : C.deep_args Σ Γ args Δ n) :
  exists t' : C.deep_args Σ Γ args Δ' n, csize t' = csize t.
Proof. destruct e. exists t. reflexivity. Qed.

(** The head and the tail of a walk of arguments are below the walk. *)
Opaque csize.
Lemma deep_args_cons_sized Γ a rest d s u (tel : context) n :
  d.(decl_body) = None ->
  forall walk : C.deep_args Σ Γ (a :: rest)
    (subst_telescope s 0 (subst_instance u ((d :: tel) : context))) n,
  exists nh nr nA
    (ty : C.deep_type Σ Γ (subst0 s (subst_instance u d.(decl_type))) nA
      (subst_instance_sort u d.(decl_sort)))
    (h : C.deep_normal Σ Γ a nh (subst0 s (subst_instance u d.(decl_type))) nA
      (subst_instance_sort u d.(decl_sort)))
    (t : C.deep_args Σ Γ rest (subst_telescope (a :: s) 0 (subst_instance u tel)) nr),
    csize h < csize walk /\ csize t < csize walk.
Proof.
  intro nolet.
  replace (subst_instance u ((d :: tel) : context))
    with (subst_instance u d :: subst_instance u tel) by reflexivity.
  rewrite subst_telescope_cons.
  destruct d as [na [b|] ty sd]; cbn in *; [discriminate nolet|]. intro walk.
  unfold C.deep_args in walk. depelim walk.
  Transparent csize.
  destruct (deep_args_transport _ _ _ _ _
    (subst_telescope_cons_subst 0 s a _) walk3) as [t' e].
  exists na', nargs, nA, walk1, walk2, t'. split; [|refine (eq_ind_r (fun k => k < _) _ e)].
  all: unfold csize;
    refine (comparison_certificate_child_smaller (pack_comparison_certificate _)
      (pack_comparison_certificate _) _);
    unfold comparison_certificate_child;
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children];
    cbn [List.In]; auto.
Qed.

Context (Γ Δ : context) (u u' : Instance.t).
Context (moves : ∥ ctx_moves (Σ := Σ) Γ Δ ∥).
Context (B : nat -> nat -> Prop) (inhab : exists bl br, B bl br).
Context (err : conversion_error).

Definition args_cover s s' (tel : context) args args' : Prop :=
  forall bl br, B bl br ->
    (exists n (wl : C.deep_args Σ Γ args (subst_telescope s 0 (subst_instance u tel)) n),
      csize wl <= bl) /\
    (exists m (wr : C.deep_args Σ Δ args' (subst_telescope s' 0 (subst_instance u' tel)) m),
      csize wr <= br).

Definition entry_cover a a' T T' U U' : Prop :=
  forall bl br, B bl br ->
    (exists nh nA (ty : C.deep_type Σ Γ T nA U) (d : C.deep_normal Σ Γ a nh T nA U),
      csize d < bl) /\
    (exists nh nA (ty : C.deep_type Σ Δ T' nA U') (d : C.deep_normal Σ Δ a' nh T' nA U'),
      csize d < br).

Definition walk_inv (pre s s' : list term) : Prop :=
  forall j l, nth_error pre j = Some (tSort l) ->
    exists x x', nth_error s j = Some x /\ nth_error s' j = Some x' /\ ∥ Chain Σ Γ x x' ∥.

Lemma args_cover_head {s s' d tel a a' args args'} :
  d.(decl_body) = None ->
  args_cover s s' (d :: tel) (a :: args) (a' :: args') ->
  entry_cover a a' (subst0 s (subst_instance u d.(decl_type)))
    (subst0 s' (subst_instance u' d.(decl_type)))
    (subst_instance_sort u d.(decl_sort)) (subst_instance_sort u' d.(decl_sort)).
Proof.
  intros nolet cover bl br b. destruct (cover bl br b) as [[n [wl hl]] [m [wr hr]]].
  destruct (deep_args_cons_sized _ _ _ _ _ _ _ _ nolet wl) as [nh [nr [nA [ty [h [t [lh lt]]]]]]].
  destruct (deep_args_cons_sized _ _ _ _ _ _ _ _ nolet wr) as [nh' [nr' [nA' [ty' [h' [t' [lh' lt']]]]]]].
  split.
  - exists nh, nA, ty, h. lia.
  - exists nh', nA', ty', h'. lia.
Qed.

Lemma args_cover_tail {s s' d tel a a' args args'} :
  d.(decl_body) = None ->
  args_cover s s' (d :: tel) (a :: args) (a' :: args') ->
  args_cover (a :: s) (a' :: s') tel args args'.
Proof.
  intros nolet cover bl br b. destruct (cover bl br b) as [[n [wl hl]] [m [wr hr]]].
  destruct (deep_args_cons_sized _ _ _ _ _ _ _ _ nolet wl) as [nh [nr [nA [ty [h [t [lh lt]]]]]]].
  destruct (deep_args_cons_sized _ _ _ _ _ _ _ _ nolet wr) as [nh' [nr' [nA' [ty' [h' [t' [lh' lt']]]]]]].
  split.
  - exists nr, t. lia.
  - exists nr', t'. lia.
Qed.

Lemma movable_cons_inv {pre d tel} :
  movable_tel pre (d :: tel) = true ->
  (d.(decl_body) = None) * (entry_movable pre d.(decl_type) = true) *
  (entry_sort_ok d = true) * (movable_tel (d.(decl_type) :: pre) tel = true).
Proof.
  cbn [movable_tel]. destruct (decl_body d); [discriminate|].
  intro h. apply andb_true_iff in h as [h h2]. apply andb_true_iff in h as [h0 h1].
  exact (eq_refl, h0, h1, h2).
Qed.

Lemma walk_inv_sort {pre s s' l a a'} :
  walk_inv pre s s' -> ∥ Chain Σ Γ a a' ∥ -> walk_inv (tSort l :: pre) (a :: s) (a' :: s').
Proof.
  intros inv ch [|j] l0 e; cbn in *.
  - exists a, a'. split; [reflexivity|split; [reflexivity|exact ch]].
  - exact (inv j l0 e).
Qed.

Lemma walk_inv_other {pre s s' ty a a'} :
  (forall l, ty <> tSort l) ->
  walk_inv pre s s' -> walk_inv (ty :: pre) (a :: s) (a' :: s').
Proof.
  intros ns inv [|j] l0 e; cbn in *.
  - injection e as e. exfalso. exact (ns _ e).
  - exact (inv j l0 e).
Qed.

Lemma other_entry_not_sort {ty} : other_entry ty = true -> forall l, ty <> tSort l.
Proof. intros h l ->. discriminate h. Qed.

(** The right argument of an ordinary entry has the type of the left one. *)
Lemma other_retype {pre s s' ty a'} :
  entry_movable pre ty = true -> other_entry ty = true -> walk_inv pre s s' ->
  ∥ typing Σ Δ a' (subst0 s' (subst_instance u' ty)) ∥ ->
  ∥ typing Σ Γ a' (subst0 s (subst_instance u ty)) ∥.
Proof. destruct sw as [w].
  intros mov other inv [typed]. destruct moves as [mv].
  pose proof (ctx_moves_typing w mv typed) as typed'.
  destruct (entry_movable_inv _ _ mov)
    as [[[[l ->]|[j [lA [-> hj]]]]|[na' [lA [l [j [-> hj]]]]]]|[[hcl hcu] _]].
  - discriminate other.
  - destruct (inv j lA hj) as [x [x' [ex [ex' [ch]]]]].
    change (subst_instance u (tRel j)) with (tRel j).
    change (subst_instance u' (tRel j)) with (tRel j) in typed'.
    rewrite (subst0_rel_nth _ _ _ ex). rewrite (subst0_rel_nth _ _ _ ex') in typed'.
    apply sq. exact (chain_retype w (chain_sym ch) typed').
  - discriminate other.
  - assert (eu : subst_instance u ty = ty)
      by exact (PCUICUnivSubst.closedu_subst_instance u ty hcu).
    assert (eu' : subst_instance u' ty = ty)
      by exact (PCUICUnivSubst.closedu_subst_instance u' ty hcu).
    rewrite eu. rewrite eu' in typed'.
    rewrite (PCUICClosed.subst_closedn s 0 ty hcl).
    rewrite (PCUICClosed.subst_closedn s' 0 ty hcl) in typed'.
    apply sq. exact typed'.
Qed.

Lemma entry_cover_left_typed {a a' T T' U U'} :
  entry_cover a a' T T' U U' -> ∥ typing Σ Γ a T × typing Σ Γ T (tSort U) ∥.
Proof.
  intro cover. destruct inhab as [bl [br b]].
  destruct (cover bl br b) as [[nh [nA [ty [d _]]]] _]. apply sq. split.
  - exact (C.normal_derivation_typing Σ _ d).
  - exact (C.deep_type_has_type Σ _ _ _ _ ty).
Qed.

Lemma entry_cover_right_typed {a a' T T' U U'} :
  entry_cover a a' T T' U U' -> ∥ typing Σ Δ a' T' ∥.
Proof.
  intro cover. destruct inhab as [bl [br b]].
  destruct (cover bl br b) as [_ [nh [nA [ty [d _]]]]]. apply sq.
  exact (C.normal_derivation_typing Σ _ d).
Qed.

Definition arity_chain na sA sB l x x' a a' : Type :=
  Chain Σ (Γ ,, vass na (subst_instance_sort u sA) x)
    (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
       (lift0 1 x) (tSort (subst_instance_sort u l)) (lift0 1 a) (tRel 0))
    (tApp na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
       (lift0 1 x') (tSort (subst_instance_sort u' l)) (lift0 1 a') (tRel 0)).

Definition arity_type (v : Instance.t) na sA sB l x : term :=
  tProd na (subst_instance_sort v sA) (subst_instance_sort v sB) x
    (tSort (subst_instance_sort v l)).

Lemma arity_type_eq (v : Instance.t) (s : list term) na sA sB j l x :
  nth_error s j = Some x ->
  subst0 s (subst_instance v (tProd na sA sB (tRel j) (tSort l))) = arity_type v na sA sB l x.
Proof.
  intro e. pose proof (subst0_rel_nth s j x e) as e0.
  unfold arity_type. cbn in e0 |- *. rewrite e0. reflexivity.
Qed.

Lemma nth_error_nth_rel (s : list term) j x :
  nth_error s j = Some x -> nth j s (tRel 0) = x /\ j < #|s|.
Proof.
  intro e. split.
  - exact (nth_error_nth _ _ _ e).
  - apply nth_error_Some. congruence.
Qed.

Lemma arity_goal_of (w : wf Σ) {s s' na sA sB j l x x' a a' U} :
  nth_error s j = Some x -> nth_error s' j = Some x' ->
  typing Σ Γ (arity_type u na sA sB l x) (tSort U) ->
  arity_chain na sA sB l x x' a a' ->
  entry_goal (Σ := Σ) Γ u u' s s' (tProd na sA sB (tRel j) (tSort l)) a a'.
Proof.
  intros e e' typed body.
  destruct (nth_error_nth_rel _ _ _ e) as [ex hj].
  destruct (nth_error_nth_rel _ _ _ e') as [ex' hj'].
  apply (entry_goal_arity w hj hj').
  - rewrite ex. exact (typing_wf_local (inversion_Prod_codom typed)).
  - unfold arity_body. rewrite ex, ex'. exact body.
Qed.

Lemma arity_goal_inv {s s' na sA sB j l x x' a a' U} :
  nth_error s j = Some x -> nth_error s' j = Some x' ->
  typing Σ Γ (arity_type u na sA sB l x) (tSort U) ->
  entry_goal (Σ := Σ) Γ u u' s s' (tProd na sA sB (tRel j) (tSort l)) a a' ->
  arity_chain na sA sB l x x' a a'.
Proof.
  intros e e' typed goal.
  destruct (nth_error_nth_rel _ _ _ e) as [ex hj].
  destruct (nth_error_nth_rel _ _ _ e') as [ex' hj'].
  assert (wfA : wf_local Σ (Γ ,, vass na (subst_instance_sort u sA) (nth j s (tRel 0)))).
  { rewrite ex. exact (typing_wf_local (inversion_Prod_codom typed)). }
  pose proof (entry_goal_arity_inv hj hj' wfA goal) as body.
  unfold arity_body in body. rewrite ex, ex' in body. exact body.
Qed.

Lemma arity_entry_facts {pre d tel na sA sB j l} :
  movable_tel pre (d :: tel) = true ->
  d.(decl_type) = tProd na sA sB (tRel j) (tSort l) ->
  (exists lA, nth_error pre j = Some (tSort lA)) /\
  (forall v, Sort.is_sprop (subst_instance_sort v d.(decl_sort)) = false).
Proof.
  intros mov e. destruct (movable_cons_inv mov) as [[[_ hm] hs] _].
  rewrite e in hm. unfold entry_sort_ok in hs. rewrite e in hs. split.
  - cbn in hm. destruct (nth_error pre j) as [[]|]; try discriminate hm.
    eexists. reflexivity.
  - intro v. apply negb_true_iff in hs. destruct (decl_sort d); cbn in *; congruence.
Qed.

Lemma instance_sort_relevance (v v' : Instance.t) (l : sort) :
  relevance_of_sort (subst_instance_sort v l) = relevance_of_sort (subst_instance_sort v' l).
Proof. destruct l; reflexivity. Qed.

(** The three comparisons of the entries. *)
Definition sort_decider : Type :=
  forall l U U' a a',
    entry_cover a a' (tSort (subst_instance_sort u l)) (tSort (subst_instance_sort u' l)) U U' ->
    option (conversion_result (∥ Chain Σ Γ a a' ∥)).

Definition other_decider : Type :=
  forall T T' U U' a a', entry_cover a a' T T' U U' -> ∥ typing Σ Γ a' T ∥ ->
    relevance_of_sort U = relevance_of_sort U' ->
    option (conversion_result (∥ convSpec0 typing Σ Γ a a' T ∥)).

Definition arity_decider : Type :=
  forall na sA sB l x x' U U' a a', ∥ Chain Σ Γ x x' ∥ ->
    entry_cover a a' (arity_type u na sA sB l x) (arity_type u' na sA sB l x') U U' ->
    Sort.is_sprop U = false -> Sort.is_sprop U' = false ->
    option (conversion_result (∥ arity_chain na sA sB l x x' a a' ∥)).

Context (dec_sort : sort_decider) (dec_other : other_decider) (dec_arity : arity_decider).

Definition walk_result s s' tel args args' : Type :=
  option (conversion_result (∥ args_goal (Σ := Σ) Γ u u' s s' tel args args' ∥)).

Lemma walk_lengths_refuted {s s' tel args args'} :
  (#|args| <> #|tel|) + (#|args'| <> #|tel|) ->
  ∥ args_goal (Σ := Σ) Γ u u' s s' tel args args' ∥ -> False.
Proof.
  intros bad [goal]. destruct (args_goal_lengths goal) as [e e'].
  destruct bad as [n|n]; contradiction.
Qed.

Lemma walk_tail_refuted {s s' } {d : context_decl} {tel a a' args args'} :
  (∥ args_goal (Σ := Σ) Γ u u' (a :: s) (a' :: s') tel args args' ∥ -> False) ->
  ∥ args_goal (Σ := Σ) Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ∥ -> False.
Proof. intros no [goal]. apply no. apply sq. exact (snd (args_goal_cons_inv goal)). Qed.

Lemma walk_cons {s s' } {d : context_decl} {tel a a' args args'} :
  ∥ entry_goal (Σ := Σ) Γ u u' s s' d.(decl_type) a a' ∥ ->
  ∥ args_goal (Σ := Σ) Γ u u' (a :: s) (a' :: s') tel args args' ∥ ->
  ∥ args_goal (Σ := Σ) Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ∥.
Proof. intros [e] [t]. apply sq. exact (args_goal_cons e t). Qed.

Lemma walk_sort_refuted {s s' } {d : context_decl} {tel l a a' args args'} :
  d.(decl_type) = tSort l -> (∥ Chain Σ Γ a a' ∥ -> False) ->
  ∥ args_goal (Σ := Σ) Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ∥ -> False.
Proof.
  intros e no [goal]. apply no. apply sq.
  pose proof (fst (fst (args_goal_cons_inv goal))) as ch. rewrite e in ch. exact ch.
Qed.

Lemma walk_sort_goal {s s' } {d : context_decl} {l a a'} :
  d.(decl_type) = tSort l -> ∥ Chain Σ Γ a a' ∥ ->
  ∥ entry_goal (Σ := Σ) Γ u u' s s' d.(decl_type) a a' ∥.
Proof. destruct sw as [w]. intros -> [ch]. apply sq. exact (entry_goal_sort w ch). Qed.

Lemma walk_other_goal {s s' } {d : context_decl} {a a' T T' U U'} :
  other_entry d.(decl_type) = true -> entry_cover a a' T T' U U' ->
  ∥ convSpec0 typing Σ Γ a a' T ∥ ->
  ∥ entry_goal (Σ := Σ) Γ u u' s s' d.(decl_type) a a' ∥.
Proof. destruct sw as [w].
  intros other cover [cv]. destruct (entry_cover_left_typed cover) as [[typed _]].
  apply sq. exact (entry_goal_other w other typed cv).
Qed.

Lemma walk_other_refuted {s s' } {d : context_decl} {tel a a' args args' T T' U U'} :
  other_entry d.(decl_type) = true -> entry_cover a a' T T' U U' ->
  (∥ convSpec0 typing Σ Γ a a' T ∥ -> False) ->
  ∥ args_goal (Σ := Σ) Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ∥ -> False.
Proof.
  intros other cover no [goal]. destruct (entry_cover_left_typed cover) as [[typed _]].
  apply no. apply sq.
  exact (entry_goal_other_inv other (fst (args_goal_cons_inv goal)) typed).
Qed.

Lemma walk_arity_goal {s s' } {d : context_decl} {na sA sB j l x x' a a' T' U U'} :
  d.(decl_type) = tProd na sA sB (tRel j) (tSort l) ->
  nth_error s j = Some x -> nth_error s' j = Some x' ->
  entry_cover a a' (arity_type u na sA sB l x) T' U U' ->
  ∥ arity_chain na sA sB l x x' a a' ∥ ->
  ∥ entry_goal (Σ := Σ) Γ u u' s s' d.(decl_type) a a' ∥.
Proof.
  intros -> e e' cover [body]. destruct (entry_cover_left_typed cover) as [[_ typed]].
  destruct sw as [w]. apply sq. exact (arity_goal_of w e e' typed body).
Qed.

Lemma walk_arity_refuted {s s' } {d : context_decl} {tel na sA sB j l x x' a a' args args' T' U U'} :
  d.(decl_type) = tProd na sA sB (tRel j) (tSort l) ->
  nth_error s j = Some x -> nth_error s' j = Some x' ->
  entry_cover a a' (arity_type u na sA sB l x) T' U U' ->
  (∥ arity_chain na sA sB l x x' a a' ∥ -> False) ->
  ∥ args_goal (Σ := Σ) Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ∥ -> False.
Proof.
  intros e ex ex' cover no [goal]. destruct (entry_cover_left_typed cover) as [[_ typed]].
  apply no. apply sq.
  pose proof (fst (args_goal_cons_inv goal)) as eg. rewrite e in eg.
  exact (arity_goal_inv ex ex' typed eg).
Qed.

Lemma walk_arity_unbound {pre s s' } {d : context_decl} {tel na sA sB j l} :
  movable_tel pre (d :: tel) = true -> walk_inv pre s s' ->
  d.(decl_type) = tProd na sA sB (tRel j) (tSort l) ->
  (nth_error s j = None) + (nth_error s' j = None) -> False.
Proof.
  intros mov inv e bad. destruct (arity_entry_facts mov e) as [[lA hj] _].
  destruct (inv j lA hj) as [x [x' [ex [ex' _]]]].
  destruct bad as [n|n]; congruence.
Qed.

Lemma walk_arity_chain {pre s s' } {d : context_decl} {tel na sA sB j l x x'} :
  movable_tel pre (d :: tel) = true -> walk_inv pre s s' ->
  d.(decl_type) = tProd na sA sB (tRel j) (tSort l) ->
  nth_error s j = Some x -> nth_error s' j = Some x' -> ∥ Chain Σ Γ x x' ∥.
Proof.
  intros mov inv e ex ex'. destruct (arity_entry_facts mov e) as [[lA hj] _].
  destruct (inv j lA hj) as [y [y' [ey [ey' ch]]]].
  rewrite ex in ey. rewrite ex' in ey'. injection ey as <-. injection ey' as <-. exact ch.
Qed.

Lemma walk_arity_cover {s s' } {d : context_decl} {na sA sB j l x x' a a'} :
  d.(decl_type) = tProd na sA sB (tRel j) (tSort l) ->
  nth_error s j = Some x -> nth_error s' j = Some x' ->
  entry_cover a a' (subst0 s (subst_instance u d.(decl_type)))
    (subst0 s' (subst_instance u' d.(decl_type)))
    (subst_instance_sort u d.(decl_sort)) (subst_instance_sort u' d.(decl_sort)) ->
  entry_cover a a' (arity_type u na sA sB l x) (arity_type u' na sA sB l x')
    (subst_instance_sort u d.(decl_sort)) (subst_instance_sort u' d.(decl_sort)).
Proof.
  intros e ex ex'. rewrite e.
  rewrite (arity_type_eq u s na sA sB j l x ex), (arity_type_eq u' s' na sA sB j l x' ex').
  exact (fun c => c).
Qed.

Lemma walk_sort_cover {s s' } {d : context_decl} {l a a'} :
  d.(decl_type) = tSort l ->
  entry_cover a a' (subst0 s (subst_instance u d.(decl_type)))
    (subst0 s' (subst_instance u' d.(decl_type)))
    (subst_instance_sort u d.(decl_sort)) (subst_instance_sort u' d.(decl_sort)) ->
  entry_cover a a' (tSort (subst_instance_sort u l)) (tSort (subst_instance_sort u' l))
    (subst_instance_sort u d.(decl_sort)) (subst_instance_sort u' d.(decl_sort)).
Proof. intros e. rewrite e. exact (fun c => c). Qed.

Lemma walk_arity_lookup {pre s s'} {d : context_decl} {tel na sA sB j l} :
  movable_tel pre (d :: tel) = true -> walk_inv pre s s' ->
  d.(decl_type) = tProd na sA sB (tRel j) (tSort l) ->
  ∑ x x', (nth_error s j = Some x) × (nth_error s' j = Some x').
Proof.
  intros mov inv e.
  destruct (nth_error s j) as [x|] eqn:ex.
  2:{ exact (False_rect _ (walk_arity_unbound mov inv e (inl ex))). }
  destruct (nth_error s' j) as [x'|] eqn:ex'.
  2:{ exact (False_rect _ (walk_arity_unbound mov inv e (inr ex'))). }
  exists x, x'. split; reflexivity.
Qed.

Definition walk_at (tel : context) : Type :=
  forall pre s s' args args',
    movable_tel pre tel = true -> walk_inv pre s s' -> args_cover s s' tel args args' ->
    walk_result s s' tel args args'.

Definition walk_nil : walk_at [].
Proof.
  intros pre s s' args args' mov inv cover.
  destruct args as [|a args].
  2:{ refine (Some (ConvError err (walk_lengths_refuted (inl _)))). discriminate. }
  destruct args' as [|a' args'].
  2:{ refine (Some (ConvError err (walk_lengths_refuted (inr _)))). discriminate. }
  exact (Some (ConvSuccess (sq (args_goal_nil Γ u u' s s')))).
Defined.

Definition walk_step (d : context_decl) (tel : context) (rec : walk_at tel) : walk_at (d :: tel).
Proof.
  intros pre s s' args args' mov inv cover.
  destruct args as [|a args].
  { refine (Some (ConvError err (walk_lengths_refuted (inl _)))). discriminate. }
  destruct args' as [|a' args'].
  { refine (Some (ConvError err (walk_lengths_refuted (inr _)))). discriminate. }
  pose proof (fst (fst (fst (movable_cons_inv mov)))) as nolet.
  pose proof (snd (fst (fst (movable_cons_inv mov)))) as hm.
  pose proof (snd (movable_cons_inv mov)) as mov'.
  pose proof (args_cover_head nolet cover) as ecover.
  pose proof (args_cover_tail nolet cover) as cover'.
  destruct (entry_kind d.(decl_type)) as [[[l e]|[na [sA [sB [j [l e]]]]]]|other].
  - destruct (dec_sort l _ _ a a' (walk_sort_cover e ecover)) as [[yes|e0 no]|].
    3:{ exact None. }
    2:{ exact (Some (ConvError e0 (walk_sort_refuted e no))). }
    assert (inv' : walk_inv (d.(decl_type) :: pre) (a :: s) (a' :: s')).
    { rewrite e. exact (walk_inv_sort inv yes). }
    destruct (rec _ _ _ args args' mov' inv' cover') as [[rest|e0 no]|].
    + exact (Some (ConvSuccess (walk_cons (walk_sort_goal e yes) rest))).
    + exact (Some (ConvError e0 (walk_tail_refuted no))).
    + exact None.
  - destruct (walk_arity_lookup mov inv e) as [x [x' [ex ex']]].
    pose proof (walk_arity_cover e ex ex' ecover) as acover.
    destruct (dec_arity na sA sB l x x' _ _ a a' (walk_arity_chain mov inv e ex ex') acover
      (proj2 (arity_entry_facts mov e) u) (proj2 (arity_entry_facts mov e) u'))
      as [[yes|e0 no]|].
    3:{ exact None. }
    2:{ exact (Some (ConvError e0 (walk_arity_refuted e ex ex' acover no))). }
    assert (inv' : walk_inv (d.(decl_type) :: pre) (a :: s) (a' :: s')).
    { apply walk_inv_other; [|exact inv]. rewrite e. discriminate. }
    destruct (rec _ _ _ args args' mov' inv' cover') as [[rest|e0 no]|].
    + exact (Some (ConvSuccess (walk_cons (walk_arity_goal e ex ex' acover yes) rest))).
    + exact (Some (ConvError e0 (walk_tail_refuted no))).
    + exact None.
  - destruct (dec_other _ _ _ _ a a' ecover
      (other_retype hm other inv (entry_cover_right_typed ecover))
      (instance_sort_relevance u u' d.(decl_sort))) as [[yes|e0 no]|].
    3:{ exact None. }
    2:{ exact (Some (ConvError e0 (walk_other_refuted other ecover no))). }
    assert (inv' : walk_inv (d.(decl_type) :: pre) (a :: s) (a' :: s')).
    { exact (walk_inv_other (other_entry_not_sort other) inv). }
    destruct (rec _ _ _ args args' mov' inv' cover') as [[rest|e0 no]|].
    + exact (Some (ConvSuccess (walk_cons (walk_other_goal other ecover yes) rest))).
    + exact (Some (ConvError e0 (walk_tail_refuted no))).
    + exact None.
Defined.

Fixpoint walk (tel : context) : walk_at tel :=
  match tel with
  | [] => walk_nil
  | d :: tel => walk_step d tel (walk tel)
  end.

Section WalkTotal.
Context (sort_total : forall l U U' a a' c, dec_sort l U U' a a' c <> None).
Context (other_total : forall T T' U U' a a' c t r, dec_other T T' U U' a a' c t r <> None).
Context (arity_total : forall na sA sB l x x' U U' a a' ch c np np',
  dec_arity na sA sB l x x' U U' a a' ch c np np' <> None).

Lemma walk_step_total d tel (rec : walk_at tel)
    (rec_total : forall pre s s' args args' mov inv cover,
      rec pre s s' args args' mov inv cover <> None) :
  forall pre s s' args args' mov inv cover,
    walk_step d tel rec pre s s' args args' mov inv cover <> None.
Proof.
  intros pre s s' args args' mov inv cover. unfold walk_step.
  destruct args as [|a args]; [discriminate|].
  destruct args' as [|a' args']; [discriminate|].
  destruct (entry_kind d.(decl_type)) as [[[l e]|[na [sA [sB [j [l e]]]]]]|other].
  - match goal with |- context [dec_sort ?l ?U ?U' ?a ?a' ?c] =>
      pose proof (sort_total l U U' a a' c) as t0;
      destruct (dec_sort l U U' a a' c) as [[yes|e0 no]|]; [|discriminate|contradiction] end.
    match goal with |- context [rec ?p ?s ?s' ?a ?a' ?m ?i ?c] =>
      pose proof (rec_total p s s' a a' m i c) as t1;
      destruct (rec p s s' a a' m i c) as [[rest|e1 no]|];
        [discriminate|discriminate|contradiction] end.
  - destruct (walk_arity_lookup mov inv e) as [x [x' [ex ex']]].
    match goal with |- context [dec_arity ?na ?sA ?sB ?l ?x ?x' ?U ?U' ?a ?a' ?ch ?c ?np ?np'] =>
      pose proof (arity_total na sA sB l x x' U U' a a' ch c np np') as t0;
      destruct (dec_arity na sA sB l x x' U U' a a' ch c np np') as [[yes|e0 no]|];
        [|discriminate|contradiction] end.
    match goal with |- context [rec ?p ?s ?s' ?a ?a' ?m ?i ?c] =>
      pose proof (rec_total p s s' a a' m i c) as t1;
      destruct (rec p s s' a a' m i c) as [[rest|e1 no]|];
        [discriminate|discriminate|contradiction] end.
  - match goal with |- context [dec_other ?T ?T' ?U ?U' ?a ?a' ?c ?t ?r] =>
      pose proof (other_total T T' U U' a a' c t r) as t0;
      destruct (dec_other T T' U U' a a' c t r) as [[yes|e0 no]|];
        [|discriminate|contradiction] end.
    match goal with |- context [rec ?p ?s ?s' ?a ?a' ?m ?i ?c] =>
      pose proof (rec_total p s s' a a' m i c) as t1;
      destruct (rec p s s' a a' m i c) as [[rest|e1 no]|];
        [discriminate|discriminate|contradiction] end.
Qed.

Lemma walk_total tel : forall pre s s' args args' mov inv cover,
  walk tel pre s s' args args' mov inv cover <> None.
Proof.
  induction tel as [|d tel IH]; intros pre s s' args args' mov inv cover.
  - cbn [walk]. unfold walk_nil. destruct args, args'; discriminate.
  - cbn [walk]. apply walk_step_total. exact IH.
Qed.

End WalkTotal.

End NodeWalk.
