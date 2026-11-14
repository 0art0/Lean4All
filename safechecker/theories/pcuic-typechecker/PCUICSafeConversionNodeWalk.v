(* Distributed under the terms of the MIT license. *)
(** * The walk of the arguments of two nodes of a movable block

    Two nodes of a block whose instances agree up to the irrelevant
    universes are compared argument by argument (TO_REVIEW notes 140.2 and
    143). The walk follows the declared telescope: an entry that is a sort
    is compared up to lifts, an entry that is an arity over an earlier sort
    entry is compared under one binder, and any other entry is compared by
    ordinary conversion. The kind of an entry is read off its declared type
    under its lifts, as [entry_chain] reads it (TO_REVIEW notes 150 and 159). The three comparisons are parameters here, so that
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
From MetaRocq.PCUIC.Conversion Require Import PCUICErasedEntryChain PCUICErasedRaise.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICErasedMovable PCUICProductChains.
From MetaRocq.PCUIC Require PCUICEraseAnnotations PCUICLiftTower PCUICAlphaAdmissible.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder PCUICSafeConversion
  PCUICSafeConversionElChains.
From Stdlib Require Import Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Local Notation uc := PCUICEraseAnnotations.up_core.
Local Notation era := PCUICEraseAnnotations.erase_annotations.

(** The three kinds of entry, read off the declared type under its lifts. *)
Definition entry_kind (ty : term) :
  (∑ l, uc ty = tSort l) +
  (∑ na sA sB D C j l, (uc ty = tProd na sA sB D C) × (uc D = tRel j) × (uc C = tSort l)) +
  entry_other ty.
Proof.
  unfold entry_other.
  destruct (uc ty) as [| | | | | na sA sB D C | | | | | | | | | | | | | ];
    try (right; exact I).
  - left. left. eexists. reflexivity.
  - destruct (uc D) eqn:eD; try (right; exact I).
    destruct (uc C) eqn:eC; try (right; exact I).
    left. right. do 7 eexists. split; [reflexivity|]. split; [exact eD|exact eC].
Defined.

Lemma kind_sort_erased {ty l} : uc ty = tSort l -> era ty = tSort l.
Proof. intro e. rewrite <- (PCUICErasedMovable.ea_up_core ty), e. reflexivity. Qed.

Lemma kind_arity_erased {ty na sA sB D C j l} :
  uc ty = tProd na sA sB D C -> uc D = tRel j -> uc C = tSort l ->
  ∑ n a b, era ty = tProd n a b (tRel j) (tSort l).
Proof.
  intros e eD eC. rewrite <- (PCUICErasedMovable.ea_up_core ty), e. cbn.
  rewrite <- (PCUICErasedMovable.ea_up_core D), eD.
  rewrite <- (PCUICErasedMovable.ea_up_core C), eC. cbn. do 3 eexists. reflexivity.
Qed.

Section NodeWalk.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (sw : ∥ wf Σ ∥).
Context (norm : ∥ C.DeepNormalizationIn Σ ∥) (inj : ∥ DeepTypeCtorInjStatement Σ ∥).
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
  (movable_tel (era d.(decl_type) :: pre) tel = true).
Proof.
  cbn [movable_tel]. destruct (decl_body d); [discriminate|].
  intro h. apply andb_true_iff in h as [h h2]. exact (eq_refl, h, h2).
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

Lemma entry_cover_left_typed {a a' T T' U U'} :
  entry_cover a a' T T' U U' -> ∥ typing Σ Γ a T × typing Σ Γ T (tSort U) ∥.
Proof.
  intro cover. destruct inhab as [bl [br b]].
  destruct (cover bl br b) as [[nh [nA [ty [d _]]]] _]. apply sq. split.
  - exact (C.normal_derivation_typing Σ _ d).
  - exact (C.deep_type_has_type Σ _ _ _ _ ty).
Qed.

Lemma entry_cover_left_sorted {a a' T T' U U'} :
  entry_cover a a' T T' U U' -> ∥ typing Σ Γ T (tSort U) ∥.
Proof. intro cover. destruct (entry_cover_left_typed cover) as [[_ h]]. exact (sq h). Qed.

Lemma entry_cover_right_typed {a a' T T' U U'} :
  entry_cover a a' T T' U U' -> ∥ typing Σ Δ a' T' ∥.
Proof.
  intro cover. destruct inhab as [bl [br b]].
  destruct (cover bl br b) as [_ [nh [nA [ty [d _]]]]]. apply sq.
  exact (C.normal_derivation_typing Σ _ d).
Qed.

Lemma entry_cover_right_sorted {a a' T T' U U'} :
  entry_cover a a' T T' U U' -> ∥ typing Σ Δ T' (tSort U') ∥.
Proof.
  intro cover. destruct inhab as [bl [br b]].
  destruct (cover bl br b) as [_ [nh [nA [ty [d _]]]]]. apply sq.
  exact (C.deep_type_has_type Σ _ _ _ _ ty).
Qed.

(** An ordinary entry is not a sort entry, and its right argument has the
    type of the left one. *)
Lemma other_not_sort {s ty U} :
  entry_other ty -> ∥ typing Σ Γ (subst0 s (subst_instance u ty)) (tSort U) ∥ ->
  forall l, era ty <> tSort l.
Proof. destruct sw as [w]. destruct norm as [nm], inj as [ij].
  intros other [hT] l e. pose proof (shape_sort w nm ij hT l e) as ec.
  unfold entry_other in other. rewrite ec in other. exact other.
Qed.

Lemma other_retype {pre s s' ty a' U U'} :
  entry_movable pre ty = true -> entry_other ty -> walk_inv pre s s' ->
  ∥ typing Σ Γ (subst0 s (subst_instance u ty)) (tSort U) ∥ ->
  ∥ typing Σ Δ (subst0 s' (subst_instance u' ty)) (tSort U') ∥ ->
  ∥ typing Σ Δ a' (subst0 s' (subst_instance u' ty)) ∥ ->
  ∥ typing Σ Γ a' (subst0 s (subst_instance u ty)) ∥.
Proof. destruct sw as [w]. destruct norm as [nm], inj as [ij].
  intros mov other inv [hT] [hT'0] [typed]. destruct moves as [mv].
  pose proof (ctx_moves_typing w mv typed) as typed'.
  pose proof (ctx_moves_typing w mv hT'0) as hT'.
  pose proof (along_lower ty _ _ _ _ _ _ hT' typed') as low.
  destruct (entry_movable_inv _ _ mov)
    as [[[[l e]|[j [lA [e hj]]]]|[n0 [sa0 [sb0 [j [l [lA [e hj]]]]]]]]|[hfo hns]].
  - exfalso. pose proof (shape_sort w nm ij hT l e) as ec.
    unfold entry_other in other. rewrite ec in other. exact other.
  - pose proof (shape_rel w nm ij hT j e) as ec.
    destruct (inv j lA hj) as [x [x' [ex [ex' [ch]]]]].
    apply sq. apply (along_raise ty _ _ _ _ _ _ hT).
    rewrite ec. rewrite ec in low.
    change (subst_instance u (tRel j)) with (tRel j).
    change (subst_instance u' (tRel j)) with (tRel j) in low.
    rewrite (subst0_rel_nth _ _ _ ex). rewrite (subst0_rel_nth _ _ _ ex') in low.
    exact (chain_retype w (chain_sym ch) low).
  - exfalso.
    destruct (shape_prod w nm ij hT _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
    destruct (along_typed ty _ _ _ _ _ hT) as [Pu hPu].
    rewrite ec, subst_inst_prod in hPu.
    destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjD hC].
    pose proof (PCUICProductChains.vass_s_sorted hjD) as tD.
    pose proof (shape_rel w nm ij tD j eD) as cD.
    pose proof (shape_sort w nm ij hC l eC) as cC.
    unfold entry_other in other. rewrite ec, cD, cC in other. exact other.
  - pose proof (shape_atom w nm ij hT hfo) as hat.
    apply sq. apply (along_raise ty _ _ _ _ _ _ hT).
    rewrite hat. rewrite hat in low. exact low.
Qed.

(** The earlier entry that an arity entry ranges over is a sort entry, so
    the two domains are related, and an arity entry is not a proof. *)
Lemma arity_entry_bound {pre} {d : context_decl} {tel na sA sB D C j l} :
  movable_tel pre (d :: tel) = true ->
  uc d.(decl_type) = tProd na sA sB D C -> uc D = tRel j -> uc C = tSort l ->
  exists lA, nth_error pre j = Some (tSort lA).
Proof.
  intros mov e eD eC. pose proof (snd (fst (movable_cons_inv mov))) as hm.
  destruct (kind_arity_erased e eD eC) as [n [a [b ee]]].
  unfold entry_movable in hm. rewrite ee in hm.
  destruct (nth_error pre j) as [[]|]; try discriminate hm. eexists. reflexivity.
Qed.

Lemma arity_entry_nonproof {Θ : context} {ty na sA sB D C l} (s0 : list term) v U :
  uc ty = tProd na sA sB D C -> uc C = tSort l ->
  ∥ typing Σ Θ (subst0 s0 (subst_instance v ty)) (tSort U) ∥ -> Sort.is_sprop U = false.
Proof. destruct sw as [w]. destruct norm as [nm], inj as [ij].
  intros e eC [h].
  exact (PCUICTowerNormal.tower_arity_not_sprop w nm ij _ _ _ _ _ _ _ _ _ h
    (PCUICTowerNormal.up_core_subst_inst_prod _ _ _ _ _ _ _ _ _ e)
    (PCUICTowerNormal.up_core_subst_inst_sort _ _ _ _ _ eC)).
Qed.

Lemma tower_domain_chain {Θ : context} {D j} (s0 : list term) v x S :
  uc D = tRel j -> nth_error s0 j = Some x ->
  typing Σ Θ (subst0 s0 (subst_instance v D)) (tSort S) ->
  Chain Σ Θ (subst0 s0 (subst_instance v D)) x.
Proof.
  intros eD ex h. pose proof (along_chain_to D _ _ _ _ _ h) as c. rewrite eD in c.
  change (subst_instance v (tRel j)) with (tRel j) in c.
  rewrite (subst0_rel_nth _ _ _ ex) in c. exact c.
Qed.

Lemma tower_product_domain {Θ : context} {ty na sA sB D C} (s0 : list term) v U :
  uc ty = tProd na sA sB D C ->
  typing Σ Θ (subst0 s0 (subst_instance v ty)) (tSort U) ->
  typing Σ Θ (subst0 s0 (subst_instance v D)) (tSort (subst_instance_sort v sA)).
Proof.
  intros e h. destruct (along_typed ty _ _ _ _ _ h) as [Pu hPu].
  rewrite e, subst_inst_prod in hPu.
  destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjD _].
  exact (PCUICProductChains.vass_s_sorted hjD).
Qed.

Lemma walk_arity_domains {pre s s'} {d : context_decl} {tel na sA sB D C j l a a' U U'} :
  movable_tel pre (d :: tel) = true -> walk_inv pre s s' ->
  uc d.(decl_type) = tProd na sA sB D C -> uc D = tRel j -> uc C = tSort l ->
  entry_cover a a' (subst0 s (subst_instance u d.(decl_type)))
    (subst0 s' (subst_instance u' d.(decl_type))) U U' ->
  ∥ Chain Σ Γ (subst0 s (subst_instance u D)) (subst0 s' (subst_instance u' D)) ∥ /\
  j < #|s| /\ j < #|s'|.
Proof. destruct sw as [w].
  intros mov inv e eD eC cover.
  destruct (arity_entry_bound mov e eD eC) as [lA hj].
  destruct (inv j lA hj) as [x [x' [ex [ex' [ch]]]]].
  destruct (entry_cover_left_sorted cover) as [hT].
  destruct (entry_cover_right_sorted cover) as [hT'0]. destruct moves as [mv].
  pose proof (ctx_moves_typing w mv hT'0) as hT'.
  pose proof (tower_domain_chain s u x _ eD ex (tower_product_domain s u _ e hT)) as c.
  pose proof (tower_domain_chain s' u' x' _ eD ex' (tower_product_domain s' u' _ e hT')) as c'.
  split; [|split].
  - apply sq. exact (chain_trans c (chain_trans ch (chain_sym c'))).
  - apply nth_error_Some. congruence.
  - apply nth_error_Some. congruence.
Qed.

Lemma instance_sort_relevance (v v' : Instance.t) (l : sort) :
  relevance_of_sort (subst_instance_sort v l) = relevance_of_sort (subst_instance_sort v' l).
Proof. destruct l; reflexivity. Qed.

(** The three comparisons of the entries. The types of a sort entry are
    towers of lifts over a sort, and those of an arity entry are towers over
    a product whose codomain is a tower over a sort. *)
Definition sort_decider : Type :=
  forall T T' l l' U U' a a', uc T = tSort l -> uc T' = tSort l' ->
    entry_cover a a' T T' U U' ->
    option (conversion_result (∥ Chain Σ Γ a a' ∥)).

Definition other_decider : Type :=
  forall T T' U U' a a', entry_cover a a' T T' U U' -> ∥ typing Σ Γ a' T ∥ ->
    relevance_of_sort U = relevance_of_sort U' ->
    option (conversion_result (∥ convSpec0 typing Σ Γ a a' T ∥)).

Definition arity_decider : Type :=
  forall T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a',
    uc T = tProd na sA sB D C -> uc C = tSort l ->
    uc T' = tProd na' sA' sB' D' C' -> uc C' = tSort l' ->
    ∥ Chain Σ Γ D D' ∥ -> entry_cover a a' T T' U U' ->
    Sort.is_sprop U = false -> Sort.is_sprop U' = false ->
    option (conversion_result
      (∥ arity_body (Σ := Σ) Γ na sA sB D C na' sA' sB' D' C' a a' ∥)).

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

Lemma walk_sort_refuted {s s' } {d : context_decl} {tel l a a' args args' T' U U'} :
  uc d.(decl_type) = tSort l ->
  entry_cover a a' (subst0 s (subst_instance u d.(decl_type))) T' U U' ->
  (∥ Chain Σ Γ a a' ∥ -> False) ->
  ∥ args_goal (Σ := Σ) Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ∥ -> False.
Proof.
  intros e cover no [goal]. apply no. destruct (entry_cover_left_typed cover) as [[ha hT]].
  apply sq.
  pose proof (along_lower _ _ _ _ _ _ _ hT ha) as ha0. rewrite e, subst_inst_sort in ha0.
  exact (entry_goal_sort_inv e (fst (args_goal_cons_inv goal)) ha0).
Qed.

Lemma walk_sort_goal {s s' } {d : context_decl} {l a a'} :
  uc d.(decl_type) = tSort l -> ∥ Chain Σ Γ a a' ∥ ->
  ∥ entry_goal (Σ := Σ) Γ u u' s s' d.(decl_type) a a' ∥.
Proof. destruct sw as [w]. intros e [ch]. apply sq. exact (entry_goal_sort w e ch). Qed.

Lemma walk_other_goal {s s' } {d : context_decl} {a a' T T' U U'} :
  entry_other d.(decl_type) -> entry_cover a a' T T' U U' ->
  ∥ convSpec0 typing Σ Γ a a' T ∥ ->
  ∥ entry_goal (Σ := Σ) Γ u u' s s' d.(decl_type) a a' ∥.
Proof. destruct sw as [w].
  intros other cover [cv]. destruct (entry_cover_left_typed cover) as [[typed _]].
  apply sq. exact (entry_goal_other w other typed cv).
Qed.

Lemma walk_other_refuted {s s' } {d : context_decl} {tel a a' args args' T T' U U'} :
  entry_other d.(decl_type) -> entry_cover a a' T T' U U' ->
  (∥ convSpec0 typing Σ Γ a a' T ∥ -> False) ->
  ∥ args_goal (Σ := Σ) Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ∥ -> False.
Proof.
  intros other cover no [goal]. destruct (entry_cover_left_typed cover) as [[typed _]].
  apply no. apply sq.
  exact (entry_goal_other_inv other (fst (args_goal_cons_inv goal)) typed).
Qed.

Lemma walk_arity_goal {s s' } {d : context_decl} {na sA sB D C j l a a'} :
  uc d.(decl_type) = tProd na sA sB D C -> uc D = tRel j -> uc C = tSort l ->
  j < #|s| -> j < #|s'| ->
  ∥ arity_body (Σ := Σ) Γ na (subst_instance_sort u sA) (subst_instance_sort u sB)
      (subst0 s (subst_instance u D)) (subst s 1 (subst_instance u C))
      na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
      (subst0 s' (subst_instance u' D)) (subst s' 1 (subst_instance u' C)) a a' ∥ ->
  ∥ entry_goal (Σ := Σ) Γ u u' s s' d.(decl_type) a a' ∥.
Proof.
  destruct sw as [w]. intros e eD eC hj hj' [body]. apply sq.
  rewrite !(tower_sort_subst C l _ _ _ eC) in body.
  exact (entry_goal_arity w e eD eC hj hj' body).
Qed.

Lemma walk_arity_refuted {s s' } {d : context_decl} {tel na sA sB D C j l a a' args args' T' U U'} :
  uc d.(decl_type) = tProd na sA sB D C -> uc D = tRel j -> uc C = tSort l ->
  j < #|s| -> j < #|s'| ->
  entry_cover a a' (subst0 s (subst_instance u d.(decl_type))) T' U U' ->
  (∥ arity_body (Σ := Σ) Γ na (subst_instance_sort u sA) (subst_instance_sort u sB)
      (subst0 s (subst_instance u D)) (subst s 1 (subst_instance u C))
      na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
      (subst0 s' (subst_instance u' D)) (subst s' 1 (subst_instance u' C)) a a' ∥ -> False) ->
  ∥ args_goal (Σ := Σ) Γ u u' s s' (d :: tel) (a :: args) (a' :: args') ∥ -> False.
Proof.
  destruct sw as [w].
  intros e eD eC hj hj' cover no [goal]. destruct (entry_cover_left_typed cover) as [[ha hT]].
  apply no. apply sq.
  pose proof (fst (args_goal_cons_inv goal)) as eg.
  destruct (along_typed _ _ _ _ _ _ hT) as [Pu hPu].
  pose proof (along_lower _ _ _ _ _ _ _ hT ha) as ha0.
  rewrite e, subst_inst_prod in hPu. rewrite e, subst_inst_prod in ha0.
  rewrite !(tower_sort_subst C l _ _ _ eC). rewrite (tower_sort_subst C l _ _ _ eC) in hPu.
  rewrite (tower_sort_subst C l _ _ _ eC) in ha0.
  exact (entry_goal_arity_inv w e eD eC hj hj' hPu ha0 eg).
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
  pose proof (fst (fst (movable_cons_inv mov))) as nolet.
  pose proof (snd (fst (movable_cons_inv mov))) as hm.
  pose proof (snd (movable_cons_inv mov)) as mov'.
  pose proof (args_cover_head nolet cover) as ecover.
  pose proof (args_cover_tail nolet cover) as cover'.
  destruct (entry_kind d.(decl_type))
    as [[[l e]|[na [sA [sB [D [C [j [l [e [eD eC]]]]]]]]]]|other].
  - destruct (dec_sort _ _ _ _ _ _ a a'
      (PCUICTowerNormal.up_core_subst_inst_sort _ s 0 u _ e)
      (PCUICTowerNormal.up_core_subst_inst_sort _ s' 0 u' _ e) ecover) as [[yes|e0 no]|].
    3:{ exact None. }
    2:{ exact (Some (ConvError e0 (walk_sort_refuted e ecover no))). }
    assert (inv' : walk_inv (era d.(decl_type) :: pre) (a :: s) (a' :: s')).
    { rewrite (kind_sort_erased e). exact (walk_inv_sort inv yes). }
    destruct (rec _ _ _ args args' mov' inv' cover') as [[rest|e0 no]|].
    + exact (Some (ConvSuccess (walk_cons (walk_sort_goal e yes) rest))).
    + exact (Some (ConvError e0 (walk_tail_refuted no))).
    + exact None.
  - pose proof (walk_arity_domains mov inv e eD eC ecover) as dom.
    destruct (dec_arity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a a'
      (PCUICTowerNormal.up_core_subst_inst_prod _ s 0 u _ _ _ _ _ e)
      (PCUICTowerNormal.up_core_subst_inst_sort _ s 1 u _ eC)
      (PCUICTowerNormal.up_core_subst_inst_prod _ s' 0 u' _ _ _ _ _ e)
      (PCUICTowerNormal.up_core_subst_inst_sort _ s' 1 u' _ eC)
      (proj1 dom) ecover
      (arity_entry_nonproof s u _ e eC (entry_cover_left_sorted ecover))
      (arity_entry_nonproof s' u' _ e eC (entry_cover_right_sorted ecover)))
      as [[yes|e0 no]|].
    3:{ exact None. }
    2:{ exact (Some (ConvError e0
          (walk_arity_refuted e eD eC (proj1 (proj2 dom)) (proj2 (proj2 dom)) ecover no))). }
    assert (inv' : walk_inv (era d.(decl_type) :: pre) (a :: s) (a' :: s')).
    { apply walk_inv_other; [|exact inv].
      destruct (kind_arity_erased e eD eC) as [n0 [a0 [b0 ee]]]. rewrite ee. discriminate. }
    destruct (rec _ _ _ args args' mov' inv' cover') as [[rest|e0 no]|].
    + exact (Some (ConvSuccess (walk_cons
        (walk_arity_goal e eD eC (proj1 (proj2 dom)) (proj2 (proj2 dom)) yes) rest))).
    + exact (Some (ConvError e0 (walk_tail_refuted no))).
    + exact None.
  - destruct (dec_other _ _ _ _ a a' ecover
      (other_retype hm other inv (entry_cover_left_sorted ecover)
        (entry_cover_right_sorted ecover) (entry_cover_right_typed ecover))
      (instance_sort_relevance u u' d.(decl_sort))) as [[yes|e0 no]|].
    3:{ exact None. }
    2:{ exact (Some (ConvError e0 (walk_other_refuted other ecover no))). }
    assert (inv' : walk_inv (era d.(decl_type) :: pre) (a :: s) (a' :: s')).
    { exact (walk_inv_other (other_not_sort other (entry_cover_left_sorted ecover)) inv). }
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
Context (sort_total : forall T T' l l' U U' a a' e e' c,
  dec_sort T T' l l' U U' a a' e e' c <> None).
Context (other_total : forall T T' U U' a a' c t r, dec_other T T' U U' a a' c t r <> None).
Context (arity_total : forall T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a'
    eT eC eT' eC' ch c np np',
  dec_arity T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a' eT eC eT' eC' ch c np np' <> None).

Lemma walk_step_total d tel (rec : walk_at tel)
    (rec_total : forall pre s s' args args' mov inv cover,
      rec pre s s' args args' mov inv cover <> None) :
  forall pre s s' args args' mov inv cover,
    walk_step d tel rec pre s s' args args' mov inv cover <> None.
Proof.
  intros pre s s' args args' mov inv cover. unfold walk_step.
  destruct args as [|a args]; [discriminate|].
  destruct args' as [|a' args']; [discriminate|].
  destruct (entry_kind d.(decl_type))
    as [[[l e]|[na [sA [sB [D [C [j [l [e [eD eC]]]]]]]]]]|other].
  - match goal with |- context [dec_sort ?T ?T' ?l ?l' ?U ?U' ?a ?a' ?e ?e' ?c] =>
      pose proof (sort_total T T' l l' U U' a a' e e' c) as t0;
      destruct (dec_sort T T' l l' U U' a a' e e' c) as [[yes|e0 no]|];
        [|discriminate|contradiction] end.
    match goal with |- context [rec ?p ?s ?s' ?a ?a' ?m ?i ?c] =>
      pose proof (rec_total p s s' a a' m i c) as t1;
      destruct (rec p s s' a a' m i c) as [[rest|e1 no]|];
        [discriminate|discriminate|contradiction] end.
  - match goal with |- context [dec_arity ?T ?T' ?na ?sA ?sB ?D ?C ?l ?na' ?sA' ?sB' ?D' ?C' ?l'
        ?U ?U' ?a ?a' ?eT ?eC ?eT' ?eC' ?ch ?c ?np ?np'] =>
      pose proof (arity_total T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a'
        eT eC eT' eC' ch c np np') as t0;
      destruct (dec_arity T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a'
        eT eC eT' eC' ch c np np') as [[yes|e0 no]|];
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
