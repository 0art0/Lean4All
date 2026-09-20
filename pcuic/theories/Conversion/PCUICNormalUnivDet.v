(* Distributed under the terms of the MIT license. *)
(** * Determinism of normalization up to universes

    Two terms that are equal up to equivalent universes have normal forms
    that are equal as normal forms. The proof follows the determinism of
    normalization ([normal_derivation_det]), with the two derivations about
    related terms rather than identical ones. This is what relates two
    instances of a declared term at universe instances with equal normal
    forms, which the closure lemma needs for the types of constants and the
    types of projections. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICInduction
  PCUICEquality PCUICUnivSubst PCUICUnivSubstitutionConv PCUICCases PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal PCUICNormalReduction
  PCUICNormalDet PCUICNormalFormEquality PCUICNormalComplete.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section UnivEq.
Context {cf : checker_flags} (φ : UnivConstraintSet.t).

(** Equality up to equivalent universes, with universe instances compared
    pointwise (no variance: the global environment is empty). *)
Definition ueq (t u : term) : Type :=
  eq_term_upto_univ empty_global_env (compare_universe φ) (compare_sort φ) Conv t u.

(** Pointwise equivalent instances give equivalent instances of a
    universe. *)
Lemma val_subst_instance_eq {u u' v} l :
  cmp_universe_instance (eq_universe φ) u u' -> satisfies v φ ->
  val v (subst_instance_universe u l) = val v (subst_instance_universe u' l).
Proof.
  intros hu hv.
  rw (subst_instance_universe_val u l v (subst_instance_valuation u' v)); [reflexivity| |].
  2: now rw subst_instance_universe_val'.
  intro n. cbn. revert n. induction hu as [|a a' u u' ha hu IH]; intros [|n]; cbn; try reflexivity.
  - exact (ha v hv).
  - exact (IH n).
Qed.

Lemma eq_universe_subst_instance {u u'} l :
  cmp_universe_instance (eq_universe φ) u u' ->
  eq_universe φ (subst_instance_universe u l) (subst_instance_universe u' l).
Proof. intros hu v hv. exact (val_subst_instance_eq l hu hv). Qed.

Lemma cmp_instance_subst_instance {u u'} i :
  cmp_universe_instance (eq_universe φ) u u' ->
  cmp_universe_instance (compare_universe φ Conv) (subst_instance u i) (subst_instance u' i).
Proof.
  intro hu. unfold cmp_universe_instance, subst_instance. cbn. unfold subst_instance_instance.
  induction i as [|a i IH]; cbn; constructor; [|exact IH].
  exact (eq_universe_subst_instance a hu).
Qed.

Lemma compare_sort_subst_instance {u u'} s :
  cmp_universe_instance (eq_universe φ) u u' ->
  compare_sort φ Conv (subst_instance_sort u s) (subst_instance_sort u' s).
Proof.
  intro hu. destruct s; cbn; try exact I. exact (eq_universe_subst_instance t hu).
Qed.

(** Two instances of a term at pointwise equivalent universe instances. *)
Lemma ueq_subst_instance {u u'} t :
  cmp_universe_instance (eq_universe φ) u u' -> ueq (subst_instance u t) (subst_instance u' t).
Proof.
  intro hu. unfold ueq. generalize 0 as napp.
  induction t using term_forall_list_ind; intro napp; cbn; try solve [constructor].
  - constructor. induction X; cbn; constructor; auto.
  - constructor. exact (compare_sort_subst_instance s hu).
  - constructor; auto; reflexivity.
  - constructor; auto; reflexivity.
  - constructor; auto; reflexivity.
  - constructor; auto.
  - constructor. exact (cmp_instance_subst_instance u0 hu).
  - constructor. cbn. exact (cmp_instance_subst_instance u0 hu).
  - constructor. cbn. exact (cmp_instance_subst_instance u0 hu).
  - destruct X as (Xpars & Xidx & _ & Xr). constructor.
    + cbn. repeat split.
      * clear -Xpars. cbn. revert Xpars. generalize (pparams p). intros l0 X. induction X; cbn; constructor; auto.
      * clear -Xidx. cbn. revert Xidx. generalize (pindices p). intros l0 X. induction X; cbn; constructor; auto.
      * exact (cmp_instance_subst_instance _ hu).
      * cbn. reflexivity.
      * exact (Xr 0).
    + exact (IHt 0).
    + clear -X0. unfold eq_branches. induction X0 as [|b l [_ hb] _ IH]; cbn; constructor; auto.
      split; [reflexivity|exact (hb 0)].
  - constructor. auto.
  - constructor. unfold eq_mfixpoint. induction X as [|d m [hty hbd] _ IH]; cbn; constructor; auto.
  - constructor. unfold eq_mfixpoint. induction X as [|d m [hty hbd] _ IH]; cbn; constructor; auto.
  - destruct p as [? [] ]; cbn in X |- *; constructor; try constructor; cbn in *; auto.
    all: destruct X as (Xt & Xd & Xv).
    + exact (eq_universe_subst_instance _ hu).
    + exact (Xd 0).
    + exact (Xt 0).
    + clear -Xv. induction Xv; cbn; constructor; auto.
Qed.

(** ** Basic properties *)

Lemma ueq_refl t : ueq t t.
Proof. unfold ueq. reflexivity. Qed.

Lemma ueq_sym {t u} : ueq t u -> ueq u t.
Proof. unfold ueq. intro h. now symmetry. Qed.

Lemma ueq_trans {t u v} : ueq t u -> ueq u v -> ueq t v.
Proof. unfold ueq. intros h h'. now transitivity u. Qed.

Lemma ueq_lift n k {t t'} : ueq t t' -> ueq (lift n k t) (lift n k t').
Proof. intro h. exact (eq_term_upto_univ_lift _ _ _ _ n 0 k _ _ h). Qed.

Lemma ueq_subst {s s'} k {t t'} : All2 ueq s s' -> ueq t t' -> ueq (subst s k t) (subst s' k t').
Proof.
  intros hs h. eapply eq_term_upto_univ_substs; [intros ? ? x; exact x|intros ? ? x; exact x|exact h|exact hs].
Qed.

Lemma ueq_subst1 {a a' t t'} : ueq a a' -> ueq t t' -> ueq (t {0 := a}) (t' {0 := a'}).
Proof. intros ha h. unfold subst1. apply ueq_subst; [constructor; [exact ha|constructor]|exact h]. Qed.

Lemma All2_ueq_refl l : All2 ueq l l.
Proof. induction l; constructor; [apply ueq_refl|assumption]. Qed.

(** ** Contexts, position by position *)

Definition uopt (o o' : option term) : Type :=
  match o, o' with
  | None, None => unit
  | Some b, Some b' => ueq b b'
  | _, _ => False
  end.

Definition udecl (d d' : context_decl) : Type :=
  eq_binder_annot d.(decl_name) d'.(decl_name) × uopt d.(decl_body) d'.(decl_body) ×
  ueq d.(decl_type) d'.(decl_type).

Definition uctx : context -> context -> Type := All2 udecl.

Lemma udecl_refl d : udecl d d.
Proof.
  split; [reflexivity|split; [|apply ueq_refl]]. destruct (decl_body d); [apply ueq_refl|exact tt].
Qed.

Lemma uctx_refl Γ : uctx Γ Γ.
Proof. induction Γ; constructor; [apply udecl_refl|assumption]. Qed.

Lemma udecl_map {f g d d'} : (forall t t', ueq t t' -> ueq (f t) (g t')) ->
  udecl d d' -> udecl (map_decl f d) (map_decl g d').
Proof.
  intros hf (hn & hb & ht). split; [exact hn|split; [|exact (hf _ _ ht)]].
  destruct d as [na [b|] T], d' as [na' [b'|] T']; cbn in *; try contradiction; auto.
Qed.

Lemma uctx_fold_context_k {f g Γ Γ'} :
  (forall k t t', ueq t t' -> ueq (f k t) (g k t')) -> uctx Γ Γ' ->
  uctx (fold_context_k f Γ) (fold_context_k g Γ').
Proof.
  intros hf h. induction h as [|d d' Γ Γ' hd h IH]; [constructor|].
  rw !fold_context_k_snoc0. rw -(All2_length h). constructor; [|exact IH].
  exact (udecl_map (hf _) hd).
Qed.

Lemma uctx_subst_context {s s'} k {Γ Γ'} : All2 ueq s s' -> uctx Γ Γ' ->
  uctx (subst_context s k Γ) (subst_context s' k Γ').
Proof. intros hs. apply uctx_fold_context_k. intros k' t t'. exact (ueq_subst _ hs). Qed.

Lemma uctx_lift_context n k {Γ Γ'} : uctx Γ Γ' -> uctx (lift_context n k Γ) (lift_context n k Γ').
Proof. apply uctx_fold_context_k. intros k' t t'. exact (ueq_lift _ _). Qed.

Lemma uctx_app {Γ Γ' Δ Δ'} : uctx Γ Γ' -> uctx Δ Δ' -> uctx (Γ ,,, Δ) (Γ' ,,, Δ').
Proof. intros h h'. unfold uctx, app_context. apply All2_app; assumption. Qed.

Lemma uctx_subst_instance {u u'} Γ :
  cmp_universe_instance (eq_universe φ) u u' -> uctx (subst_instance u Γ) (subst_instance u' Γ).
Proof.
  intro hu. induction Γ as [|[na [b|] T] Γ IH]; [constructor| |]; constructor; try exact IH.
  all: split; [reflexivity|split; cbn; try exact tt]; now apply ueq_subst_instance.
Qed.

Lemma uctx_length {Γ Γ'} : uctx Γ Γ' -> #|Γ| = #|Γ'|.
Proof. exact (All2_length). Qed.

Lemma uctx_assumptions {Γ Γ'} : uctx Γ Γ' -> context_assumptions Γ = context_assumptions Γ'.
Proof.
  induction 1 as [|[na [b|] T] [na' [b'|] T'] Γ Γ' (_ & hb & _) _ IH]; cbn in *; try contradiction; congruence.
Qed.

Lemma uctx_reln {Γ Γ'} acc n : uctx Γ Γ' -> reln acc n Γ = reln acc n Γ'.
Proof.
  intro h. revert acc n.
  induction h as [|[na [b|] T] [na' [b'|] T'] Γ Γ' (_ & hb & _) _ IH]; intros acc n;
    cbn in *; try contradiction; auto.
Qed.

Lemma uctx_to_extended_list_k {Γ Γ'} k : uctx Γ Γ' -> to_extended_list_k Γ k = to_extended_list_k Γ' k.
Proof. exact (uctx_reln [] k). Qed.

Lemma ueq_extended_subst {Γ Γ'} n : uctx Γ Γ' -> All2 ueq (extended_subst Γ n) (extended_subst Γ' n).
Proof.
  intro h. revert n.
  induction h as [|[na [b|] T] [na' [b'|] T'] Γ Γ' (_ & hb & _) h IH]; intro n;
    cbn in *; try contradiction; constructor; auto.
  - rw (uctx_assumptions h) (All2_length (IH n)). apply ueq_subst; [exact (IH n)|].
    now apply ueq_lift.
  - apply ueq_refl.
Qed.

Lemma ueq_expand_lets_k {Γ Γ'} k {t t'} : uctx Γ Γ' -> ueq t t' ->
  ueq (expand_lets_k Γ k t) (expand_lets_k Γ' k t').
Proof.
  intros h ht. unfold expand_lets_k. rw (uctx_assumptions h) (uctx_length h).
  apply ueq_subst; [exact (ueq_extended_subst 0 h)|now apply ueq_lift].
Qed.

Lemma uctx_expand_lets_k_ctx {Γ Γ'} k {Δ Δ'} : uctx Γ Γ' -> uctx Δ Δ' ->
  uctx (expand_lets_k_ctx Γ k Δ) (expand_lets_k_ctx Γ' k Δ').
Proof.
  intros h hd. unfold expand_lets_k_ctx. rw (uctx_assumptions h) (uctx_length h).
  apply uctx_subst_context; [exact (ueq_extended_subst 0 h)|now apply uctx_lift_context].
Qed.

Lemma ueq_inds m {u u'} l :
  cmp_universe_instance (eq_universe φ) u u' -> All2 ueq (inds m u l) (inds m u' l).
Proof.
  intro hu. unfold inds. induction #|l|; constructor; auto.
  constructor. cbn. exact hu.
Qed.

(** Contexts that differ only by the names of their binders. *)
Lemma uctx_set_binder_names {nas nas' Γ Γ'} :
  All2 eq_binder_annot nas nas' -> uctx Γ Γ' ->
  uctx (map2 set_binder_name nas Γ) (map2 set_binder_name nas' Γ').
Proof.
  intro hn. revert Γ Γ'. induction hn as [|na na' nas nas' e hn IH]; intros Γ Γ' h; [constructor|].
  destruct h as [|d d' Γ Γ' (_ & hb & ht) h]; [constructor|]. cbn. constructor; [|exact (IH _ _ h)].
  exact (e, (hb, ht)).
Qed.

Lemma forget_types_names {Γ Γ'} : eq_context_upto_names Γ Γ' ->
  All2 eq_binder_annot (forget_types Γ) (forget_types Γ').
Proof. induction 1 as [|d d' Γ Γ' [] _ IH]; constructor; assumption. Qed.

(** Contexts that differ only by names, at pointwise equivalent universe
    instances. *)
Lemma uctx_names_subst_instance {u u' Γ Γ'} :
  cmp_universe_instance (eq_universe φ) u u' -> eq_context_upto_names Γ Γ' ->
  uctx (subst_instance u Γ) (subst_instance u' Γ').
Proof.
  intro hu. induction 1 as [|d d' Γ Γ' [na na' T e|na na' b T e] _ IH]; constructor; try exact IH.
  all: split; [exact e|split; cbn; try exact tt]; now apply ueq_subst_instance.
Qed.

Lemma uctx_inst_case_context {pars pars' u u' Γ Γ'} :
  All2 ueq pars pars' -> cmp_universe_instance (eq_universe φ) u u' -> eq_context_upto_names Γ Γ' ->
  uctx (inst_case_context pars u Γ) (inst_case_context pars' u' Γ').
Proof.
  intros hp hu hn. unfold inst_case_context. apply uctx_subst_context.
  - now apply All2_rev.
  - exact (uctx_names_subst_instance hu hn).
Qed.

(** ** Applications, binders and the functions of matches *)

Lemma ueq_napp {t t'} n : ueq t t' ->
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv n t t'.
Proof.
  intro h. eapply (eq_term_upto_univ_leq _ _ _ Conv 0 n); [intros ? ? x; exact x|intros ? ? x; exact x|lia|exact h].
Qed.

(** Without a global environment, the number of arguments a term is applied
    to does not matter: no inductive has a variance. *)
Lemma ueq_napp_any {t t'} n m :
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv n t t' ->
  eq_term_upto_univ_napp empty_global_env (compare_universe φ) (compare_sort φ) Conv m t t'.
Proof.
  induction t in t', n, m |- * using term_forall_list_ind; intro h; depelim h; constructor; eauto.
Qed.

Lemma ueq_mkApps {f f' l l'} : ueq f f' -> All2 ueq l l' -> ueq (mkApps f l) (mkApps f' l').
Proof. intros hf hl. apply eq_term_upto_univ_mkApps; [exact (ueq_napp _ hf)|exact hl]. Qed.

Lemma ueq_mkLambda_or_LetIn {d d' t t'} : udecl d d' -> ueq t t' ->
  ueq (mkLambda_or_LetIn d t) (mkLambda_or_LetIn d' t').
Proof.
  intros (hn & hb & hT) h. destruct d as [na [b|] T], d' as [na' [b'|] T']; cbn in *; try contradiction.
  - constructor; assumption.
  - constructor; assumption.
Qed.

Lemma ueq_it_mkLambda_or_LetIn {Γ Γ' t t'} : uctx Γ Γ' -> ueq t t' ->
  ueq (it_mkLambda_or_LetIn Γ t) (it_mkLambda_or_LetIn Γ' t').
Proof.
  intro h. revert t t'. induction h as [|d d' Γ Γ' hd h IH]; intros t t' ht; [exact ht|].
  cbn. apply IH. exact (ueq_mkLambda_or_LetIn hd ht).
Qed.

Definition upred (p p' : predicate term) : Type := eq_predicate ueq (eq_universe φ) p p'.

Lemma All2_eq_context_upto_names_refl Γ : eq_context_upto_names Γ Γ.
Proof. induction Γ as [|[na [b|] T] Γ IH]; constructor; auto; constructor; reflexivity. Qed.

Lemma uctx_case_predicate_context ind mdecl idecl {p p'} : upred p p' ->
  uctx (case_predicate_context ind mdecl idecl p) (case_predicate_context ind mdecl idecl p').
Proof.
  intros (hpars & _ & hu & hctx & _). unfold case_predicate_context, case_predicate_context_gen.
  apply uctx_set_binder_names; [exact (forget_types_names hctx)|].
  unfold pre_case_predicate_context_gen.
  exact (uctx_inst_case_context hpars hu (All2_eq_context_upto_names_refl _)).
Qed.

Lemma uctx_case_branch_context_gen ind mdecl {pars pars' u u' nas nas'} cdecl :
  All2 ueq pars pars' -> cmp_universe_instance (eq_universe φ) u u' -> All2 eq_binder_annot nas nas' ->
  uctx (case_branch_context_gen ind mdecl pars u nas cdecl) (case_branch_context_gen ind mdecl pars' u' nas' cdecl).
Proof.
  intros hp hu hn. unfold case_branch_context_gen. apply uctx_set_binder_names; [exact hn|].
  unfold pre_case_branch_context_gen.
  exact (uctx_inst_case_context hp hu (All2_eq_context_upto_names_refl _)).
Qed.

Lemma ueq_case_branch_type_gen ind mdecl idecl {pars pars' u u' nas nas' ptm ptm'} i cdecl :
  All2 ueq pars pars' -> cmp_universe_instance (eq_universe φ) u u' -> All2 eq_binder_annot nas nas' ->
  ueq ptm ptm' ->
  uctx (case_branch_type_gen ind mdecl idecl pars u nas ptm i cdecl).1
       (case_branch_type_gen ind mdecl idecl pars' u' nas' ptm' i cdecl).1 ×
  ueq (case_branch_type_gen ind mdecl idecl pars u nas ptm i cdecl).2
      (case_branch_type_gen ind mdecl idecl pars' u' nas' ptm' i cdecl).2.
Proof.
  intros hp hu hn ht. cbn. split; [exact (uctx_case_branch_context_gen ind mdecl cdecl hp hu hn)|].
  apply ueq_mkApps; [now apply ueq_lift|]. apply All2_app.
  - apply All2_map. clear -hp hu. induction (cstr_indices cdecl) as [|x l IH]; constructor; [|exact IH].
    apply ueq_subst; [now apply All2_rev|].
    apply ueq_expand_lets_k; [exact (uctx_subst_instance _ hu)|].
    apply ueq_subst; [exact (ueq_inds _ _ hu)|]. now apply ueq_subst_instance.
  - constructor; [|constructor]. apply ueq_mkApps.
    + constructor. cbn. exact hu.
    + apply All2_app; [|apply All2_ueq_refl]. apply All2_map. clear -hp.
      induction hp; constructor; [now apply ueq_lift|assumption].
Qed.

Definition ubranch (br br' : branch term) : Type := eq_branch ueq br br'.

Lemma ueq_iota_red npar {p p' args args' br br'} :
  upred p p' -> All2 ueq args args' -> ubranch br br' ->
  ueq (iota_red npar p args br) (iota_red npar p' args' br').
Proof.
  intros (hpars & _ & hu & _) ha (hctx & hb). unfold iota_red.
  apply ueq_subst; [apply All2_rev; now apply All2_skipn|].
  apply ueq_expand_lets_k; [|exact hb].
  exact (uctx_inst_case_context hpars hu hctx).
Qed.

Definition umfix (mfix mfix' : mfixpoint term) : Type := eq_mfixpoint ueq mfix mfix'.

Lemma ueq_fix_subst {mfix mfix'} : umfix mfix mfix' -> All2 ueq (fix_subst mfix) (fix_subst mfix').
Proof.
  intro h. unfold fix_subst. rw -(All2_length h).
  induction #|mfix|; constructor; [constructor; exact h|assumption].
Qed.

Lemma ueq_cofix_subst {mfix mfix'} : umfix mfix mfix' -> All2 ueq (cofix_subst mfix) (cofix_subst mfix').
Proof.
  intro h. unfold cofix_subst. rw -(All2_length h).
  induction #|mfix|; constructor; [constructor; exact h|assumption].
Qed.

Lemma umfix_nth {mfix mfix' idx d} : umfix mfix mfix' -> nth_error mfix idx = Some d ->
  ∑ d', (nth_error mfix' idx = Some d') × ueq d.(dtype) d'.(dtype) × ueq d.(dbody) d'.(dbody) ×
    (d.(rarg) = d'.(rarg)) × eq_binder_annot d.(dname) d'.(dname).
Proof.
  intros h e. destruct (All2_nth_error_Some _ _ h e) as (d' & e' & hd). exists d'. split; [exact e'|exact hd].
Qed.

Lemma ueq_unfold_fix {mfix mfix' idx narg fn} : umfix mfix mfix' ->
  unfold_fix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_fix mfix' idx = Some (narg, fn')) × ueq fn fn'.
Proof.
  intros h e. unfold unfold_fix in *. destruct (nth_error mfix idx) as [d|] eqn:ed; [|discriminate e].
  noconf e. destruct (umfix_nth h ed) as (d' & -> & _ & hb & er & _).
  exists (subst0 (fix_subst mfix') (dbody d')). rw -er. split; [reflexivity|].
  exact (ueq_subst 0 (ueq_fix_subst h) hb).
Qed.

Lemma ueq_unfold_cofix {mfix mfix' idx narg fn} : umfix mfix mfix' ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_cofix mfix' idx = Some (narg, fn')) × ueq fn fn'.
Proof.
  intros h e. unfold unfold_cofix in *. destruct (nth_error mfix idx) as [d|] eqn:ed; [|discriminate e].
  noconf e. destruct (umfix_nth h ed) as (d' & -> & _ & hb & er & _).
  exists (subst0 (cofix_subst mfix') (dbody d')). rw -er. split; [reflexivity|].
  exact (ueq_subst 0 (ueq_cofix_subst h) hb).
Qed.

Lemma ueq_make_projections ci {c c' pars pars' idx idx' u u' pctx pctx'} bctx {ctx ctx' args args'} :
  ueq c c' -> All2 ueq pars pars' -> All2 ueq idx idx' -> cmp_universe_instance (eq_universe φ) u u' ->
  eq_context_upto_names pctx pctx' -> #|ctx| = #|ctx'| -> uctx args args' ->
  All2 ueq (make_projections ci c pars idx u pctx bctx ctx args)
    (make_projections ci c' pars' idx' u' pctx' bctx ctx' args').
Proof.
  intros hc hp hi hu hn el h.
  induction h as [|[na [b|] T] [na' [b'|] T'] args args' (_ & hb & hT) h IH]; cbn in *;
    try contradiction; [constructor|exact IH|].
  constructor; [|exact IH]. constructor; [|exact hc|].
  - repeat split; cbn; try assumption.
    rw (All2_length hn). apply ueq_lift. apply ueq_subst; [exact IH|].
    exact (ueq_expand_lets_k 0 h hT).
  - constructor; [|constructor]. split; cbn; [apply All2_eq_context_upto_names_refl|].
    rw el (All2_length h). apply ueq_refl.
Qed.

Lemma ueq_type_of_constructor mdecl cdecl c {u u'} :
  cmp_universe_instance (eq_universe φ) u u' ->
  ueq (type_of_constructor mdecl cdecl c u) (type_of_constructor mdecl cdecl c u').
Proof.
  intro hu. unfold type_of_constructor. apply ueq_subst; [exact (ueq_inds _ _ hu)|].
  now apply ueq_subst_instance.
Qed.

Lemma uctx_fix_context {mfix mfix'} : umfix mfix mfix' -> uctx (fix_context mfix) (fix_context mfix').
Proof.
  intro h. unfold fix_context, uctx. apply All2_rev. unfold mapi.
  assert (H : forall k, All2 udecl
    (mapi_rec (fun i d => vass d.(dname) (lift i 0 d.(dtype))) mfix k)
    (mapi_rec (fun i d => vass d.(dname) (lift i 0 d.(dtype))) mfix' k)).
  { induction h as [|d d' m m' (ht & _ & _ & hn) h IH]; intro k; cbn; [constructor|].
    constructor; [|exact (IH _)].
    split; [exact hn|split; [exact tt|now apply ueq_lift]]. }
  exact (H 0).
Qed.

End UnivEq.

(** * The irrelevant-case data of universe-equivalent matches *)

Section IrrelevantCase.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Local Abbreviation φ := (global_ext_constraints Σ).

Lemma ueq_case_predicate_term ci mdecl idecl {p p'} : upred φ p p' ->
  ueq φ (case_predicate_term ci mdecl idecl p) (case_predicate_term ci mdecl idecl p').
Proof.
  intro hp. unfold case_predicate_term.
  apply ueq_it_mkLambda_or_LetIn; [exact (uctx_case_predicate_context φ _ _ _ hp)|].
  exact hp.2.2.2.2.
Qed.

Lemma ueq_case_branch_result ci mdecl idecl {p p' br br'} cdecl :
  upred φ p p' -> ubranch φ br br' ->
  uctx φ (case_branch_result ci mdecl idecl p br cdecl).1 (case_branch_result ci mdecl idecl p' br' cdecl).1 ×
  ueq φ (case_branch_result ci mdecl idecl p br cdecl).2 (case_branch_result ci mdecl idecl p' br' cdecl).2.
Proof.
  intros hp hb. unfold case_branch_result, case_branch_type.
  apply ueq_case_branch_type_gen.
  - exact hp.1.
  - exact hp.2.2.1.
  - exact (forget_types_names hb.1).
  - exact (ueq_case_predicate_term ci mdecl idecl hp).
Qed.

Lemma ueq_irrelevant_case {Γ Γ' ci p p' c c' brs brs'}
    (d : irrelevant_case_data Σ Γ ci p c brs) (d' : irrelevant_case_data Σ Γ' ci p' c' brs') :
  upred φ p p' -> ueq φ c c' -> eq_branches (ueq φ) brs brs' ->
  (ic_mdecl d = ic_mdecl d') × (ic_idecl d = ic_idecl d') × (ic_cdecl d = ic_cdecl d') ×
  uctx φ (case_branch_result ci (ic_mdecl d) (ic_idecl d) p (ic_branch d) (ic_cdecl d)).1
    (case_branch_result ci (ic_mdecl d') (ic_idecl d') p' (ic_branch d') (ic_cdecl d')).1 ×
  ueq φ (ic_left d) (ic_left d') × ueq φ (ic_right d) (ic_right d') × ueq φ (ic_reduct d) (ic_reduct d').
Proof.
  intros hp hc hbrs.
  pose proof (ic_declared d) as hd. pose proof (ic_declared d') as hd'.
  unshelve eapply declared_inductive_to_gen in hd, hd'; tea.
  destruct (declared_inductive_inj hd hd') as [em0 ei0].
  pose proof (eq_sym em0) as em. pose proof (eq_sym ei0) as ei. clear em0 ei0.
  assert (ec : ic_cdecl d = ic_cdecl d').
  { pose proof (ic_one_constructor d) as h. rw ei (ic_one_constructor d') in h. congruence. }
  assert (hb : ubranch φ (ic_branch d) (ic_branch d')).
  { pose proof (ic_one_branch d) as h. pose proof (ic_one_branch d') as h'. rw h h' in hbrs.
    now depelim hbrs. }
  destruct (ueq_case_branch_result ci (ic_mdecl d) (ic_idecl d) (ic_cdecl d) hp hb) as [hctx hty].
  split; [exact em|split; [exact ei|split; [exact ec|]]].
  unfold ic_left, ic_right, ic_reduct, case_comparison_left. rw -em -ei -ec.
  split; [exact hctx|]. split; [|split; [exact hty|]].
  - rw (uctx_length φ hctx). apply ueq_lift. unfold case_result_type.
    apply ueq_mkApps; [exact (ueq_case_predicate_term ci _ _ hp)|].
    rw -(ic_pindices d) -(ic_pindices d'). apply All2_app; [exact hp.2.1|].
    constructor; [exact hc|constructor].
  - apply ueq_iota_red; [exact hp| |exact hb].
    apply All2_rev. apply ueq_make_projections.
    + exact hc.
    + exact hp.1.
    + exact hp.2.1.
    + exact hp.2.2.1.
    + exact hp.2.2.2.1.
    + exact (uctx_length φ hctx).
    + exact hctx.
Qed.

End IrrelevantCase.

(** * Steps up to universes *)

Section Steps.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Local Abbreviation φ := (global_ext_constraints Σ).

Lemma uctx_lookup {Γ Γ' i d} : uctx φ Γ Γ' -> nth_error Γ i = Some d ->
  ∑ d', (nth_error Γ' i = Some d') × udecl φ d d'.
Proof. intros h e. exact (All2_nth_error_Some _ _ h e). Qed.

Lemma ueq_isConstruct_app {a a'} : ueq φ a a' -> isConstruct_app a = true -> isConstruct_app a' = true.
Proof.
  intros h hc. unfold isConstruct_app in hc |- *.
  destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc. destruct hd; try discriminate hc.
  pose proof (decompose_app_inv eda). subst a.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ h) as (h0 & l0 & (hh & _) & ->).
  depelim hh. now rw decompose_app_mkApps.
Qed.

Lemma udet_step j (h : normal_derivation Σ j) :
  normal_step_property (fun Γ t v => forall Γ' t' v', uctx φ Γ Γ' -> ueq φ t t' ->
    whred1 Σ Γ' t' v' -> ueq φ v v') j.
Proof.
  induction h; cbn [normal_step_property] in *; try exact tt;
    intros Γ' t' v' hΓ ht h'; unfold whred1 in h'.
  - (* beta *)
    unfold ueq in ht. depelim ht. depelim ht1. depelim h'.
    + exact (ueq_subst1 φ ht2 ht1_2).
    + exfalso. pose proof (e' := f_equal head H). rw head_mkApps in e'. discriminate e'.
    + exfalso. pose proof (e' := f_equal head H). rw head_mkApps in e'. discriminate e'.
    + exfalso. eapply deep_whred1_tLambda; eassumption.
  - (* zeta *)
    unfold ueq in ht. depelim ht. depelim h'. exact (ueq_subst1 φ ht1 ht3).
  - (* a local definition *)
    unfold ueq in ht. depelim ht. depelim h'.
    destruct (nth_error Γ i) as [dl|] eqn:el; cbn in e; [|discriminate e].
    destruct (uctx_lookup hΓ el) as (dr & er & (_ & hb & _)). rw er in e0. cbn in e0.
    destruct dl as [? [bl|] ?], dr as [? [br|] ?]; cbn in *; try discriminate; noconf e; noconf e0.
    apply ueq_lift. exact hb.
  - (* delta *)
    unfold ueq in ht. depelim ht. depelim h'.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. rw e in e0. noconf e0.
    now apply ueq_subst_instance.
  - (* relevant iota *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
    depelim hh. depelim h'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst args0.
      destruct (All2_nth_error_Some _ _ e3 e0) as (br1 & e7 & hbr). rw e5 in e7. noconf e7.
      exact (ueq_iota_red φ _ e2 hl hbr).
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. pose proof (e' := f_equal head H). rw !head_mkApps in e'. discriminate e'.
    + exfalso. eapply deep_whred1_tConstruct; eassumption.
  - (* irrelevant iota *)
    unfold ueq in ht. depelim ht. depelim h'.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exact (ueq_irrelevant_case d d0 e0 ht e1).2.2.2.2.2.2.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. pose proof (ic_relevance d). congruence.
  - (* cofixpoint under a match *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
    depelim hh. depelim h'.
    + exfalso. pose proof (e' := f_equal head H). rw !head_mkApps in e'. discriminate e'.
    + exfalso. pose proof (ic_relevance d). congruence.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      match goal with hm : eq_mfixpoint _ mfix mfix' |- _ =>
        destruct (ueq_unfold_cofix φ hm e0) as (fn' & ef & hf) end.
      match goal with hu : unfold_cofix mfix' idx = Some _ |- _ => rw ef in hu; noconf hu end.
      constructor; [exact e1| |exact e2]. exact (ueq_mkApps φ hf hl).
    + exfalso. eapply deep_whred1_tCoFix; eassumption.
  - (* cofixpoint under a projection *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
    depelim hh. depelim h'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      match goal with hm : eq_mfixpoint _ mfix mfix' |- _ =>
        destruct (ueq_unfold_cofix φ hm e) as (fn' & ef & hf) end.
      match goal with hu : unfold_cofix mfix' idx = Some _ |- _ => rw ef in hu; noconf hu end.
      constructor. exact (ueq_mkApps φ hf hl).
    + exfalso. pose proof (e' := f_equal head H). rw !head_mkApps in e'. discriminate e'.
    + exfalso. eapply deep_whred1_tCoFix; eassumption.
  - (* projection of a constructor *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
    depelim hh. depelim h'.
    + exfalso. pose proof (e' := f_equal head H). rw !head_mkApps in e'. discriminate e'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      destruct (All2_nth_error_Some _ _ hl e) as (a1 & e1 & ha). rw e0 in e1. noconf e1. exact ha.
    + exfalso. eapply deep_whred1_tConstruct; eassumption.
  - (* fixpoint *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_napp_mkApps_l_inv _ _ _ _ _ _ _ _ ht1) as (h0 & l0 & (hh & hl) & ->).
    depelim hh.
    match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
    destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & hf).
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H). rw head_mkApps in e'. discriminate e'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      match goal with hu : unfold_fix mfix' idx = Some _ |- _ => rw ef in hu; noconf hu end.
      apply ueq_mkApps; [exact hf|]. apply All2_app; [exact hl|constructor; [exact ht2|constructor]].
    + exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      pose proof (ueq_isConstruct_app ht2 e2) as hc.
      unfold isConstruct_app in hc. destruct (decompose_app u') as [hd tl] eqn:eda; cbn in hc.
      destruct hd; try discriminate hc. pose proof (decompose_app_inv eda). subst u'.
      eapply deep_whred1_tConstruct; eassumption.
    + exfalso. eapply deep_whred1_tFix_short; [exact ef| |eassumption]. rw -(All2_length hl). lia.
  - (* the argument of a fixpoint *)
    unfold ueq in ht. depelim ht.
    destruct (eq_term_upto_univ_napp_mkApps_l_inv _ _ _ _ _ _ _ _ ht1) as (h0 & l0 & (hh & hl) & ->).
    depelim hh.
    match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
    destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & hf).
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H). rw head_mkApps in e'. discriminate e'.
    + exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      match goal with hc0 : isConstruct_app u' = true |- _ =>
        pose proof (ueq_isConstruct_app (ueq_sym φ ht2) hc0) as hc end.
      unfold isConstruct_app in hc. destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc.
      destruct hd; try discriminate hc. pose proof (decompose_app_inv eda). subst a.
      eapply deep_whred1_tConstruct; eassumption.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl]. noconf hhd. subst.
      constructor; [exact ht1|exact (IHh _ _ _ hΓ ht2 ltac:(eassumption))].
    + exfalso. eapply deep_whred1_tFix_short; [exact ef| |eassumption]. rw -(All2_length hl). lia.
  - (* the head of an application *)
    unfold ueq in ht. depelim ht. pose proof (ht1' := ueq_napp_any φ 1 0 ht1). depelim h'.
    + exfalso. depelim ht1'. eapply deep_whred1_tLambda; exact h.
    + exfalso. pose proof (hs := ueq_sym φ ht1'). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
      destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & _).
      eapply deep_whred1_tFix_short; [exact ef| |exact h]. rw -(All2_length hl). lia.
    + exfalso. pose proof (hs := ueq_sym φ ht1'). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
      destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & _).
      eapply deep_whred1_tFix_short; [exact ef| |exact h]. rw -(All2_length hl). lia.
    + constructor; [exact (ueq_napp φ 1 (IHh _ _ _ hΓ ht1' ltac:(eassumption)))|exact ht2].
  - (* the scrutinee of a match *)
    unfold ueq in ht. depelim ht. depelim h'.
    + exfalso. pose proof (hs := ueq_sym φ ht). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. eapply deep_whred1_tConstruct; exact h.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. pose proof (hs := ueq_sym φ ht). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. eapply deep_whred1_tCoFix; exact h.
    + constructor; [assumption|exact (IHh _ _ _ hΓ ht ltac:(eassumption))|assumption].
  - (* the argument of a projection *)
    unfold ueq in ht. depelim ht. depelim h'.
    + exfalso. pose proof (hs := ueq_sym φ ht). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. eapply deep_whred1_tCoFix; exact h.
    + exfalso. pose proof (hs := ueq_sym φ ht). unfold ueq in hs.
      destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & hl) & ->).
      depelim hh. eapply deep_whred1_tConstruct; exact h.
    + constructor. exact (IHh _ _ _ hΓ ht ltac:(eassumption)).
Qed.

End Steps.

(** * Reductions along certified paths

    A step of one side cannot be mirrored on the other: steps carry typing
    premises, and typing does not transfer along [ueq]. Reductions are
    therefore compared along paths whose steps are certified: the term that
    steps has no weak-head normal form equal to it up to universes. The
    certificates come from the derivations, and determinism of the reduct
    then follows from [udet_step] alone. *)

Section Paths.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Local Abbreviation φ := (global_ext_constraints Σ).

(** A term that steps has no weak-head normal form up to universes. *)
Definition ustep (Γ : context) (t : term) : Type :=
  forall Γ' t', uctx φ Γ Γ' -> ueq φ t t' -> whnf Σ Γ' t' -> False.

(** A weak-head normal form: nothing equal to it up to universes steps. *)
Definition unostep (Γ : context) (u : term) : Type :=
  forall Γ' u' w, uctx φ Γ Γ' -> ueq φ u u' -> whred1 Σ Γ' u' w -> False.

Inductive good_path (Γ : context) : term -> term -> Type :=
| gp_refl t : good_path Γ t t
| gp_step t z u : whred1 Σ Γ t z -> ustep Γ t -> good_path Γ z u -> good_path Γ t u.

Lemma gp_whred {Γ t u} : good_path Γ t u -> whred Σ Γ t u.
Proof. induction 1; [apply whred_refl|]. eapply dn_red_step; eassumption. Qed.

Lemma gp_trans {Γ t u v} : good_path Γ t u -> good_path Γ u v -> good_path Γ t v.
Proof. induction 1; intro h; [exact h|]. econstructor; eauto. Qed.

Lemma unostep_self {Γ u w} : unostep Γ u -> whred1 Σ Γ u w -> False.
Proof. intros h st. exact (h Γ u w (uctx_refl φ Γ) (ueq_refl φ u) st). Qed.

Lemma whred_nostep {Γ u x} : (forall w, whred1 Σ Γ u w -> False) -> whred Σ Γ u x -> x = u.
Proof. intros hn r. unfold whred in r. depelim r; [reflexivity|]. exfalso. exact (hn _ r1). Qed.

(** A suffix of a certified path, by determinism of steps. *)
Lemma gp_suffix {Γ t u x} : good_path Γ t u -> whred Σ Γ t x ->
  (forall w, whred1 Σ Γ u w -> False) -> good_path Γ x u.
Proof.
  intro h. revert x. induction h as [t|t z u st hs h IH]; intros x r hn.
  - rw (whred_nostep hn r). constructor.
  - unfold whred in r. depelim r; [econstructor; eassumption|].
    pose proof (deep_whred1_det st r1) as ->. exact (IH _ r2 hn).
Qed.

(** Determinism of reductions up to universes, along a certified path. *)
Lemma ured_good {Γ Γ' x u x' v} : good_path Γ x u -> unostep Γ u -> uctx φ Γ Γ' ->
  ueq φ x x' -> whred Σ Γ' x' v -> whnf Σ Γ' v -> ueq φ u v.
Proof.
  intros h. revert x' v. induction h as [t|t z u st hs h IH]; intros x' v hn hΓ ht r hv.
  - unfold whred in r. depelim r; [exact ht|]. exfalso. exact (hn _ _ _ hΓ ht r1).
  - unfold whred in r. depelim r.
    + exfalso. exact (hs _ _ hΓ ht hv).
    + exact (IH _ _ hn hΓ (udet_step _ st Γ' _ _ hΓ ht r1) r2 hv).
Qed.

(** Types related up to universes and reduction. The left side is reached
    from a term [X] along a certified path, or reduces to it; [X] is equal up
    to universes to [X'], and the right side and [X'] are related by
    reduction in either direction. *)
Definition uzig (Γ Γ' : context) (A A' : term) : Type :=
  ∑ X X', (good_path Γ X A + whred Σ Γ A X) × ueq φ X X' ×
    (whred Σ Γ' A' X' + whred Σ Γ' X' A').

Lemma uzig_of_ueq {Γ Γ' A A'} : ueq φ A A' -> uzig Γ Γ' A A'.
Proof. intro h. exists A, A'. split; [left; constructor|split; [exact h|left; apply whred_refl]]. Qed.

Lemma uzig_red_l {Γ Γ' A A' A1} : uzig Γ Γ' A A' -> good_path Γ A A1 ->
  (forall w, whred1 Σ Γ A1 w -> False) -> uzig Γ Γ' A1 A'.
Proof.
  intros (X & X' & hl & hx & hr) hp hn. exists X, X'. split; [|split; [exact hx|exact hr]].
  left. destruct hl as [g|r].
  - exact (gp_trans g hp).
  - exact (gp_suffix hp r hn).
Qed.

Lemma uzig_red_r {Γ Γ' A A' A1'} : uzig Γ Γ' A A' -> whred Σ Γ' A' A1' -> uzig Γ Γ' A A1'.
Proof.
  intros (X & X' & hl & hx & hr) r. exists X, X'. split; [exact hl|split; [exact hx|]].
  destruct hr as [r'|r'].
  - destruct (whred_prefix r r') as [h|h]; [left; exact h|right; exact h].
  - right. exact (whred_trans r' r).
Qed.

(** Using the relation: the weak-head normal forms reached on the two sides
    are equal up to universes. *)
Lemma uzig_use {Γ Γ' A A' A1 B1} : uzig Γ Γ' A A' -> good_path Γ A A1 -> unostep Γ A1 ->
  uctx φ Γ Γ' -> whred Σ Γ' A' B1 -> whnf Σ Γ' B1 -> ueq φ A1 B1.
Proof.
  intros (X & X' & hl & hx & hr) hp hn hΓ rB wB.
  assert (hpx : good_path Γ X A1).
  { destruct hl as [g|r]; [exact (gp_trans g hp)|exact (gp_suffix hp r (fun w => unostep_self hn))]. }
  assert (rx : whred Σ Γ' X' B1).
  { destruct hr as [r|r].
    - destruct (whred_prefix r rB) as [h|h]; [exact h|].
      rw (whred_nostep (fun w => deep_whnf_nostep_det wB) h). apply whred_refl.
    - exact (whred_trans r rB). }
  exact (ured_good hpx hn hΓ hx rx wB).
Qed.

End Paths.

(** * The recursive inductive of universe-equivalent fixpoints *)

Section FixRelevance.
Context {cf : checker_flags} (φ : UnivConstraintSet.t).

Lemma uctx_decompose_prod_assum {Γ Γ' T T'} : uctx φ Γ Γ' -> ueq φ T T' ->
  uctx φ (decompose_prod_assum Γ T).1 (decompose_prod_assum Γ' T').1.
Proof.
  induction T in Γ, Γ', T' |- *; intros hΓ h; unfold ueq in h; depelim h; cbn; try exact hΓ.
  - apply IHT2; [|exact h2]. constructor; [|exact hΓ]. exact (e, (tt, h1)).
  - apply IHT3; [|exact h3]. constructor; [|exact hΓ]. exact (e, (h1, h2)).
Qed.

Lemma uctx_smash {Γ Γ' Δ Δ'} : uctx φ Γ Γ' -> uctx φ Δ Δ' ->
  uctx φ (smash_context Γ Δ) (smash_context Γ' Δ').
Proof.
  intros hΓ hΔ. revert Γ Γ' hΓ.
  induction hΔ as [|[na [b|] T] [na' [b'|] T'] Δ Δ' (hn & hb & hT) hΔ IH]; intros Γ Γ' hΓ;
    cbn in *; try contradiction; [exact hΓ| |].
  - apply IH. apply uctx_subst_context; [constructor; [exact hb|constructor]|exact hΓ].
  - apply IH. unfold uctx. apply All2_app; [exact hΓ|]. constructor; [|constructor]. exact (hn, (tt, hT)).
Qed.

Lemma ueq_head_ind {t t'} : ueq φ t t' ->
  option_map fst (destInd (decompose_app t).1) = option_map fst (destInd (decompose_app t').1).
Proof.
  intro h. destruct (decompose_app t) as [hd l] eqn:e.
  pose proof (decompose_app_notApp _ _ _ e) as ha. pose proof (decompose_app_inv e) as ->.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ h) as (hd' & l' & (hh & _) & ->).
  assert (ha' : ~~ isApp hd') by (destruct hd; try discriminate ha; depelim hh; reflexivity).
  rw decompose_app_mkApps //. cbn.
  destruct hd; depelim hh; reflexivity.
Qed.

Lemma fix_recursive_inductive_ueq {mfix mfix'} idx : umfix φ mfix mfix' ->
  fix_recursive_inductive mfix idx = fix_recursive_inductive mfix' idx.
Proof.
  intro h. unfold fix_recursive_inductive.
  destruct (nth_error mfix idx) as [d|] eqn:ed.
  2:{ assert (nth_error mfix' idx = None) as -> by (apply nth_error_None; rw -(All2_length h);
        now apply nth_error_None). reflexivity. }
  destruct (umfix_nth φ h ed) as (d' & -> & hty & _ & er & _).
  pose proof (uctx_decompose_prod_assum (uctx_refl φ []) hty) as hc.
  destruct (decompose_prod_assum [] (dtype d)) as [ctx ty], (decompose_prod_assum [] (dtype d')) as [ctx' ty'].
  cbn in hc. rw -er.
  pose proof (uctx_smash (uctx_refl φ []) hc) as hs. unfold uctx in hs. apply All2_rev in hs.
  destruct (nth_error (List.rev (smash_context [] ctx)) (rarg d)) as [a|] eqn:ea.
  - destruct (All2_nth_error_Some _ _ hs ea) as (a' & -> & (_ & _ & hT)).
    exact (ueq_head_ind hT).
  - assert (nth_error (List.rev (smash_context [] ctx')) (rarg d) = None) as ->; [|reflexivity].
    apply nth_error_None. rw -(All2_length hs). now apply nth_error_None.
Qed.

End FixRelevance.

(** * Shapes of weak-head normal applications *)

Section AppShapes.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma app_mkApps_inv {f a h l} : tApp f a = mkApps h l -> ~~ isApp h ->
  ∑ l0, (l = l0 ++ [a]) × (f = mkApps h l0).
Proof.
  intros e hh. destruct l as [|x l _] using rev_ind.
  - cbn in e. subst h. discriminate hh.
  - rw mkApps_app in e. cbn in e. noconf e. now exists l.
Qed.

(** The head of a weak-head normal application is weak-head normal. *)
Lemma whnf_app_head {Γ f a} : whnf Σ Γ (tApp f a) -> whnf Σ Γ f.
Proof.
  intro hw. unfold whnf in hw. depelim hw.
  - depelim hw.
    + now apply dn_whnf_ne.
    + destruct (app_mkApps_inv H eq_refl) as (l0 & -> & ->).
      apply dn_whnf_ne. now apply dn_whne_fix_undef.
    + destruct (app_mkApps_inv H eq_refl) as (l0 & -> & ->).
      apply dn_whnf_ne. eapply dn_whne_fix_short; [eassumption|].
      apply nth_error_None. apply nth_error_None in e0. rw length_app in e0. cbn in e0. lia.
    + destruct (app_mkApps_inv H eq_refl) as (l0 & -> & ->). apply dn_whnf_ne.
      destruct (nth_error l0 narg) as [a1|] eqn:ea.
      * rw nth_error_app_lt in e0; [exact (nth_error_Some_length ea)|]. rw ea in e0. noconf e0.
        eapply dn_whne_fix_stuck; eassumption.
      * eapply dn_whne_fix_short; eassumption.
    + destruct (app_mkApps_inv H eq_refl) as (l0 & -> & ->). apply dn_whnf_ne.
      destruct (nth_error l0 narg) as [a1|] eqn:ea.
      * eapply dn_whne_fix_irrel; eassumption.
      * eapply dn_whne_fix_short; eassumption.
  - destruct (app_mkApps_inv H eq_refl) as (l0 & -> & ->). apply dn_whnf_ind.
  - destruct (app_mkApps_inv H eq_refl) as (l0 & -> & ->). apply dn_whnf_construct.
  - destruct (app_mkApps_inv H eq_refl) as (l0 & -> & ->). apply dn_whnf_cofix.
Qed.

End AppShapes.

(** * Facts on weak-head normal shapes up to universes *)

Section Shapes.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Local Abbreviation φ := (global_ext_constraints Σ).

Lemma normal_instance_eqb_of_cmp {u u'} : cmp_universe_instance (eq_universe φ) u u' ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true.
Proof.
  induction 1 as [|a a' u u' ha hu IH]; cbn; [reflexivity|].
  rw IH andb_true_r. now apply normal_universe_eqb_spec.
Qed.

Lemma normal_sort_eqb_of_ueq {s s'} : ueq φ (tSort s) (tSort s') -> normal_sort_eqb Σ s s' = true.
Proof. intro h. unfold ueq in h. depelim h. now apply normal_sort_eqb_spec. Qed.

Lemma unostep_sort {Γ s} : unostep (Σ := Σ) Γ (tSort s).
Proof. intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu. exact (deep_whred1_tSort st). Qed.

Lemma unostep_prod {Γ na A B} : unostep (Σ := Σ) Γ (tProd na A B).
Proof. intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu. exact (deep_whred1_tProd st). Qed.

Lemma unostep_ind {Γ i u args} : unostep (Σ := Σ) Γ (mkApps (tInd i u) args).
Proof.
  intros Γ' u' w hΓ hu st. unfold ueq in hu.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hu) as (h0 & l0 & (hh & _) & ->).
  depelim hh. exact (deep_whred1_tInd st).
Qed.

(** Related types, the left one weak-head normal. *)
Lemma uzig_whnf_l {Γ Γ' A A' B} : uzig (Σ := Σ) Γ Γ' A A' -> unostep (Σ := Σ) Γ A ->
  uctx φ Γ Γ' -> whred Σ Γ' A' B -> whnf Σ Γ' B -> ueq φ A B.
Proof. intros h hn hΓ r w. exact (uzig_use h (gp_refl _ _) hn hΓ r w). Qed.

Lemma uzig_sorts {Γ Γ' s s'} : uzig (Σ := Σ) Γ Γ' (tSort s) (tSort s') -> uctx φ Γ Γ' ->
  normal_sort_eqb Σ s s' = true.
Proof.
  intros h hΓ. apply normal_sort_eqb_of_ueq.
  exact (uzig_whnf_l h unostep_sort hΓ whred_refl (dn_whnf_sort _ _ _)).
Qed.

End Shapes.

(** * Determinism of normalization up to universes *)

Section UDet.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Local Abbreviation φ := (global_ext_constraints Σ).
Local Abbreviation ue := (ueq φ).

(** Two terms with different heads are not equal. *)
Local Ltac ubad_head :=
  exfalso;
  match goal with
  | H : _ = mkApps _ _ |- _ =>
      let eh := fresh "eh" in pose proof (f_equal head H) as eh;
      rw ?head_tapp ?head_mkApps in eh; cbn in eh; discriminate eh
  | H : mkApps _ _ = _ |- _ =>
      let eh := fresh "eh" in pose proof (f_equal head H) as eh;
      rw ?head_tapp ?head_mkApps in eh; cbn in eh; discriminate eh
  end.

Definition udet_prop (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => ustep (Σ := Σ) Γ t
  | nj_whne Γ t | nj_whnf Γ t => unostep (Σ := Σ) Γ t
  | nj_red Γ t u => good_path (Σ := Σ) Γ t u
  | nj_red_type Γ A A' s => good_path (Σ := Σ) Γ A A' × unostep (Σ := Σ) Γ A'
  | nj_red_term Γ t t' A s => good_path (Σ := Σ) Γ t t' × unostep (Σ := Σ) Γ t'
  | nj_type Γ A nA s => forall Γ' A' nA' s', uctx φ Γ Γ' -> uzig (Σ := Σ) Γ Γ' A A' ->
      normal_derivation Σ (nj_type Γ' A' nA' s') ->
      (normal_form_eqb Σ nA nA' = true) × (normal_sort_eqb Σ s s' = true)
  | nj_type_whnf Γ A nA s => forall Γ' A' nA' s', uctx φ Γ Γ' -> ue A A' ->
      normal_derivation Σ (nj_type_whnf Γ' A' nA' s') ->
      (normal_form_eqb Σ nA nA' = true) × (normal_sort_eqb Σ s s' = true)
  | nj_normal Γ t n A nA s =>
      (forall Γ' t' n' A' nA' s', uctx φ Γ Γ' -> ue t t' -> uzig (Σ := Σ) Γ Γ' A A' ->
        normal_derivation Σ (nj_normal Γ' t' n' A' nA' s') ->
        (normal_form_eqb Σ n n' = true) × (normal_form_eqb Σ nA nA' = true) ×
        (normal_sort_eqb Σ s s' = true)) ×
      (forall Γ' A' nA' s', uctx φ Γ Γ' -> uzig (Σ := Σ) Γ Γ' A A' ->
        normal_derivation Σ (nj_type Γ' A' nA' s') ->
        (normal_form_eqb Σ nA nA' = true) × (normal_sort_eqb Σ s s' = true))
  | nj_normal_whnf Γ t n A nA s =>
      (forall Γ' t' n' A' nA' s', uctx φ Γ Γ' -> ue t t' -> ue A A' ->
        normal_derivation Σ (nj_normal_whnf Γ' t' n' A' nA' s') ->
        (normal_form_eqb Σ n n' = true) × (normal_form_eqb Σ nA nA' = true) ×
        (normal_sort_eqb Σ s s' = true)) ×
      (forall Γ' A' nA' s', uctx φ Γ Γ' -> ue A A' ->
        normal_derivation Σ (nj_type_whnf Γ' A' nA' s') ->
        (normal_form_eqb Σ nA nA' = true) × (normal_sort_eqb Σ s s' = true))
  | nj_neutral Γ t n A s => forall Γ' t' n' A' s', uctx φ Γ Γ' -> ue t t' ->
      normal_derivation Σ (nj_neutral Γ' t' n' A' s') ->
      (normal_form_eqb Σ n n' = true) × uzig (Σ := Σ) Γ Γ' A A'
  | nj_spine Γ T args ns T' => (args = [] -> good_path (Σ := Σ) Γ T T') ×
      (forall Γ' T2 args' ns' T'', uctx φ Γ Γ' -> ue T T2 ->
      All2 ue args args' -> normal_derivation Σ (nj_spine Γ' T2 args' ns' T'') ->
      (normal_form_eqb Σ ns ns' = true) × uzig (Σ := Σ) Γ Γ' T' T'')
  | nj_context Γ Δ n => forall Γ' Δ' n', uctx φ Γ Γ' -> uctx φ Δ Δ' ->
      normal_derivation Σ (nj_context Γ' Δ' n') -> normal_form_eqb Σ n n' = true
  | nj_branches Γ ci mdecl idecl p k ctors brs n => forall Γ' p' brs' n', uctx φ Γ Γ' ->
      upred φ p p' -> eq_branches ue brs brs' ->
      normal_derivation Σ (nj_branches Γ' ci mdecl idecl p' k ctors brs' n') ->
      normal_form_eqb Σ n n' = true
  | nj_mfix Γ Ξ defs n => forall Γ' Ξ' defs' n', uctx φ Γ Γ' -> uctx φ Ξ Ξ' ->
      umfix φ defs defs' -> normal_derivation Σ (nj_mfix Γ' Ξ' defs' n') ->
      normal_form_eqb Σ n n' = true
  end.

(** ** The rules, one lemma each *)

Lemma udet_type_sort {Γ s S} : normal_sort_eqb Σ S (Sort.super s) = true ->
  forall Γ' A' nA' s', uctx φ Γ Γ' -> ue (tSort s) A' ->
  normal_derivation Σ (nj_type_whnf Γ' A' nA' s') ->
  (normal_form_eqb Σ (nfSort s) nA' = true) × (normal_sort_eqb Σ S s' = true).
Proof.
  intros e Γ' A' nA' s' hΓ hA hA'. unfold ueq in hA. depelim hA.
  depelim hA'; try solve [solve_discr|ubad_head].
  - split; [cbn; now apply normal_sort_eqb_spec|].
    eapply normal_sort_eqb_trans; [exact e|].
    eapply normal_sort_eqb_trans; [|apply normal_sort_eqb_sym; exact e0].
    apply normal_sort_eqb_super. now apply normal_sort_eqb_spec.
  - exfalso. pose proof (deep_whne_not_whnf_former hA'1) as zf. discriminate zf.
Qed.

Lemma udet_type_prod {Γ na A B s1 s2 S nA nB} :
  normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true ->
  udet_prop (nj_type Γ A nA s1) -> udet_prop (nj_type (Γ ,, vass na A) B nB s2) ->
  forall Γ' A' nA' s', uctx φ Γ Γ' -> ue (tProd na A B) A' ->
  normal_derivation Σ (nj_type_whnf Γ' A' nA' s') ->
  (normal_form_eqb Σ (nfProd na.(binder_relevance) nA nB) nA' = true) × (normal_sort_eqb Σ S s' = true).
Proof.
  intros e IHA IHB Γ' A' nA' s' hΓ hA hA'. cbn [udet_prop] in IHA, IHB.
  unfold ueq in hA. depelim hA.
  depelim hA'; try solve [solve_discr|ubad_head].
  - destruct (IHA _ _ _ _ hΓ (uzig_of_ueq hA1) hA'1) as [eA sA].
    assert (hΓ1 : uctx φ (Γ ,, vass na A) (Γ' ,, vass na' a')) by (constructor; [exact (e0, (tt, hA1))|exact hΓ]).
    destruct (IHB _ _ _ _ hΓ1 (uzig_of_ueq hA2) hA'2) as [eB sB].
    split.
    + cbn. rw e0 eqb_refl eA eB. reflexivity.
    + eapply normal_sort_eqb_trans; [exact e|].
      eapply normal_sort_eqb_trans; [|apply normal_sort_eqb_sym; eassumption].
      exact (normal_sort_eqb_sort_of_product sA sB).
  - exfalso. pose proof (deep_whne_not_whnf_former hA'1) as zf. discriminate zf.
Qed.

(** A neutral is not a weak-head normal former, up to universes. *)
Lemma whne_ueq_former {Γ A A'} : whne Σ Γ A -> ue A A' ->
  PCUICWeakHead.whnf_former (head A') = true -> False.
Proof.
  intros hne h hf. pose proof (deep_whne_not_whnf_former hne) as e.
  pose proof (hs := ueq_sym φ h). unfold ueq in hs.
  destruct (decompose_app A') as [hd l] eqn:ed.
  pose proof (decompose_app_notApp _ _ _ ed) as ha. pose proof (decompose_app_inv ed) as ->.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & _) & ->).
  rw head_mkApps in e. rw head_mkApps in hf.
  destruct hd; try discriminate ha; depelim hh; cbn in *; congruence.
Qed.

Lemma udet_type_ind {Γ i u args mdecl idecl s S ns} :
  declared_inductive Σ i mdecl idecl -> normal_sort_eqb Σ S s = true ->
  udet_prop (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s)) ->
  forall Γ' A' nA' s', uctx φ Γ Γ' -> ue (mkApps (tInd i u) args) A' ->
  normal_derivation Σ (nj_type_whnf Γ' A' nA' s') ->
  (normal_form_eqb Σ (nfInd i (normal_instance u) ns) nA' = true) × (normal_sort_eqb Σ S s' = true).
Proof.
  intros hd e IH Γ' A' nA' s' hΓ hA hA'. cbn [udet_prop] in IH.
  unfold ueq in hA.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hA) as (h0 & l0 & (hh & hl) & ->).
  depelim hh. cbn in c.
  depelim hA'; try solve [solve_discr|ubad_head].
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [zeh <-]. noconf zeh.
    destruct (declared_inductive_uniq hd d) as [<- <-].
    destruct (IH.2 _ _ _ _ _ hΓ (ueq_subst_instance φ _ c) hl hA') as [ens hz].
    pose proof (uzig_sorts hz hΓ) as es.
    split.
    + cbn. rw eqb_refl (normal_instance_eqb_of_cmp c) ens. reflexivity.
    + eapply normal_sort_eqb_trans; [exact e|].
      eapply normal_sort_eqb_trans; [exact es|]. now apply normal_sort_eqb_sym.
  - exfalso. apply (whne_ueq_former hA'1 (ueq_refl φ _)). now rw head_mkApps.
Qed.

Lemma udet_type_neutral {Γ A nA s s' S} :
  whne Σ Γ A -> normal_sort_eqb Σ s s' = true ->
  udet_prop (nj_neutral Γ A nA (tSort s') S) ->
  forall Γ' A' nA' s0, uctx φ Γ Γ' -> ue A A' ->
  normal_derivation Σ (nj_type_whnf Γ' A' nA' s0) ->
  (normal_form_eqb Σ nA nA' = true) × (normal_sort_eqb Σ s s0 = true).
Proof.
  intros hne e IH Γ' A' nA' s0 hΓ hA hA'. cbn [udet_prop] in IH.
  depelim hA'.
  - exfalso. exact (whne_ueq_former hne hA eq_refl).
  - exfalso. exact (whne_ueq_former hne hA eq_refl).
  - exfalso. apply (whne_ueq_former hne hA). now rw head_mkApps.
  - destruct (IH _ _ _ _ _ hΓ hA hA'2) as [en hz].
    pose proof (uzig_sorts hz hΓ) as es. split; [exact en|].
    eapply normal_sort_eqb_trans; [exact e|].
    eapply normal_sort_eqb_trans; [exact es|]. now apply normal_sort_eqb_sym.
Qed.

Lemma udet_normal_irrel {Γ t A nA} :
  udet_prop (nj_type Γ A nA sProp) -> udet_prop (nj_normal Γ t (nfProof nA) A nA sProp).
Proof.
  intro IH. cbn [udet_prop] in *. split; [|exact IH].
  intros Γ' t' n' A' nA' s' hΓ ht hz h'.
  pose proof (hb := deep_normal_boundary _ _ _ _ _ _ _ h').
  destruct (IH _ _ _ _ hΓ hz hb) as [e es].
  pose proof (normal_sort_eqb_prop_l es) as ->.
  unfold deep_normal in h'. depelim h'; [|discriminate].
  split; [exact e|split; [exact e|exact es]].
Qed.

Lemma udet_normal_red {Γ t A t' A' s n nA} :
  udet_prop (nj_red_type Γ A A' s) -> udet_prop (nj_red_term Γ t t' A' s) ->
  udet_prop (nj_normal_whnf Γ t' n A' nA s) -> Sort.is_prop s = false ->
  udet_prop (nj_normal Γ t n A nA s).
Proof.
  intros [gA nA1] [gt nt] [IHa IHb] p. cbn [udet_prop] in *.
  assert (hty : forall Γ' B nB s0, uctx φ Γ Γ' -> uzig (Σ := Σ) Γ Γ' A B ->
    normal_derivation Σ (nj_type Γ' B nB s0) ->
    (normal_form_eqb Σ nA nB = true) × (normal_sort_eqb Σ s s0 = true)).
  { intros Γ' B nB s0 hΓ hz hB. depelim hB.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => depelim H end.
    match goal with r : normal_derivation _ (nj_red _ _ _), w : normal_derivation _ (nj_whnf _ _),
      ht : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
      exact (IHb _ _ _ _ hΓ (uzig_use hz gA nA1 hΓ r w) ht) end. }
  split; [|exact hty].
  intros Γ' t2 n2 B nB s0 hΓ ht hz h'.
  pose proof (hb := deep_normal_boundary _ _ _ _ _ _ _ h').
  destruct (hty _ _ _ _ hΓ hz hb) as [_ es].
  unfold deep_normal in h'. depelim h'.
  - exfalso. pose proof (normal_sort_eqb_prop_r es) as ->. discriminate p.
  - match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => depelim H end.
    match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => depelim H end.
    match goal with rA : normal_derivation _ (nj_red _ B _), wA : normal_derivation _ (nj_whnf _ _),
      rt : normal_derivation _ (nj_red _ t2 _), wt : normal_derivation _ (nj_whnf _ ?x),
      hw : normal_derivation _ (nj_normal_whnf _ ?x _ _ _ _) |- _ =>
      exact (IHa _ _ _ _ _ _ hΓ (ured_good gt nt hΓ ht rt wt) (uzig_use hz gA nA1 hΓ rA wA) hw) end.
Qed.

(** A neutral right-hand derivation for a left term that is a former. *)
Local Ltac neutral_former :=
  exfalso;
  match goal with H : normal_derivation _ (nj_neutral _ ?x _ _ _) |- _ =>
    let zf := fresh "zf" in
    pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as zf;
    cbn in zf; rw ?head_mkApps in zf; discriminate zf
  end.

Lemma udet_normal_sort {Γ s S U} :
  udet_prop (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  udet_prop (nj_normal_whnf Γ (tSort s) (nfSort s) (tSort S) (nfSort S) U).
Proof.
  intro IH. cbn [udet_prop] in *. split; [|exact IH].
  intros Γ' t' n' A' nA' s' hΓ ht hA h'.
  pose proof (hA0 := hA). unfold ueq in ht, hA. depelim ht. depelim hA.
  depelim h'; try solve [solve_discr|ubad_head|neutral_former].
  destruct (IH _ _ _ _ hΓ hA0 ltac:(eassumption)) as [_ eU].
  split; [cbn; now apply normal_sort_eqb_spec|split; [cbn; now apply normal_sort_eqb_spec|exact eU]].
Qed.

Lemma udet_normal_prod {Γ na A B s1 s2 S U nA nB} :
  udet_prop (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  udet_prop (nj_type Γ A nA s1) -> udet_prop (nj_type (Γ ,, vass na A) B nB s2) ->
  udet_prop (nj_normal_whnf Γ (tProd na A B) (nfProd na.(binder_relevance) nA nB) (tSort S) (nfSort S) U).
Proof.
  intros IH IHA IHB. cbn [udet_prop] in *. split; [|exact IH].
  intros Γ' t' n' A' nA' s' hΓ ht hA h'.
  pose proof (hA0 := hA). unfold ueq in ht, hA. depelim ht. depelim hA.
  depelim h'; try solve [solve_discr|ubad_head|neutral_former].
  destruct (IH _ _ _ _ hΓ hA0 ltac:(eassumption)) as [_ eU].
  destruct (IHA _ _ _ _ hΓ (uzig_of_ueq ht1) ltac:(eassumption)) as [eA _].
  assert (hΓ1 : uctx φ (Γ ,, vass na A) (Γ' ,, vass na' a')) by (constructor; [exact (e, (tt, ht1))|exact hΓ]).
  destruct (IHB _ _ _ _ hΓ1 (uzig_of_ueq ht2) ltac:(eassumption)) as [eB _].
  split; [|split; [cbn; now apply normal_sort_eqb_spec|exact eU]].
  cbn. rw e eqb_refl eA eB. reflexivity.
Qed.

Lemma udet_normal_ind {Γ i u args mdecl idecl s S U ns} :
  declared_inductive Σ i mdecl idecl ->
  udet_prop (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  udet_prop (nj_spine Γ (idecl.(ind_type)@[u]) args ns (tSort s)) ->
  udet_prop (nj_normal_whnf Γ (mkApps (tInd i u) args) (nfInd i (normal_instance u) ns) (tSort S) (nfSort S) U).
Proof.
  intros hd IH IHs. cbn [udet_prop] in *. split; [|exact IH].
  intros Γ' t' n' A' nA' s' hΓ ht hA h'.
  pose proof (hA0 := hA). unfold ueq in ht, hA. depelim hA.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
  depelim hh. match goal with hc : cmp_global_instance _ _ _ _ _ _ _ |- _ => cbn in hc; rename hc into hcu end.
  depelim h'; try solve [solve_discr|ubad_head|neutral_former].
  destruct (mkApps_eq_inj H eq_refl eq_refl) as [zeh <-]. noconf zeh.
  destruct (declared_inductive_uniq hd d) as [<- <-].
  destruct (IH _ _ _ _ hΓ hA0 ltac:(eassumption)) as [_ eU].
  destruct (IHs.2 _ _ _ _ _ hΓ (ueq_subst_instance φ _ hcu) hl ltac:(eassumption)) as [ens _].
  split; [|split; [cbn; now apply normal_sort_eqb_spec|exact eU]].
  cbn. rw eqb_refl (normal_instance_eqb_of_cmp hcu) ens. reflexivity.
Qed.

Lemma udet_normal_fun {Γ na f A B s1 s2 S nA nB nf} :
  normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true ->
  udet_prop (nj_type Γ A nA s1) -> udet_prop (nj_type (Γ ,, vass na A) B nB s2) ->
  udet_prop (nj_normal (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) nf B nB s2) ->
  udet_prop (nj_normal_whnf Γ f (nfLambda na.(binder_relevance) nA nB nf) (tProd na A B)
    (nfProd na.(binder_relevance) nA nB) S).
Proof.
  intros e IHA IHB IHf. cbn [udet_prop] in *.
  assert (hty : forall Γ' A' nA' s', uctx φ Γ Γ' -> ue (tProd na A B) A' ->
    normal_derivation Σ (nj_type_whnf Γ' A' nA' s') ->
    (normal_form_eqb Σ (nfProd na.(binder_relevance) nA nB) nA' = true) × (normal_sort_eqb Σ S s' = true)).
  { intros Γ' A' nA' s' hΓ hA hA'. unfold ueq in hA. depelim hA.
    depelim hA'; try solve [solve_discr|ubad_head].
    - destruct (IHA _ _ _ _ hΓ (uzig_of_ueq hA1) ltac:(eassumption)) as [eA sA].
      match goal with H : normal_derivation _ (nj_type (Γ' ,, vass ?n ?a) _ _ _) |- _ =>
        assert (hΓ1 : uctx φ (Γ ,, vass na A) (Γ' ,, vass n a))
          by (constructor; [split; [assumption|split; [exact tt|assumption]]|exact hΓ]) end.
      destruct (IHB _ _ _ _ hΓ1 (uzig_of_ueq hA2) ltac:(eassumption)) as [eB sB].
      split.
      + cbn. match goal with he : eq_binder_annot na _ |- _ => rw he end. rw eqb_refl eA eB. reflexivity.
      + eapply normal_sort_eqb_trans; [exact e|].
        eapply normal_sort_eqb_trans; [|apply normal_sort_eqb_sym; eassumption].
        exact (normal_sort_eqb_sort_of_product sA sB).
    - exfalso. match goal with H : normal_derivation _ (nj_whne _ (tProd _ _ _)) |- _ =>
        pose proof (deep_whne_not_whnf_former H) as zf; discriminate zf end. }
  split; [|exact hty].
  intros Γ' t' n' A' nA' s' hΓ ht hA h'.
  pose proof (hA0 := hA). unfold ueq in hA. depelim hA.
  depelim h'; try solve [solve_discr|ubad_head].
  - destruct (IHA _ _ _ _ hΓ (uzig_of_ueq hA1) ltac:(eassumption)) as [eA sA].
    match goal with H : normal_derivation _ (nj_type (Γ' ,, vass ?n ?a) _ _ _) |- _ =>
      assert (hΓ1 : uctx φ (Γ ,, vass na A) (Γ' ,, vass n a))
        by (constructor; [split; [assumption|split; [exact tt|assumption]]|exact hΓ]) end.
    destruct (IHB _ _ _ _ hΓ1 (uzig_of_ueq hA2) ltac:(eassumption)) as [eB sB].
    assert (hb : ue (tApp (lift0 1 f) (tRel 0)) (tApp (lift0 1 t') (tRel 0))).
    { constructor; [exact (ueq_napp φ 1 (ueq_lift φ 1 0 ht))|constructor]. }
    destruct (IHf.1 _ _ _ _ _ _ hΓ1 hb (uzig_of_ueq hA2) ltac:(eassumption)) as [ef _].
    split; [|split].
    + cbn. match goal with he : eq_binder_annot na _ |- _ => rw he end. rw eqb_refl eA eB ef. reflexivity.
    + cbn. match goal with he : eq_binder_annot na _ |- _ => rw he end. rw eqb_refl eA eB. reflexivity.
    + eapply normal_sort_eqb_trans; [exact e|].
      eapply normal_sort_eqb_trans; [|apply normal_sort_eqb_sym; eassumption].
      exact (normal_sort_eqb_sort_of_product sA sB).
  - exfalso. cbn in *. contradiction.
Qed.

Lemma udet_normal_construct {Γ i k u args mdecl idecl cdecl v params T ns nI s} :
  declared_constructor Σ (i, k) mdecl idecl cdecl -> idecl.(ind_projs) = [] ->
  udet_prop (nj_type_whnf Γ (mkApps (tInd i v) params) nI s) ->
  udet_prop (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) u) args ns T) ->
  udet_prop (nj_normal_whnf Γ (mkApps (tConstruct i k u) args) (nfConstruct i k (normal_instance u) ns)
    (mkApps (tInd i v) params) nI s).
Proof.
  intros hd hp IH IHs. cbn [udet_prop] in *. split; [|exact IH].
  intros Γ' t' n' A' nA' s' hΓ ht hA h'.
  unfold ueq in ht.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
  depelim hh. match goal with hc : cmp_global_instance _ _ _ _ _ _ _ |- _ => cbn in hc; rename hc into hcu end.
  pose proof (hA0 := hA). unfold ueq in hA.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hA) as (h1 & l1 & (hh1 & hl1) & ->).
  depelim hh1.
  depelim h'; try solve [solve_discr|ubad_head|neutral_former].
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [zeh <-]. noconf zeh.
    destruct (mkApps_eq_inj H0 eq_refl eq_refl) as [zeh <-]. noconf zeh.
    destruct (declared_constructor_uniq hd d) as [<- [<- <-]].
    destruct (IH _ _ _ _ hΓ hA0 h'1) as [eI es].
    destruct (IHs.2 _ _ _ _ _ hΓ (ueq_type_of_constructor φ mdecl cdecl (i, k) hcu) hl h'2) as [ens _].
    split; [|split; [exact eI|exact es]].
    cbn. rw !eqb_refl (normal_instance_eqb_of_cmp hcu) ens. reflexivity.
  - exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [zeh _]. noconf zeh.
    destruct d as [[di _] [hn _]].
    destruct (declared_inductive_uniq (proj1 hd) di) as [<- <-].
    rw hp in hn. rw nth_error_nil in hn. discriminate hn.
Qed.

Lemma ueq_projections {t t'} ind npars (l : list projection_body) : ue t t' ->
  All2 ue (mapi (fun k _ => tProj (mkProjection ind npars k) t) l)
    (mapi (fun k _ => tProj (mkProjection ind npars k) t') l).
Proof.
  intro h. unfold mapi.
  enough (H : forall n, All2 ue (mapi_rec (fun k _ => tProj (mkProjection ind npars k) t) l n)
    (mapi_rec (fun k _ => tProj (mkProjection ind npars k) t') l n)) by exact (H 0).
  induction l as [|x l IH]; intro n; cbn; constructor; [constructor; exact h|exact (IH _)].
Qed.

Lemma udet_normal_record {Γ t p mdecl idecl cdecl pdecl u args ns nI s} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  udet_prop (nj_type_whnf Γ (mkApps (tInd p.(proj_ind) u) args) nI s) ->
  udet_prop (nj_spine Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u)
    (args ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) t) idecl.(ind_projs))
    ns (mkApps (tInd p.(proj_ind) u) args)) ->
  udet_prop (nj_normal_whnf Γ t (nfConstruct p.(proj_ind) 0 (normal_instance u) ns)
    (mkApps (tInd p.(proj_ind) u) args) nI s).
Proof.
  intros hd IH IHs. cbn [udet_prop] in *. split; [|exact IH].
  intros Γ' t' n' A' nA' s' hΓ ht hA h'.
  pose proof (hA0 := hA). unfold ueq in hA.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hA) as (h1 & l1 & (hh1 & hl1) & ->).
  depelim hh1. match goal with hc : cmp_global_instance _ _ _ _ _ _ _ |- _ => cbn in hc; rename hc into hcu end.
  pose proof hd as [[hdi _] [hn _]].
  assert (hproj : ind_projs idecl <> []) by (intro e0; rw e0 nth_error_nil in hn; discriminate hn).
  depelim h'; try solve [solve_discr|ubad_head].
  - exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [zeh _]. noconf zeh.
    destruct (declared_inductive_uniq hdi (proj1 d)) as [_ <-]. contradiction.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [zeh <-]. noconf zeh.
    match goal with dp : declared_projection _ p0 _ _ _ _ |- _ => rename dp into d0 end.
    rw -H0 in d0 |- *. rw -H0 in h'1, h'2.
    assert (dc0 : declared_constructor Σ (proj_ind p, 0) mdecl0 idecl0 cdecl0) by (rw H0; exact (proj1 d0)).
    destruct (declared_constructor_uniq (proj1 hd) dc0) as [<- [<- <-]].
    destruct (IH _ _ _ _ hΓ hA0 h'1) as [eI es].
    assert (hall : All2 ue (args ++ mapi (fun k _ => tProj (mkProjection (proj_ind p) (ind_npars mdecl) k) t) (ind_projs idecl))
      (l1 ++ mapi (fun k _ => tProj (mkProjection (proj_ind p) (ind_npars mdecl) k) t') (ind_projs idecl)))
      by (apply All2_app; [exact hl1|apply ueq_projections; exact ht]).
    destruct (IHs.2 _ _ _ _ _ hΓ (ueq_type_of_constructor φ mdecl cdecl _ hcu) hall h'2) as [ens _].
    split; [|split; [exact eI|exact es]].
    cbn. rw !eqb_refl (normal_instance_eqb_of_cmp hcu) ens. reflexivity.
  - exfalso. match goal with Hc : mkApps (tInd (proj_ind p) _) _ = mkApps (tInd _ _) _ |- _ =>
      destruct (mkApps_eq_inj Hc eq_refl eq_refl) as [zeh _]; noconf zeh end.
    match goal with hi : declared_inductive _ (proj_ind p) _ _, he : ind_projs _ = [] |- _ =>
      destruct (declared_inductive_uniq hdi hi) as [_ <-]; contradiction end.
  - exfalso. match goal with hr : forall i u args mdecl idecl, _ = mkApps (tInd i u) args -> _ -> _ |- _ =>
      exact (hproj (hr _ _ _ _ _ eq_refl hdi)) end.
Qed.

Lemma udet_normal_cofix {Γ mfix idx decl args i u params mdecl idecl nds ns T nI s} :
  nth_error mfix idx = Some decl -> declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = [] ->
  udet_prop (nj_type_whnf Γ (mkApps (tInd i u) params) nI s) ->
  udet_prop (nj_mfix Γ (fix_context mfix) mfix nds) ->
  udet_prop (nj_spine Γ decl.(dtype) args ns T) ->
  udet_prop (nj_normal_whnf Γ (mkApps (tCoFix mfix idx) args) (nfCoFix idx nds ns)
    (mkApps (tInd i u) params) nI s).
Proof.
  intros ed hdi hp IH IHm IHs. cbn [udet_prop] in *. split; [|exact IH].
  intros Γ' t' n' A' nA' s' hΓ ht hA h'.
  unfold ueq in ht.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
  depelim hh. match goal with hm : eq_mfixpoint _ mfix _ |- _ => rename hm into hmf end.
  pose proof (hA0 := hA). unfold ueq in hA.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hA) as (h1 & l1 & (hh1 & hl1) & ->).
  depelim hh1.
  depelim h'; try solve [solve_discr|ubad_head|neutral_former].
  - exfalso. match goal with Hc : mkApps (tInd i _) _ = mkApps (tInd _ _) _ |- _ =>
      destruct (mkApps_eq_inj Hc eq_refl eq_refl) as [zeh _]; noconf zeh end.
    match goal with dp : declared_projection _ _ _ _ _ _ |- _ => destruct dp as [[di _] [hn _]] end.
    destruct (declared_inductive_uniq hdi di) as [_ <-].
    rw hp nth_error_nil in hn. discriminate hn.
  - match goal with Hc : mkApps (tCoFix _ _) _ = mkApps (tCoFix _ _) _ |- _ =>
      destruct (mkApps_eq_inj Hc eq_refl eq_refl) as [zeh <-]; noconf zeh end.
    match goal with Hc : mkApps (tInd _ _) _ = mkApps (tInd _ _) _ |- _ =>
      destruct (mkApps_eq_inj Hc eq_refl eq_refl) as [zeh <-]; noconf zeh end.
    destruct (umfix_nth φ hmf ed) as (d' & ed' & hty & _ & _ & _).
    match goal with hn : nth_error mfix' idx = Some _ |- _ => rw ed' in hn; noconf hn end.
    destruct (IH _ _ _ _ hΓ hA0 ltac:(eassumption)) as [eI es].
    pose proof (IHm _ _ _ _ hΓ (uctx_fix_context φ hmf) hmf ltac:(eassumption)) as ends.
    destruct (IHs.2 _ _ _ _ _ hΓ hty hl ltac:(eassumption)) as [ens _].
    split; [|split; [exact eI|exact es]].
    cbn. rw eqb_refl ends ens. reflexivity.
Qed.

Lemma udet_normal_neutral {Γ t A n nA s A' s'} :
  (match A with tProd _ _ _ => False | _ => True end) ->
  (forall i u args mdecl idecl, A = mkApps (tInd i u) args ->
    declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = []) ->
  normal_derivation Σ (nj_neutral Γ t n A' s') ->
  udet_prop (nj_type_whnf Γ A nA s) -> udet_prop (nj_neutral Γ t n A' s') ->
  udet_prop (nj_normal_whnf Γ t n A nA s).
Proof.
  intros hnp hnr hn IH IHn. cbn [udet_prop] in *. split; [|exact IH].
  pose proof (hne := normal_derivation_neutral_whne hn). cbn in hne.
  intros Γ' t' n' B nB s0 hΓ ht hA h'.
  depelim h'.
  - exfalso. exact (whne_ueq_former hne ht eq_refl).
  - exfalso. exact (whne_ueq_former hne ht eq_refl).
  - exfalso. pose proof (hs := ueq_sym φ hA). unfold ueq in hs. depelim hs. exact hnp.
  - exfalso. apply (whne_ueq_former hne ht). now rw head_mkApps.
  - exfalso. apply (whne_ueq_former hne ht). now rw head_mkApps.
  - exfalso. pose proof (hs := ueq_sym φ hA). unfold ueq in hs.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h1 & l1 & (hh1 & _) & ->).
    depelim hh1.
    match goal with dp : declared_projection _ _ _ _ _ _ |- _ => destruct dp as [[di _] [hn' _]] end.
    rw (hnr _ _ _ _ _ eq_refl di) nth_error_nil in hn'. discriminate hn'.
  - exfalso. apply (whne_ueq_former hne ht). now rw head_mkApps.
  - destruct (IHn _ _ _ _ _ hΓ ht ltac:(eassumption)) as [en _].
    destruct (IH _ _ _ _ hΓ hA ltac:(eassumption)) as [eA es].
    split; [exact en|split; [exact eA|exact es]].
Qed.

(** ** Spines *)

Lemma ustep_letin {Γ na b B T} : ustep (Σ := Σ) Γ (tLetIn na b B T).
Proof.
  intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
  exact (deep_whnf_nostep_det hw (dn_zeta Σ Γ' _ _ _ _)).
Qed.

Lemma udet_spine_nil {Γ T} : udet_prop (nj_spine Γ T [] nfNil T).
Proof.
  cbn [udet_prop]. split; [intros _; constructor|].
  intros Γ' T2 args' ns' T'' hΓ hT hargs h'. depelim hargs.
  pose proof (spine_nil_form h') as ->. split; [reflexivity|].
  exists T, T2. split; [left; constructor|split; [exact hT|right; exact (spine_nil_red h')]].
Qed.

Lemma udet_spine_cons {Γ na A B a args n ns T nA nB s s2} :
  udet_prop (nj_normal Γ a n A nA s) -> udet_prop (nj_type (Γ ,, vass na A) B nB s2) ->
  udet_prop (nj_spine Γ (B {0 := a}) args ns T) ->
  udet_prop (nj_spine Γ (tProd na A B) (a :: args) (nfCons (nfArg na.(binder_relevance) nA nB n) ns) T).
Proof.
  intros IHa IHB IHs. cbn [udet_prop] in *. split; [discriminate|].
  intros Γ' T2 args' ns' T'' hΓ hT hargs h'. unfold ueq in hT. depelim hT.
  inversion hargs as [|a0 a0' l0 l0' ha hl]; subst.
  depelim h'.
  - destruct (IHa.1 _ _ _ _ _ _ hΓ ha (uzig_of_ueq hT1) ltac:(eassumption)) as (en & eA & _).
    match goal with H : normal_derivation _ (nj_type (Γ' ,, vass ?n0 ?a0) _ _ _) |- _ =>
      assert (hΓ1 : uctx φ (Γ ,, vass na A) (Γ' ,, vass n0 a0))
        by (constructor; [split; [assumption|split; [exact tt|assumption]]|exact hΓ]) end.
    destruct (IHB _ _ _ _ hΓ1 (uzig_of_ueq hT2) ltac:(eassumption)) as [eB _].
    destruct (IHs.2 _ _ _ _ _ hΓ (ueq_subst1 φ ha hT2) hl ltac:(eassumption)) as [ens hz].
    split; [|exact hz].
    cbn. match goal with he : eq_binder_annot na _ |- _ => rw he end. rw eqb_refl eA eB en ens. reflexivity.
  - exfalso. exact (deep_whred1_tProd ltac:(eassumption)).
Qed.

Lemma udet_spine_let {Γ na b B T args ns T'} :
  normal_derivation Σ (nj_spine Γ (T {0 := b}) args ns T') ->
  udet_prop (nj_spine Γ (T {0 := b}) args ns T') ->
  udet_prop (nj_spine Γ (tLetIn na b B T) args ns T').
Proof.
  intros h IH. cbn [udet_prop] in *.
  assert (hp : args = [] -> good_path (Σ := Σ) Γ (tLetIn na b B T) T').
  { intro e. econstructor; [apply dn_zeta|exact ustep_letin|exact (IH.1 e)]. }
  split; [exact hp|].
  intros Γ' T2 args' ns' T'' hΓ hT hargs h'. pose proof (hT0 := hT). unfold ueq in hT. depelim hT.
  depelim h'.
  - depelim hargs. pose proof (spine_nil_form h) as ->. split; [reflexivity|].
    exists (tLetIn na b B T), (tLetIn na' t' ty' u'). split; [left; exact (hp eq_refl)|].
    split; [exact hT0|left; apply whred_refl].
  - exact (IH.2 _ _ _ _ _ hΓ (ueq_subst1 φ hT1 hT3) hargs h').
  - match goal with st : normal_derivation _ (nj_step _ (tLetIn _ _ _ _) _) |- _ =>
      pose proof (deep_whred1_det st (dn_zeta Σ Γ' _ _ _ _)) as -> end.
    exact (IH.2 _ _ _ _ _ hΓ (ueq_subst1 φ hT1 hT3) hargs ltac:(eassumption)).
Qed.

Lemma udet_spine_step {Γ T U args ns T'} :
  whred1 Σ Γ T U -> normal_derivation Σ (nj_spine Γ U args ns T') ->
  udet_prop (nj_step Γ T U) -> udet_prop (nj_spine Γ U args ns T') ->
  udet_prop (nj_spine Γ T args ns T').
Proof.
  intros st h IH1 IH2. cbn [udet_prop] in *.
  assert (hp : args = [] -> good_path (Σ := Σ) Γ T T') by (intro e; econstructor; [exact st|exact IH1|exact (IH2.1 e)]).
  split; [exact hp|].
  intros Γ' T2 args' ns' T'' hΓ hT hargs h'.
  depelim h'.
  - depelim hargs. pose proof (spine_nil_form h) as ->. split; [reflexivity|].
    exists T, T2. split; [left; exact (hp eq_refl)|split; [exact hT|left; apply whred_refl]].
  - exfalso. exact (IH1 _ _ hΓ hT (dn_whnf_prod _ _ _ _ _)).
  - pose proof (hs := ueq_sym φ hT). unfold ueq in hs. depelim hs.
    pose proof (deep_whred1_det st (dn_zeta Σ Γ _ _ _ _)) as ->.
    exact (IH2.2 _ _ _ _ _ hΓ (ueq_subst1 φ (ueq_sym φ hs1) (ueq_sym φ hs3)) hargs ltac:(eassumption)).
  - match goal with st' : normal_derivation _ (nj_step Γ' T2 _) |- _ =>
      exact (IH2.2 _ _ _ _ _ hΓ (udet_step _ st Γ' _ _ hΓ hT st') hargs ltac:(eassumption)) end.
Qed.

(** ** Neutrals

    The right derivation may end with any number of reductions of its
    inferred type, so it is inverted by an inner induction; the relation of
    the types is stable under right reduction ([uzig_red_r]). *)

Local Ltac neutral_retype :=
  match goal with
  | IH : forall (x : _) (y : _) (z : _), _ = _ -> _,
    hr : normal_derivation _ (nj_red_type _ _ _ _) |- _ =>
      let en := fresh "en" in let hz := fresh "hz" in
      destruct (IH _ _ _ eq_refl) as [en hz]; split; [exact en|];
      depelim hr; apply (uzig_red_r hz); assumption
  end.

Lemma udet_neutral_rel {Γ i decl s} : nth_error Γ i = Some decl ->
  udet_prop (nj_neutral Γ (tRel i) (nfRel i) (lift0 (S i) decl.(decl_type)) s).
Proof.
  intro e. cbn [udet_prop]. intros Γ' t' n' A' s' hΓ ht h'. unfold ueq in ht. depelim ht.
  remember (nj_neutral Γ' (tRel i) n' A' s') as j eqn:ej. revert n' A' s' ej.
  induction h'; intros m2 B2 sB2 ej; noconf ej; try solve [solve_discr|ubad_head|neutral_retype].
  destruct (uctx_lookup hΓ e) as (d' & e' & (_ & _ & hT)).
  match goal with e0 : nth_error Γ' i = Some _ |- _ => rw e' in e0; noconf e0 end.
  split; [cbn; apply eqb_refl|]. apply uzig_of_ueq. now apply ueq_lift.
Qed.

Lemma udet_neutral_const {Γ c u decl s} : declared_constant Σ c decl ->
  udet_prop (nj_neutral Γ (tConst c u) (nfConst c (normal_instance u)) decl.(cst_type)@[u] s).
Proof.
  intro hd. cbn [udet_prop]. intros Γ' t' n' A' s' hΓ ht h'. unfold ueq in ht. depelim ht.
  remember (nj_neutral Γ' (tConst c u') n' A' s') as j eqn:ej. revert n' A' s' ej.
  induction h'; intros m2 B2 sB2 ej; noconf ej; try solve [solve_discr|ubad_head|neutral_retype].
  unshelve eapply declared_constant_to_gen in hd, d; tea.
  pose proof (declared_constant_inj _ _ hd d). subst decl0.
  split; [cbn; rw eqb_refl; exact (normal_instance_eqb_of_cmp ltac:(eassumption))|].
  apply uzig_of_ueq. now apply ueq_subst_instance.
Qed.

Lemma ueq_tApp_inv {f a t'} : ue (tApp f a) t' -> ∑ f' a', (t' = tApp f' a') × ue f f' × ue a a'.
Proof.
  intro h. unfold ueq in h. depelim h. eexists _, _. split; [reflexivity|].
  split; [exact (ueq_napp_any φ 1 0 h1)|exact h2].
Qed.

Lemma udet_neutral_app {Γ f a na A B s1 s2 S nf nA nB na'} :
  isFixApp f = false ->
  udet_prop (nj_neutral Γ f nf (tProd na A B) S) -> udet_prop (nj_type Γ A nA s1) ->
  udet_prop (nj_type (Γ ,, vass na A) B nB s2) -> udet_prop (nj_normal Γ a na' A nA s1) ->
  udet_prop (nj_neutral Γ (tApp f a) (nfApp nf nA nB na') (B {0 := a}) s2).
Proof.
  intros hfix IHf IHA IHB IHa. cbn [udet_prop] in *. intros Γ' t' n' A' s' hΓ ht h'.
  destruct (ueq_tApp_inv ht) as (f' & a' & -> & hf & ha).
  remember (nj_neutral Γ' (tApp f' a') n' A' s') as j eqn:ej. revert n' A' s' ej.
  induction h'; intros m2 B2 sB2 ej; noconf ej; try solve [solve_discr|neutral_retype].
  - destruct (IHf _ _ _ _ _ hΓ hf ltac:(eassumption)) as [ef hz].
    pose proof (uzig_whnf_l hz unostep_prod hΓ whred_refl (dn_whnf_prod _ _ _ _ _)) as hp.
    unfold ueq in hp. depelim hp.
    destruct (IHA _ _ _ _ hΓ (uzig_of_ueq hp1) ltac:(eassumption)) as [eA _].
    match goal with H : normal_derivation _ (nj_type (Γ' ,, vass ?n0 ?a0) _ _ _) |- _ =>
      assert (hΓ1 : uctx φ (Γ ,, vass na A) (Γ' ,, vass n0 a0))
        by (constructor; [split; [assumption|split; [exact tt|assumption]]|exact hΓ]) end.
    destruct (IHB _ _ _ _ hΓ1 (uzig_of_ueq hp2) ltac:(eassumption)) as [eB _].
    destruct (IHa.1 _ _ _ _ _ _ hΓ ha (uzig_of_ueq hp1) ltac:(eassumption)) as (ea & _).
    split; [cbn; rw ef eA eB ea; reflexivity|].
    apply uzig_of_ueq. exact (ueq_subst1 φ ha hp2).
  - exfalso. destruct (app_mkApps_inv (eq_sym H) eq_refl) as (l1 & -> & zeq).
    pose proof (hs := ueq_sym φ hf). rw zeq in hs. unfold ueq in hs.
    destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & _) & ->).
    depelim hh. unfold isFixApp in hfix. rw head_mkApps in hfix. discriminate hfix.
Qed.

Lemma udet_neutral_proj {Γ p c u args mdecl idecl cdecl pdecl sr sf nr nc} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  udet_prop (nj_type Γ (mkApps (tInd p.(proj_ind) u) args) nr sr) ->
  udet_prop (nj_neutral Γ c nc (mkApps (tInd p.(proj_ind) u) args) sr) ->
  udet_prop (nj_neutral Γ (tProj p c) (nfProj p nr nc)
    (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) sf).
Proof.
  intros hd IHr IHc. cbn [udet_prop] in *. intros Γ' t' n' A' s' hΓ ht h'.
  unfold ueq in ht. depelim ht.
  remember (nj_neutral Γ' (tProj p c') n' A' s') as j eqn:ej. revert n' A' s' ej.
  induction h'; intros m2 B2 sB2 ej; noconf ej; try solve [solve_discr|neutral_retype].
  destruct (IHc _ _ _ _ _ hΓ ht ltac:(eassumption)) as [ec hz].
  pose proof (hI := uzig_whnf_l hz unostep_ind hΓ whred_refl (dn_whnf_ind _ _ _ _ _)).
  destruct (declared_projection_uniq hd d) as [<- [<- [<- <-]]].
  destruct (IHr _ _ _ _ hΓ (uzig_of_ueq hI) ltac:(eassumption)) as [er _].
  unfold ueq in hI.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hI) as (h0 & l0 & (hh & hl) & e0).
  depelim hh. match goal with hc : cmp_global_instance _ _ _ _ _ _ _ |- _ => cbn in hc; rename hc into hcu end.
  destruct (mkApps_eq_inj e0 eq_refl eq_refl) as [zeh <-]. noconf zeh.
  split; [cbn; rw eqb_refl er ec; reflexivity|].
  apply uzig_of_ueq. apply ueq_subst; [constructor; [exact ht|now apply All2_rev]|].
  now apply ueq_subst_instance.
Qed.

Lemma udet_neutral_fix {Γ mfix idx decl args A nds ns s} :
  nth_error mfix idx = Some decl ->
  udet_prop (nj_mfix Γ (fix_context mfix) mfix nds) -> udet_prop (nj_spine Γ decl.(dtype) args ns A) ->
  udet_prop (nj_neutral Γ (mkApps (tFix mfix idx) args) (nfFix idx nds ns) A s).
Proof.
  intros ed IHm IHs. cbn [udet_prop] in *. intros Γ' t' n' A' s' hΓ ht h'.
  unfold ueq in ht.
  destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
  depelim hh. match goal with hm : eq_mfixpoint _ mfix _ |- _ => rename hm into hmf end.
  remember (nj_neutral Γ' (mkApps (tFix mfix' idx) l0) n' A' s') as j eqn:ej. revert n' A' s' ej.
  induction h'; intros m2 B2 sB2 ej; noconf ej; try solve [solve_discr|ubad_head|neutral_retype].
  - exfalso. match goal with Hc : tApp _ _ = mkApps _ _ |- _ =>
      destruct (app_mkApps_inv Hc eq_refl) as (l1 & -> & ->) end.
    match goal with hf : isFixApp _ = false |- _ =>
      unfold isFixApp in hf; rw head_mkApps in hf; discriminate hf end.
  - match goal with Hc : mkApps (tFix _ _) _ = mkApps (tFix _ _) _ |- _ =>
      destruct (mkApps_eq_inj Hc eq_refl eq_refl) as [zeh <-]; noconf zeh end.
    destruct (umfix_nth φ hmf ed) as (d' & ed' & hty & _ & _ & _).
    match goal with hn : nth_error mfix' idx = Some _ |- _ => rw ed' in hn; noconf hn end.
    pose proof (IHm _ _ _ _ hΓ (uctx_fix_context φ hmf) hmf ltac:(eassumption)) as ends.
    destruct (IHs.2 _ _ _ _ _ hΓ hty hl ltac:(eassumption)) as [ens hz].
    split; [cbn; rw eqb_refl ends ens; reflexivity|exact hz].
Qed.

Lemma ueq_case_result_type ci mdecl idecl {p p' c c'} idx idx' : upred φ p p' -> ue c c' ->
  All2 ue idx idx' ->
  ue (case_result_type ci mdecl idecl p idx c) (case_result_type ci mdecl idecl p' idx' c').
Proof.
  intros hp hc hi. unfold case_result_type. apply ueq_mkApps; [exact (ueq_case_predicate_term ci _ _ hp)|].
  apply All2_app; [exact hi|constructor; [exact hc|constructor]].
Qed.

Lemma ueq_case_ind ci {p p'} idx idx' : upred φ p p' -> All2 ue idx idx' ->
  ue (mkApps (tInd ci p.(puinst)) (p.(pparams) ++ idx)) (mkApps (tInd ci p'.(puinst)) (p'.(pparams) ++ idx')).
Proof.
  intros hp hi. apply ueq_mkApps; [constructor; cbn; exact hp.2.2.1|apply All2_app; [exact hp.1|exact hi]].
Qed.

Lemma udet_neutral_case {Γ ci p c brs mdecl idecl ps si np nctx nret nbs nc Tc T} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  udet_prop (nj_spine Γ (idecl.(ind_type)@[p.(puinst)]) (p.(pparams) ++ p.(pindices)) np T) ->
  udet_prop (nj_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
  udet_prop (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) nret ps) ->
  udet_prop (nj_branches Γ ci mdecl idecl p 0 idecl.(ind_ctors) brs nbs) ->
  udet_prop (nj_neutral Γ c nc Tc si) ->
  udet_prop (nj_neutral Γ (tCase ci p c brs)
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) (normal_instance p.(puinst)) np nctx nret nbs nc nfNil)
    (case_result_type ci mdecl idecl p p.(pindices) c) ps).
Proof.
  intros hd hrel IHsp IHctx IHret IHbrs IHc. cbn [udet_prop] in *.
  intros Γ' t' n' A' s' hΓ ht h'. unfold ueq in ht. depelim ht.
  rename e into hp. rename e0 into hbrs.
  remember (nj_neutral Γ' (tCase ci p' c' brs') n' A' s') as j eqn:ej. revert n' A' s' ej.
  induction h'; intros m2 B2 sB2 ej; noconf ej; try solve [solve_discr|ubad_head|neutral_retype].
  - destruct (declared_inductive_uniq hd d) as [<- <-].
    destruct (IHsp.2 _ _ _ _ _ hΓ (ueq_subst_instance φ _ hp.2.2.1) (ltac:(apply All2_app; [exact hp.1|exact hp.2.1]))
      ltac:(eassumption)) as [enp _].
    pose proof (hC := uctx_case_predicate_context φ ci mdecl idecl hp).
    pose proof (IHctx _ _ _ hΓ hC ltac:(eassumption)) as ectx.
    destruct (IHret _ _ _ _ (uctx_app φ hΓ hC) (uzig_of_ueq hp.2.2.2.2) ltac:(eassumption)) as [eret _].
    pose proof (IHbrs _ _ _ _ hΓ hp hbrs ltac:(eassumption)) as ebs.
    destruct (IHc _ _ _ _ _ hΓ ht ltac:(eassumption)) as [enc _].
    split.
    + cbn [normal_form_eqb]. rw !eqb_refl (normal_instance_eqb_of_cmp hp.2.2.1) enp ectx eret ebs enc.
      reflexivity.
    + apply uzig_of_ueq. exact (ueq_case_result_type ci mdecl idecl _ _ hp ht hp.2.1).
  - exfalso. pose proof (ic_relevance d). congruence.
  - exfalso. congruence.
Qed.

Lemma udet_neutral_case_irrel {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    {nl nr np nctx nret nbs nc nI ps T} :
  normal_form_eqb Σ nl nr = false ->
  udet_prop (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
  udet_prop (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
  udet_prop (nj_spine Γ (d.(ic_idecl).(ind_type)@[p.(puinst)]) (p.(pparams) ++ p.(pindices)) np T) ->
  udet_prop (nj_context Γ (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) nctx) ->
  udet_prop (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) p.(preturn) nret ps) ->
  udet_prop (nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0 [d.(ic_cdecl)] [d.(ic_branch)] nbs) ->
  udet_prop (nj_normal Γ c nc (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ d.(ic_indices))) nI sProp) ->
  udet_prop (nj_neutral Γ (tCase ci p c brs)
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) (normal_instance p.(puinst))
      np nctx nret nbs nc (nfCons nl (nfCons nr nfNil)))
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c) ps).
Proof.
  intros e IHl IHr IHsp IHctx IHret IHbrs IHc. cbn [udet_prop] in *.
  intros Γ' t' n' A' s' hΓ ht h'. unfold ueq in ht. depelim ht.
  rename e0 into hp. rename e1 into hbrs.
  remember (nj_neutral Γ' (tCase ci p' c' brs') n' A' s') as j eqn:ej. revert n' A' s' ej.
  induction h'; intros m2 B2 sB2 ej; noconf ej; try solve [solve_discr|ubad_head|neutral_retype].
  - exfalso. pose proof (ic_relevance d). congruence.
  - destruct (ueq_irrelevant_case d d0 hp ht hbrs) as (em & ei & ec & hctx & hl & hr & _).
    pose proof (hC := uctx_app φ hΓ hctx).
    match goal with H1 : normal_derivation _ (nj_type _ (ic_left d0) _ _),
      H2 : normal_derivation _ (nj_type _ (ic_right d0) _ _) |- _ =>
      destruct (IHl _ _ _ _ hC (uzig_of_ueq hl) H1) as [el _];
      destruct (IHr _ _ _ _ hC (uzig_of_ueq hr) H2) as [er _] end.
    pose proof (ic_one_branch d) as eb. pose proof (ic_one_branch d0) as eb0.
    rw eb eb0 in hbrs.
    repeat (first [rw -em in h'3|rw -em in h'4|rw -em in h'5|rw -em in h'6|rw -em in h'7]).
    repeat (first [rw -ei in h'3|rw -ei in h'4|rw -ei in h'5|rw -ei in h'6|rw -ei in h'7]).
    repeat (first [rw -ec in h'6]).
    rw -(ic_pindices d0) in h'7. rw -(ic_pindices d) in IHc.
    destruct (IHsp.2 _ _ _ _ _ hΓ (ueq_subst_instance φ _ hp.2.2.1)
      (ltac:(apply All2_app; [exact hp.1|exact hp.2.1])) h'3) as [enp _].
    pose proof (hP := uctx_case_predicate_context φ ci (ic_mdecl d) (ic_idecl d) hp).
    pose proof (IHctx _ _ _ hΓ hP h'4) as ectx.
    destruct (IHret _ _ _ _ (uctx_app φ hΓ hP) (uzig_of_ueq hp.2.2.2.2) h'5) as [eret _].
    pose proof (IHbrs _ _ _ _ hΓ hp hbrs h'6) as ebs.
    destruct (IHc.1 _ _ _ _ _ _ hΓ ht (uzig_of_ueq (ueq_case_ind ci _ _ hp hp.2.1)) h'7) as [enc _].
    split.
    + cbn [normal_form_eqb]. rw !eqb_refl (normal_instance_eqb_of_cmp hp.2.2.1) enp ectx eret ebs enc el er.
      reflexivity.
    + apply uzig_of_ueq. rw -em -ei -(ic_pindices d) -(ic_pindices d0).
      exact (ueq_case_result_type ci _ _ _ _ hp ht hp.2.1).
  - exfalso. pose proof (ic_one_branch d) as eb. rw eb in hbrs. depelim hbrs.
Qed.

Lemma udet_neutral_case_empty {Γ ci p c mdecl idecl ps np nctx nret nc nI T} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
  udet_prop (nj_spine Γ (idecl.(ind_type)@[p.(puinst)]) (p.(pparams) ++ p.(pindices)) np T) ->
  udet_prop (nj_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
  udet_prop (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) nret ps) ->
  udet_prop (nj_normal Γ c nc (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ p.(pindices))) nI sProp) ->
  udet_prop (nj_neutral Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil)
    (case_result_type ci mdecl idecl p p.(pindices) c) ps).
Proof.
  intros hd hrel IHsp IHctx IHret IHc. cbn [udet_prop] in *.
  intros Γ' t' n' A' s' hΓ ht h'. unfold ueq in ht. depelim ht.
  rename e into hp. rename e0 into hbrs. depelim hbrs.
  remember (nj_neutral Γ' (tCase ci p' c' []) n' A' s') as j eqn:ej. revert n' A' s' ej.
  induction h'; intros m2 B2 sB2 ej; noconf ej; try solve [solve_discr|ubad_head|neutral_retype].
  - exfalso. congruence.
  - exfalso. match goal with dd : irrelevant_case_data _ _ _ _ _ _ |- _ =>
      pose proof (ic_one_branch dd) as eb; discriminate eb end.
  - destruct (declared_inductive_uniq hd d) as [<- <-].
    destruct (IHsp.2 _ _ _ _ _ hΓ (ueq_subst_instance φ _ hp.2.2.1)
      (ltac:(apply All2_app; [exact hp.1|exact hp.2.1])) ltac:(eassumption)) as [enp _].
    pose proof (hC := uctx_case_predicate_context φ ci mdecl idecl hp).
    pose proof (IHctx _ _ _ hΓ hC ltac:(eassumption)) as ectx.
    destruct (IHret _ _ _ _ (uctx_app φ hΓ hC) (uzig_of_ueq hp.2.2.2.2) ltac:(eassumption)) as [eret _].
    destruct (IHc.1 _ _ _ _ _ _ hΓ ht (uzig_of_ueq (ueq_case_ind ci _ _ hp hp.2.1)) ltac:(eassumption)) as [enc _].
    split.
    + cbn [normal_form_eqb]. rw !eqb_refl (normal_instance_eqb_of_cmp hp.2.2.1) enp ectx eret enc.
      reflexivity.
    + apply uzig_of_ueq. exact (ueq_case_result_type ci mdecl idecl _ _ hp ht hp.2.1).
Qed.

Lemma udet_neutral_red {Γ t A A' s n} :
  udet_prop (nj_neutral Γ t n A s) -> udet_prop (nj_red_type Γ A A' s) ->
  udet_prop (nj_neutral Γ t n A' s).
Proof.
  intros IH [gp hn]. cbn [udet_prop] in *. intros Γ' t' n' B s' hΓ ht h'.
  destruct (IH _ _ _ _ _ hΓ ht h') as [en hz]. split; [exact en|].
  exact (uzig_red_l hz gp (fun w => unostep_self hn)).
Qed.

(** ** Contexts, branches and mutual blocks *)

Lemma udet_context_nil {Γ} : udet_prop (nj_context Γ [] nfNil).
Proof.
  cbn [udet_prop]. intros Γ' Δ' n' hΓ hΔ h'. depelim hΔ. depelim h'. reflexivity.
Qed.

Lemma udet_context_assum {Γ Δ na A s nΔ nA} :
  udet_prop (nj_context Γ Δ nΔ) -> udet_prop (nj_type (Γ ,,, Δ) A nA s) ->
  udet_prop (nj_context Γ (vass na A :: Δ) (nfCons (nfAssum na.(binder_relevance) nA) nΔ)).
Proof.
  intros IH1 IH2. cbn [udet_prop] in *. intros Γ' Δ' n' hΓ hΔ h'.
  inversion hΔ as [|d0 d0' l l' hd hl]; subst.
  destruct d0' as [na' [b'|] A']; destruct hd as (hn & hb & hT); cbn in *; try contradiction.
  depelim h'.
  pose proof (IH1 _ _ _ hΓ hl ltac:(eassumption)) as eΔ.
  destruct (IH2 _ _ _ _ (uctx_app φ hΓ hl) (uzig_of_ueq hT) ltac:(eassumption)) as [eA _].
  cbn. rw hn eqb_refl eA eΔ. reflexivity.
Qed.

Lemma udet_context_def {Γ Δ na b A s nΔ nA nb} :
  udet_prop (nj_context Γ Δ nΔ) -> udet_prop (nj_type (Γ ,,, Δ) A nA s) ->
  udet_prop (nj_normal (Γ ,,, Δ) b nb A nA s) ->
  udet_prop (nj_context Γ (vdef na b A :: Δ) (nfCons (nfDef na.(binder_relevance) nA nb) nΔ)).
Proof.
  intros IH1 IH2 IH3. cbn [udet_prop] in *. intros Γ' Δ' n' hΓ hΔ h'.
  inversion hΔ as [|d0 d0' l l' hd hl]; subst.
  destruct d0' as [na' [b'|] A']; destruct hd as (hn & hb & hT); cbn in *; try contradiction.
  depelim h'.
  pose proof (IH1 _ _ _ hΓ hl ltac:(eassumption)) as eΔ.
  destruct (IH2 _ _ _ _ (uctx_app φ hΓ hl) (uzig_of_ueq hT) ltac:(eassumption)) as [eA _].
  destruct (IH3.1 _ _ _ _ _ _ (uctx_app φ hΓ hl) hb (uzig_of_ueq hT) ltac:(eassumption)) as [eb _].
  cbn. rw hn eqb_refl eA eb eΔ. reflexivity.
Qed.

Lemma udet_branches_nil {Γ ci mdecl idecl p k} : udet_prop (nj_branches Γ ci mdecl idecl p k [] [] nfNil).
Proof.
  cbn [udet_prop]. intros Γ' p' brs' n' hΓ hp hb h'. depelim hb. depelim h'. reflexivity.
Qed.

Lemma udet_branches_cons {Γ ci mdecl idecl p k cdecl ctors br brs s nctx nty nb nbs} :
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br (case_predicate_term ci mdecl idecl p) k cdecl in
  udet_prop (nj_context Γ cbty.1 nctx) ->
  udet_prop (nj_type (Γ ,,, cbty.1) cbty.2 nty s) ->
  udet_prop (nj_normal (Γ ,,, cbty.1) br.(bbody) nb cbty.2 nty s) ->
  udet_prop (nj_branches Γ ci mdecl idecl p (S k) ctors brs nbs) ->
  udet_prop (nj_branches Γ ci mdecl idecl p k (cdecl :: ctors) (br :: brs)
    (nfCons (nfBranch nctx nty nb) nbs)).
Proof.
  intros cbty IH1 IH2 IH3 IH4. cbn [udet_prop] in *. intros Γ' p' brs' n' hΓ hp hb h'.
  inversion hb as [|b0 b0' l l' hbr hl]; subst.
  depelim h'.
  destruct (ueq_case_branch_type_gen φ ci mdecl idecl k cdecl hp.1 hp.2.2.1
    (forget_types_names hbr.1) (ueq_case_predicate_term ci mdecl idecl hp)) as [hc hty].
  pose proof (IH1 _ _ _ hΓ hc ltac:(eassumption)) as ectx.
  destruct (IH2 _ _ _ _ (uctx_app φ hΓ hc) (uzig_of_ueq hty) ltac:(eassumption)) as [ety _].
  destruct (IH3.1 _ _ _ _ _ _ (uctx_app φ hΓ hc) hbr.2 (uzig_of_ueq hty) ltac:(eassumption)) as [eb _].
  pose proof (IH4 _ _ _ _ hΓ hp hl ltac:(eassumption)) as ebs.
  cbn. rw ectx ety eb ebs. reflexivity.
Qed.

Lemma udet_mfix_nil {Γ Ξ} : udet_prop (nj_mfix Γ Ξ [] nfNil).
Proof.
  cbn [udet_prop]. intros Γ' Ξ' defs' n' hΓ hΞ hm h'. depelim hm. depelim h'. reflexivity.
Qed.

Lemma udet_mfix_cons {Γ Ξ d ds s nty nty_lift nb nds} :
  udet_prop (nj_type Γ d.(dtype) nty s) ->
  udet_prop (nj_normal (Γ ,,, Ξ) d.(dbody) nb (lift0 #|Ξ| d.(dtype)) nty_lift s) ->
  udet_prop (nj_mfix Γ Ξ ds nds) ->
  udet_prop (nj_mfix Γ Ξ (d :: ds) (nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg) nty nb) nds)).
Proof.
  intros IH1 IH2 IH3. cbn [udet_prop] in *. intros Γ' Ξ' defs' n' hΓ hΞ hm h'.
  inversion hm as [|d0 d0' l l' (hty & hbd & er & hn) hl]; subst.
  depelim h'.
  destruct (IH1 _ _ _ _ hΓ (uzig_of_ueq hty) ltac:(eassumption)) as [ety _].
  assert (hlt : ue (lift0 #|Ξ| d.(dtype)) (lift0 #|Ξ'| d0'.(dtype)))
    by (rw -(uctx_length φ hΞ); now apply ueq_lift).
  destruct (IH2.1 _ _ _ _ _ _ (uctx_app φ hΓ hΞ) hbd (uzig_of_ueq hlt) ltac:(eassumption)) as [eb _].
  pose proof (IH3 _ _ _ _ hΓ hΞ hl ltac:(eassumption)) as eds.
  cbn. rw hn er !eqb_refl ety eb eds. reflexivity.
Qed.

Theorem normal_derivation_udet j (h : normal_derivation Σ j) : udet_prop j.
Proof.
  induction h; cbn [udet_prop] in *.
  (* Steps: the term that steps has no weak-head normal form up to universes. *)
  1: { (* beta *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht. depelim ht1.
       exact (deep_whnf_nostep_det hw (dn_beta Σ Γ' _ _ _ _)). }
  1: { (* zeta *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       exact (deep_whnf_nostep_det hw (dn_zeta Σ Γ' _ _ _ _)). }
  1: { (* a local definition *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       destruct (nth_error Γ i) as [dl|] eqn:el; cbn in e; [|discriminate e].
       destruct (uctx_lookup hΓ el) as (dr & er & (_ & hb & _)).
       destruct dl as [? [bl|] ?]; cbn in e; noconf e.
       destruct dr as [? [br|] ?]; cbn in hb; try contradiction.
       exact (deep_whnf_nostep_det hw (dn_rel Σ Γ' i br ltac:(now rw er))). }
  1: { (* delta *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       exact (deep_whnf_nostep_det hw (dn_delta Σ Γ' c decl body u' d e)). }
  1: { (* relevant iota *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
       depelim hh. unfold whnf in hw. depelim hw; try solve [solve_discr|ubad_head].
       match goal with H : normal_derivation _ (nj_whne _ _) |- _ => rename H into hne end.
       depelim hne; try solve [solve_discr|ubad_head].
       - exact (deep_whne_tConstruct_False hne).
       - pose proof (ic_relevance d). congruence.
       - congruence. }
  1: { (* irrelevant iota *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       unfold whnf in hw. depelim hw; try solve [solve_discr|ubad_head].
       match goal with H : normal_derivation _ (nj_whne _ _) |- _ => rename H into hne end.
       depelim hne; try solve [solve_discr|ubad_head].
       - pose proof (ic_relevance d). congruence.
       - destruct (ueq_irrelevant_case d d0 e0 ht e1) as (_ & _ & _ & hc & hl & hr & _).
         pose proof (hC := uctx_app φ hΓ hc).
         match goal with H1 : normal_derivation _ (nj_type _ (ic_left d0) _ _),
           H2 : normal_derivation _ (nj_type _ (ic_right d0) _ _) |- _ =>
           destruct (IHh1 _ _ _ _ hC (uzig_of_ueq hl) H1) as [el _];
           destruct (IHh2 _ _ _ _ hC (uzig_of_ueq hr) H2) as [er _] end.
         pose proof (normal_form_eqb_trans _ _ _ _ (normal_form_eqb_sym _ _ _ el)
           (normal_form_eqb_trans _ _ _ _ e er)) as e'. congruence.
       - pose proof (ic_one_branch d) as eb.
         match goal with hb : eq_branches _ _ [] |- _ => rw eb in hb; depelim hb end. }
  1: { (* cofixpoint under a match *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
       depelim hh. unfold whnf in hw. depelim hw; try solve [solve_discr|ubad_head].
       match goal with H : normal_derivation _ (nj_whne _ _) |- _ => rename H into hne end.
       depelim hne; try solve [solve_discr|ubad_head].
       - exact (deep_whne_tCoFix_False hne).
       - pose proof (ic_relevance d). congruence.
       - congruence. }
  1: { (* cofixpoint under a projection *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
       depelim hh.
       match goal with hm : eq_mfixpoint _ mfix mfix' |- _ =>
         destruct (ueq_unfold_cofix φ hm e) as (fn' & ef & _) end.
       exact (deep_whnf_nostep_det hw (dn_cofix_proj Σ Γ' p _ _ _ _ _ ef)). }
  1: { (* projection of a constructor *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ ht) as (h0 & l0 & (hh & hl) & ->).
       depelim hh. destruct (All2_nth_error_Some _ _ hl e) as (a1 & e1 & _).
       exact (deep_whnf_nostep_det hw (dn_proj Σ Γ' p _ _ _ e1)). }
  1: { (* fixpoint *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       destruct (eq_term_upto_univ_napp_mkApps_l_inv _ _ _ _ _ _ _ _ ht1) as (h0 & l0 & (hh & hl) & ->).
       depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
       destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & _).
       pose proof (er := fix_recursive_inductive_ueq φ idx hmf).
       pose proof (hc := ueq_isConstruct_app ht2 e2).
       unfold whnf in hw. depelim hw; try solve [solve_discr|ubad_head].
       match goal with H : normal_derivation _ (nj_whne _ _) |- _ => rename H into hne end.
       depelim hne; try solve [solve_discr|ubad_head].
       - match goal with hf : isFixApp _ = false |- _ =>
           unfold isFixApp in hf; rw head_mkApps in hf; discriminate hf end.
       - destruct (app_mkApps_inv H eq_refl) as (l1 & -> & zeq).
         destruct (mkApps_eq_inj zeq eq_refl eq_refl) as [zeh <-]. noconf zeh. congruence.
       - destruct (app_mkApps_inv H eq_refl) as (l1 & -> & zeq).
         destruct (mkApps_eq_inj zeq eq_refl eq_refl) as [zeh <-]. noconf zeh.
         match goal with hu : unfold_fix _ _ = Some _, hn : nth_error _ _ = None |- _ =>
           rw ef in hu; noconf hu; rename hn into zhn end.
         pose proof (All2_length hl) as el.
         rw nth_error_app_ge in zhn; [lia|].
         match type of zhn with nth_error _ ?k = _ => replace k with 0 in zhn by lia end. discriminate zhn.
       - destruct (app_mkApps_inv H eq_refl) as (l1 & -> & zeq).
         destruct (mkApps_eq_inj zeq eq_refl eq_refl) as [zeh <-]. noconf zeh.
         match goal with hu : unfold_fix _ _ = Some _, hn : nth_error _ _ = Some _ |- _ =>
           rw ef in hu; noconf hu; rename hn into zhn end.
         pose proof (All2_length hl) as el.
         rw nth_error_app_ge in zhn; [lia|].
         match type of zhn with nth_error _ ?k = _ => replace k with 0 in zhn by lia end. noconf zhn.
         unfold isConstruct_app in hc. destruct (decompose_app u') as [hd tl] eqn:eda; cbn in hc.
         destruct hd; try discriminate hc. pose proof (decompose_app_inv eda). subst u'.
         exact (deep_whne_tConstruct_False hne).
       - destruct (app_mkApps_inv H eq_refl) as (l1 & -> & zeq).
         destruct (mkApps_eq_inj zeq eq_refl eq_refl) as [zeh <-]. noconf zeh.
         unfold fix_relevance in *. rw er in e1. congruence. }
  1: { (* the argument of a fixpoint *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       destruct (eq_term_upto_univ_napp_mkApps_l_inv _ _ _ _ _ _ _ _ ht1) as (h0 & l0 & (hh & hl) & ->).
       depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
       destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & _).
       pose proof (er := fix_recursive_inductive_ueq φ idx hmf).
       unfold whnf in hw. depelim hw; try solve [solve_discr|ubad_head].
       match goal with H : normal_derivation _ (nj_whne _ _) |- _ => rename H into hne end.
       depelim hne; try solve [solve_discr|ubad_head].
       - match goal with hf : isFixApp _ = false |- _ =>
           unfold isFixApp in hf; rw head_mkApps in hf; discriminate hf end.
       - destruct (app_mkApps_inv H eq_refl) as (l1 & -> & zeq).
         destruct (mkApps_eq_inj zeq eq_refl eq_refl) as [zeh <-]. noconf zeh. congruence.
       - destruct (app_mkApps_inv H eq_refl) as (l1 & -> & zeq).
         destruct (mkApps_eq_inj zeq eq_refl eq_refl) as [zeh <-]. noconf zeh.
         match goal with hu : unfold_fix _ _ = Some _, hn : nth_error _ _ = None |- _ =>
           rw ef in hu; noconf hu; rename hn into zhn end.
         pose proof (All2_length hl) as el.
         rw nth_error_app_ge in zhn; [lia|].
         match type of zhn with nth_error _ ?k = _ => replace k with 0 in zhn by lia end.
         discriminate zhn.
       - destruct (app_mkApps_inv H eq_refl) as (l1 & -> & zeq).
         destruct (mkApps_eq_inj zeq eq_refl eq_refl) as [zeh <-]. noconf zeh.
         match goal with hu : unfold_fix _ _ = Some _, hn : nth_error _ _ = Some _ |- _ =>
           rw ef in hu; noconf hu; rename hn into zhn end.
         pose proof (All2_length hl) as el.
         rw nth_error_app_ge in zhn; [lia|].
         match type of zhn with nth_error _ ?k = _ => replace k with 0 in zhn by lia end.
         noconf zhn. exact (IHh _ _ hΓ ht2 (dn_whnf_ne _ _ _ hne)).
       - destruct (app_mkApps_inv H eq_refl) as (l1 & -> & zeq).
         destruct (mkApps_eq_inj zeq eq_refl eq_refl) as [zeh <-]. noconf zeh.
         unfold fix_relevance in *. rw er in e1. congruence. }
  1: { (* the head of an application *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       exact (IHh _ _ hΓ (ueq_napp_any φ 1 0 ht1) (whnf_app_head hw)). }
  1: { (* the scrutinee of a match *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       unfold whnf in hw. depelim hw; try solve [solve_discr|ubad_head].
       match goal with H : normal_derivation _ (nj_whne _ _) |- _ => rename H into hne end.
       depelim hne; try solve [solve_discr|ubad_head].
       - exact (IHh _ _ hΓ ht (dn_whnf_ne _ _ _ hne)).
       - pose proof (ic_relevance d). congruence.
       - congruence. }
  1: { (* the argument of a projection *) intros Γ' t' hΓ ht hw. unfold ueq in ht. depelim ht.
       unfold whnf in hw. depelim hw; try solve [solve_discr|ubad_head].
       match goal with H : normal_derivation _ (nj_whne _ _) |- _ => rename H into hne end.
       depelim hne; try solve [solve_discr|ubad_head].
       exact (IHh _ _ hΓ ht (dn_whnf_ne _ _ _ hne)). }
  (* Reductions follow certified paths. *)
  1: { constructor. }
  1: { econstructor; [exact h1|exact IHh1|exact IHh2]. }
  (* Weak-head normal forms: nothing equal to them up to universes steps. *)
  1: { (* a variable without a body *) intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu.
       unfold whred1 in st. depelim st.
       destruct (nth_error Γ i) as [dl|] eqn:el; cbn in e; [|discriminate e].
       destruct (uctx_lookup hΓ el) as (dr & er & (_ & hb & _)). rw er in e0. cbn in e0.
       destruct dl as [? [bl|] ?], dr as [? [br|] ?]; cbn in *; try discriminate; contradiction. }
  1: { (* a constant without a body *) intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu.
       unfold whred1 in st. depelim st.
       unshelve eapply declared_constant_to_gen in d, d0; tea.
       pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence. }
  1: { (* an application *) intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu.
       pose proof (hu1' := ueq_napp_any φ 1 0 hu1).
       unfold whred1 in st. depelim st.
       - depelim hu1'. exact (deep_whne_tLambda_False h).
       - pose proof (hs := ueq_sym φ hu1'). unfold ueq in hs.
         destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & _) & ->).
         depelim hh. unfold isFixApp in e. rw head_mkApps in e. discriminate e.
       - pose proof (hs := ueq_sym φ hu1'). unfold ueq in hs.
         destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & _) & ->).
         depelim hh. unfold isFixApp in e. rw head_mkApps in e. discriminate e.
       - exact (IHh _ _ _ hΓ hu1' ltac:(eassumption)). }
  1: { (* an undefined fixpoint *) intros Γ' u' w hΓ hu st. unfold ueq in hu.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hu) as (h0 & l0 & (hh & hl) & ->).
       depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
       refine (deep_whred1_tFix_undef (mfix := mfix') (idx := idx) _ st).
       unfold unfold_fix in *. destruct (nth_error mfix idx) as [dd|] eqn:ed; [discriminate e|].
       assert (nth_error mfix' idx = None) as -> by (apply nth_error_None; rw -(All2_length hmf);
         now apply nth_error_None). reflexivity. }
  1: { (* a fixpoint missing its recursive argument *) intros Γ' u' w hΓ hu st. unfold ueq in hu.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hu) as (h0 & l0 & (hh & hl) & ->).
       depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
       destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & _).
       eapply deep_whred1_tFix_short; [exact ef| |exact st].
       rw -(All2_length hl). now apply nth_error_None. }
  1: { (* a fixpoint stuck on its recursive argument *) intros Γ' u' w hΓ hu st. unfold ueq in hu.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hu) as (h0 & l0 & (hh & hl) & ->).
       depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
       destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & _).
       destruct (All2_nth_error_Some _ _ hl e0) as (a' & ea' & ha).
       eapply deep_whred1_tFix_stuck; [exact ef| | |exact ea'|exact st].
       - intros _ w' st'. exact (IHh _ _ _ hΓ ha st').
       - intros _ hc. pose proof (ueq_isConstruct_app (ueq_sym φ ha) hc) as hc'.
         unfold isConstruct_app in hc'. destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc'.
         destruct hd; try discriminate hc'. pose proof (decompose_app_inv eda). subst a.
         exact (deep_whne_tConstruct_False h). }
  1: { (* a fixpoint on an irrelevant argument *) intros Γ' u' w hΓ hu st. unfold ueq in hu.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hu) as (h0 & l0 & (hh & hl) & ->).
       depelim hh. match goal with hm : eq_mfixpoint _ mfix mfix' |- _ => rename hm into hmf end.
       destruct (ueq_unfold_fix φ hmf e) as (fn' & ef & _).
       destruct (All2_nth_error_Some _ _ hl e0) as (a' & ea' & ha).
       eapply deep_whred1_tFix_irrel; [exact ef|exact ea'| |exact st].
       unfold fix_relevance in *. now rw -(fix_recursive_inductive_ueq φ idx hmf). }
  1: { (* a relevant match on a neutral *) intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu.
       unfold whred1 in st. depelim st.
       - pose proof (hs := ueq_sym φ hu). unfold ueq in hs.
         destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & _) & ->).
         depelim hh. exact (deep_whne_tConstruct_False h).
       - pose proof (ic_relevance d). congruence.
       - pose proof (hs := ueq_sym φ hu). unfold ueq in hs.
         destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & _) & ->).
         depelim hh. exact (deep_whne_tCoFix_False h).
       - exact (IHh _ _ _ hΓ hu ltac:(eassumption)). }
  1: { (* an irrelevant match that does not reduce *) intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu.
       unfold whred1 in st. depelim st.
       - pose proof (ic_relevance d). congruence.
       - destruct (ueq_irrelevant_case d d0 e0 hu e1) as (_ & _ & _ & hc & hl & hr & _).
         pose proof (hC := uctx_app φ hΓ hc).
         match goal with H1 : normal_derivation _ (nj_type _ (ic_left d0) _ _),
           H2 : normal_derivation _ (nj_type _ (ic_right d0) _ _) |- _ =>
           destruct (IHh1 _ _ _ _ hC (uzig_of_ueq hl) H1) as [el _];
           destruct (IHh2 _ _ _ _ hC (uzig_of_ueq hr) H2) as [er _] end.
         match goal with he : normal_form_eqb _ _ _ = true |- _ =>
           pose proof (normal_form_eqb_trans _ _ _ _ el
             (normal_form_eqb_trans _ _ _ _ he (normal_form_eqb_sym _ _ _ er))) as e' end.
         congruence.
       - pose proof (ic_relevance d). congruence.
       - pose proof (ic_relevance d). congruence. }
  1: { (* an empty match *) intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu.
       match goal with hb : eq_branches _ [] _ |- _ => depelim hb end.
       unfold whred1 in st. depelim st.
       - match goal with hn : nth_error [] _ = Some _ |- _ => rw nth_error_nil in hn; discriminate hn end.
       - match goal with dd : irrelevant_case_data _ _ _ _ _ _ |- _ =>
           pose proof (ic_one_branch dd) as eb; discriminate eb end.
       - congruence.
       - congruence. }
  1: { (* a projection of a neutral *) intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu.
       unfold whred1 in st. depelim st.
       - pose proof (hs := ueq_sym φ hu). unfold ueq in hs.
         destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & _) & ->).
         depelim hh. exact (deep_whne_tCoFix_False h).
       - pose proof (hs := ueq_sym φ hu). unfold ueq in hs.
         destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hs) as (h0 & l0 & (hh & _) & ->).
         depelim hh. exact (deep_whne_tConstruct_False h).
       - exact (IHh _ _ _ hΓ hu ltac:(eassumption)). }
  1: { exact IHh. }
  1: { intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu. exact (deep_whred1_tSort st). }
  1: { intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu. exact (deep_whred1_tProd st). }
  1: { intros Γ' u' w hΓ hu st. unfold ueq in hu. depelim hu. exact (deep_whred1_tLambda st). }
  1: { intros Γ' u' w hΓ hu st. unfold ueq in hu.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hu) as (h0 & l0 & (hh & _) & ->).
       depelim hh. exact (deep_whred1_tInd st). }
  1: { intros Γ' u' w hΓ hu st. unfold ueq in hu.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hu) as (h0 & l0 & (hh & _) & ->).
       depelim hh. exact (deep_whred1_tConstruct st). }
  1: { intros Γ' u' w hΓ hu st. unfold ueq in hu.
       destruct (eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ hu) as (h0 & l0 & (hh & _) & ->).
       depelim hh. exact (deep_whred1_tCoFix st). }
  (* Typed reductions. *)
  1: { exact (IHh1, IHh2). }
  1: { exact (IHh1, IHh2). }
  (* Types. *)
  1: { (* the reduction phase *) intros Γ' B nB s' hΓ hz hB. destruct IHh1 as [gp hn].
       depelim hB.
       match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => depelim H end.
       match goal with r : normal_derivation _ (nj_red _ _ _), w : normal_derivation _ (nj_whnf _ _),
         ht : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
         exact (IHh2 _ _ _ _ hΓ (uzig_use hz gp hn hΓ r w) ht) end. }
  1: { exact (udet_type_sort e). }
  1: { exact (udet_type_prod e IHh1 IHh2). }
  1: { exact (udet_type_ind d e IHh). }
  1: { exact (udet_type_neutral (S := S) h1 e IHh2). }
  (* Terms. *)
  1: { exact (udet_normal_irrel IHh). }
  1: { exact (udet_normal_red IHh1 IHh2 IHh3 e). }
  1: { exact (udet_normal_sort IHh). }
  1: { exact (udet_normal_prod IHh1 IHh2 IHh3). }
  1: { exact (udet_normal_fun e IHh1 IHh2 IHh3). }
  1: { exact (udet_normal_ind d IHh1 IHh2). }
  1: { exact (udet_normal_construct d e IHh1 IHh2). }
  1: { exact (udet_normal_record d IHh1 IHh2). }
  1: { exact (udet_normal_cofix e d e0 IHh1 IHh2 IHh3). }
  1: { exact (udet_normal_neutral y e h2 IHh1 IHh2). }
  (* Spines. *)
  1: { exact udet_spine_nil. }
  1: { exact (udet_spine_cons IHh1 IHh2 IHh3). }
  1: { exact (udet_spine_let h IHh). }
  1: { exact (udet_spine_step h1 h2 IHh1 IHh2). }
  (* Neutrals. *)
  1: { exact (udet_neutral_rel (s := s) e). }
  1: { exact (udet_neutral_const (s := s) d). }
  1: { exact (udet_neutral_app (S := S) e IHh2 IHh3 IHh4 IHh5). }
  1: { exact (udet_neutral_proj (sf := sf) d IHh2 IHh4). }
  1: { exact (udet_neutral_case (si := si) (T := T) d e IHh2 IHh3 IHh4 IHh5 IHh7). }
  1: { exact (udet_neutral_case_irrel (T := T) d e IHh1 IHh2 IHh3 IHh4 IHh5 IHh6 IHh7). }
  1: { exact (udet_neutral_case_empty (T := T) d e0 IHh1 IHh2 IHh3 IHh4). }
  1: { exact (udet_neutral_fix (s := s) e IHh2 IHh3). }
  1: { exact (udet_neutral_red (s := s) IHh1 IHh2). }
  (* Contexts, branches and mutual blocks. *)
  1: { exact udet_context_nil. }
  1: { exact (udet_context_assum IHh1 IHh2). }
  1: { exact (udet_context_def IHh1 IHh2 IHh3). }
  1: { exact udet_branches_nil. }
  1: { exact (udet_branches_cons IHh1 IHh2 IHh3 IHh4). }
  1: { exact udet_mfix_nil. }
  1: { exact (udet_mfix_cons IHh1 IHh2 IHh3). }
Qed.


(** ** Corollaries *)

(** Types equal up to universes, in contexts equal up to universes, have
    normal forms that are equal as normal forms. *)
Corollary deep_type_ueq {Γ Γ' A A' nA nA' s s'} : uctx φ Γ Γ' -> ue A A' ->
  deep_type Σ Γ A nA s -> deep_type Σ Γ' A' nA' s' ->
  (normal_form_eqb Σ nA nA' = true) × (normal_sort_eqb Σ s s' = true).
Proof.
  intros hΓ hA h h'. exact (normal_derivation_udet _ h _ _ _ _ hΓ (uzig_of_ueq hA) h').
Qed.

(** The same for terms, at types equal up to universes. *)
Corollary deep_normal_ueq {Γ Γ' t t' A A' n n' nA nA' s s'} : uctx φ Γ Γ' -> ue t t' -> ue A A' ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ' t' n' A' nA' s' ->
  (normal_form_eqb Σ n n' = true) × (normal_form_eqb Σ nA nA' = true) × (normal_sort_eqb Σ s s' = true).
Proof.
  intros hΓ ht hA h h'. exact ((normal_derivation_udet _ h).1 _ _ _ _ _ _ hΓ ht (uzig_of_ueq hA) h').
Qed.

End UDet.
