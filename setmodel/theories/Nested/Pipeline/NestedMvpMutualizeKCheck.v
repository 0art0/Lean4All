(* Distributed under the terms of the MIT license. *)
(** * Run 78 (R1′, D77-2): the re-check of a kept block over Σ′

    Stage S2 of design K no longer transports typing derivations from Σrest
    to Σ′rest.  The renamed kept block [md'] is re-checked over Σ′rest by a
    decidable checker, [mvp_k_keptb], whose soundness gives obligation
    OBL-B, [on_inductive (pc := mvp_true_pc)] of [md'] over Σ′rest.

    The checker reuses the conversion-aware inference of the gate,
    [mvp_infer_cv] (NestedMvpConv.v), with any sound conversion oracle (the
    gate's late oracle [mvp_late_cve true] in the tests).  It does not infer
    the constructor types: those contain let-ins (row [type_Case] of the
    real block) and [mvp_infer_cv] has no rule for them.  Instead it checks
    the contexts one declaration at a time and the conclusion as a fully
    applied inductive node, and the product is rebuilt by the canonical
    formation lemmas of PCUICTelescopeType.v and PCUICConstructorType.v
    ([arity_on_type_rel], [cstr_canonical_typing]).

    The checks, per block [md'] over the lookup [lk0] of Σ′rest and the
    lookup [lka] of its arities environment:
    - parameters and, per body, parameters ,,, indices: [mvp_k_wflb] at [lk0];
    - per body: [ind_type] and [ind_type_sort] are the canonical arity of the
      parameters, indices and sort, the sort is universe-correct, its
      relevance is the body's, no projections, sort not [SProp];
    - per constructor: arguments over the parameters ([mvp_k_wflb] at
      [lka]), the indices against the lifted index telescope (whose own
      well-formedness is also checked), the conclusion inferred at the
      body's sort, [cstr_type] the canonical type, the arity count;
    - the block: number of parameters, [ind_npars_rec], variance.

    The sorts condition [ind_sorts] (a universe-constraint fact, unchanged by
    renaming) and nothing else is taken from the source block: it is a
    hypothesis of the generic soundness theorem.  Not read by any gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICTelescopeType
  PCUICConstructorType.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpConv NestedMvpMutualize NestedMvpMutualizePos.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.
Set Default Goal Selector "!".

Section KCheck.
Context (lk : kername -> option global_decl) {orc : mvp_orc}
  (cv : context -> Sort.t -> term -> term -> bool) (wfu : term -> bool).

Local Abbreviation inf := (mvp_infer_cv lk mvp_poly_inst cv).

(** A type at its recorded sort. *)
Definition mvp_k_tyb (Γ : context) (T : term) (s : Sort.t) : bool :=
  wfu T && match inf Γ T with Some (tSort s') => s' == s | _ => false end.

Definition mvp_k_declb (Γ : context) (d : context_decl) : bool :=
  (relevance_of_sort d.(decl_sort) == d.(decl_name).(binder_relevance)) &&
  mvp_k_tyb Γ d.(decl_type) d.(decl_sort) &&
  match d.(decl_body) with
  | None => true
  | Some b => wfu b && match inf Γ b with Some T => mvp_cmp_cv cv Γ d.(decl_sort) T d.(decl_type) | None => false end
  end.

(** A context over [Γ], innermost declaration first. *)
Fixpoint mvp_k_wflb (Γ : context) (Δ : context) : bool :=
  match Δ with
  | [] => true
  | d :: Δ' => mvp_k_wflb Γ Δ' && mvp_k_declb (Γ ,,, Δ') d
  end.

End KCheck.

(** ** Soundness of the context checks *)
Section KCheckSound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (lk : kername -> option global_decl)
  (hlk : forall k, lk k = lookup_env Σ.1 k) {orc : mvp_orc}
  {hup : mvp_up_sound (global_constraints Σ.1)}
  (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cv_sound Σ cv)
  (wfu : term -> bool) (hwfu : forall t, wfu t -> wf_universes Σ t).

Local Abbreviation inf := (mvp_infer_cv lk mvp_poly_inst cv).

Let hoki ud u : mvp_poly_inst ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u :=
  mvp_poly_inst_sound Σ ud u.

Let inf_sound t Γ T : inf Γ t = Some T -> wf_local Σ Γ -> wf_universes Σ t -> Σ ;;; Γ |- t : T :=
  mvp_infer_cv_sound lk mvp_poly_inst Σ wfΣ hlk hoki cv hcv t Γ T.

Lemma mvp_k_tyb_sound Γ T s : mvp_k_tyb lk cv wfu Γ T s -> wf_local Σ Γ -> Σ ;;; Γ |- T : tSort s.
Proof.
  unfold mvp_k_tyb; move=> /andP [hu hi]. move: hi.
  destruct (mvp_infer_cv lk mvp_poly_inst cv Γ T) as [T0|] eqn:e; [|by []].
  destruct T0; try by [].
  intros hs hw. apply eqb_eq in hs. subst. exact (inf_sound _ _ _ e hw (hwfu _ hu)).
Qed.

Lemma mvp_k_declb_sound Γ d : mvp_k_declb lk cv wfu Γ d -> wf_local Σ Γ -> wf_local Σ (Γ ,, d).
Proof.
  destruct d as [na [b|] T s]; rw /mvp_k_declb /=.
  - move=> /andP [/andP [hr ht] /andP [hub hb]] hw. apply eqb_eq in hr.
    have tT := mvp_k_tyb_sound _ _ _ ht hw.
    destruct (mvp_infer_cv lk mvp_poly_inst cv Γ b) as [Tb|] eqn:e; [|discriminate].
    have tb := mvp_cmp_cv_sound Σ cv hcv _ _ _ _ _ hb hw
      (inf_sound _ _ _ e hw (hwfu _ hub)) tT.
    apply (localenv_cons_def (na := na) hw). split; [exact tb|]. exists s. split; [exact tT|]. now split.
  - move=> /andP [/andP [hr ht] _] hw. apply eqb_eq in hr.
    have tT := mvp_k_tyb_sound _ _ _ ht hw.
    apply (localenv_cons_abs (na := na) hw). split; [exact tt|]. exists s. split; [exact tT|]. now split.
Qed.

Lemma mvp_k_wflb_sound Γ Δ : mvp_k_wflb lk cv wfu Γ Δ -> wf_local Σ Γ -> wf_local Σ (Γ ,,, Δ).
Proof.
  induction Δ as [|d Δ IH]; cbn; [easy|].
  move=> /andP [h1 h2] hw. exact (mvp_k_declb_sound _ _ h2 (IH h1 hw)).
Qed.

End KCheckSound.

Section KBlock.
Context {cf : checker_flags} {orc : mvp_orc}.
Context (lk0 lka : kername -> option global_decl) (cv0 cva : context -> Sort.t -> term -> term -> bool)
  (wfu : term -> bool) (kn : kername) (md : mutual_inductive_body).

(** The lifted index telescope a constructor's indices run along. *)
Definition mvp_k_itele (b : one_inductive_body) (c : constructor_body) : context :=
  List.rev (lift_context #|c.(cstr_args)| 0 b.(ind_indices)).

(** A constructor: syntactic shape decided, argument telescope, indices and
    conclusion re-checked in the arities environment ([lka], [cva]). *)
Definition mvp_k_ctorb (i : nat) (b : one_inductive_body) (c : constructor_body) : bool :=
  let pars := md.(ind_params) in
  let Γc := pars ,,, c.(cstr_args) in
  (context_assumptions c.(cstr_args) == c.(cstr_arity)) &&
  (c.(cstr_type) == cstr_canonical (abstract_ind_instance md) kn i pars c.(cstr_args)
                      c.(cstr_indices) b.(ind_sort)) &&
  mvp_k_wflb lka cva wfu [] Γc &&
  forallb wfu c.(cstr_indices) &&
  forallb (fun d => wfu d.(decl_type)) (mvp_k_itele b c) &&
  mvp_inst_check_cvi lka mvp_poly_inst cva Γc c.(cstr_indices) (mvp_k_itele b c) &&
  mvp_k_tyb lka cva wfu Γc (cstr_concl kn md i c) b.(ind_sort).

Definition mvp_k_bodyb (i : nat) (b : one_inductive_body) : bool :=
  let pars := md.(ind_params) in
  (b.(ind_type) == ind_arity pars b.(ind_indices) b.(ind_sort)) &&
  (b.(ind_type_sort) == ind_arity_sort pars b.(ind_indices) b.(ind_sort)) &&
  wfu (tSort b.(ind_sort)) &&
  (relevance_of_sort b.(ind_sort) == b.(ind_relevance)) &&
  ~~ Sort.is_sprop b.(ind_sort) &&
  match b.(ind_projs) with [] => true | _ => false end &&
  mvp_k_wflb lk0 cv0 wfu [] (pars ,,, b.(ind_indices)) &&
  forallb (mvp_k_ctorb i b) b.(ind_ctors).

Definition mvp_k_keptb : bool :=
  mvp_k_wflb lk0 cv0 wfu [] md.(ind_params) &&
  (context_assumptions md.(ind_params) == md.(ind_npars)) &&
  (md.(ind_npars_rec) <=? md.(ind_npars)) &&
  pcuic_inductive_variance_ok kn md &&
  forallb (fun x => mvp_k_bodyb x.1 x.2) (mapi pair md.(ind_bodies)).

End KBlock.

(** ** Soundness of the block check *)

Lemma mvp_k_forallb_impl {A} (p q : A -> bool) l : (forall x, p x -> q x) -> forallb p l -> forallb q l.
Proof.
  intros h. induction l as [|a l IH]; cbn; [done|]. move/andP => [ha hl]. now rw (h _ ha) (IH hl).
Qed.

Lemma mvp_k_forallb_mapi {A} (f : nat -> A -> bool) l i a :
  forallb (fun x => f x.1 x.2) (mapi pair l) -> nth_error l i = Some a -> f i a.
Proof.
  intros h0 e. have h := proj1 (forallb_forall _ _) h0.
  have hi : nth_error (mapi pair l) i = Some (i, a) by rw nth_error_mapi e.
  exact (h _ (nth_error_In _ _ hi)).
Qed.

Lemma mvp_k_alli {A} {P : nat -> A -> Type} (f : nat -> A -> bool) l n :
  (forall i a, nth_error l i = Some a -> f (n + i) a -> P (n + i) a) ->
  forallb (fun x => f x.1 x.2) (mapi_rec pair l n) -> Alli P n l.
Proof.
  elim: l n => [|a l IH] n h /=; [constructor|].
  move/andP => [ha hl]. constructor.
  - have h0 := h 0 a eq_refl. rw Nat.add_0_r in h0. exact (h0 ha).
  - apply IH; [|exact hl]. intros i x hx hf. have h1 := h (S i) x hx. rw Nat.add_succ_r in h1. exact (h1 hf).
Qed.

Section KBlockSound.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Instance mvp_k_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc).
Context {orc : mvp_orc} (Σ0 : global_env) (kn : kername) (md : mutual_inductive_body).
Let Σ : global_env_ext := (Σ0, md.(ind_universes)).
Let Σa := arities_env Σ kn md.
Context (wfΣ : wf Σ) (lk0 lka : kername -> option global_decl)
  (hlk0 : forall k, lk0 k = lookup_env Σ.1 k) (hlka : forall k, lka k = lookup_env Σa.1 k)
  {hup : mvp_up_sound (global_constraints Σ0)}
  (cv0 cva : context -> Sort.t -> term -> term -> bool) (hcv0 : mvp_cv_sound Σ cv0)
  (wfu : term -> bool) (hwfu0 : forall t, wfu t -> wf_universes Σ t)
  (hwfua : forall t, wfu t -> wf_universes Σa t).

Let hupa : mvp_up_sound (global_constraints Σa.1) := hup.
Let hupΣ : mvp_up_sound (global_constraints Σ.1) := hup.

Lemma mvp_k_wf_sort s : wfu (tSort s) -> wf_sort Σ s.
Proof.
  intros h. have hb : wf_sortb Σ s := hwfu0 _ h. move: hb.
  case: (@wf_sort_reflect _ Σ s) => [p _|_ //]; exact p.
Qed.

Lemma mvp_k_wflb0 Δ : mvp_k_wflb lk0 cv0 wfu [] Δ -> wf_local Σ Δ.
Proof.
  intros h. have hw := mvp_k_wflb_sound (hup := hupΣ) Σ wfΣ lk0 hlk0 cv0 hcv0 wfu hwfu0 [] Δ h localenv_nil.
  rw app_context_nil_l in hw. exact (hw _ _).
Qed.

(** The arities environment is well formed under the arity checks. *)
Lemma mvp_k_arities_body i b : mvp_k_bodyb lk0 lka cv0 cva wfu kn md i b ->
  on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body b).
Proof.
  unfold mvp_k_bodyb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [hty hts] hs] hrel] _] _] hwi] _].
  apply eqb_eq in hty, hts, hrel.
  have -> : arities_body b = arities_body (arity_body md.(ind_params) b.(ind_indices) b.(ind_sort) b.(ind_name)
                                (IntoAny) b.(ind_relevance)).
  { destruct b; cbn in *. now subst. }
  exact (on_ind_body_arity (mdecl := arities_decl md) wfΣ eq_refl (mvp_k_wflb0 _ hwi) (mvp_k_wf_sort _ hs) hrel).
Qed.

(** The arities environment of a checked block is well formed. *)
Lemma mvp_k_wfa : mvp_k_keptb lk0 lka cv0 cva wfu kn md ->
  fresh_global kn Σ0.(declarations) -> on_udecl Σ0.(universes) md.(ind_universes) -> wf Σa.
Proof.
  move=> /andP [/andP [/andP [/andP [hp hn] hr] hv] hb] f hud.
  have h := mvp_k_alli (P := fun i b => on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body b))
      _ _ 0 (fun i a _ => mvp_k_arities_body i a) hb.
  have hpar := mvp_k_wflb0 _ hp.
  apply eqb_eq in hn. apply Nat.leb_le in hr.
  have [hu hd] := wfΣ.
  unfold Σa, Σ in *. clear -h hpar hn hr hu hd f hud.
  destruct Σ0 as [u d r]; cbn in *.
  split; [exact hu|]. cbn. constructor; [exact hd|].
  constructor; [exact f|exact hud|]. cbn.
  constructor; cbn.
  - clear -h. induction h; cbn; constructor; [exact p|exact IHh].
  - exact hpar.
  - exact hn.
  - reflexivity.
  - exact hr.
  - left. apply arities_decl_idempotent.
Qed.

(** A checked constructor is well formed in the arities environment. *)
Lemma mvp_k_on_ctor (wfa : wf Σa) (hcva : mvp_cv_sound Σa cva) i b c :
  relevance_of_sort b.(ind_sort) = b.(ind_relevance) ->
  mvp_k_ctorb lka cva wfu kn md i b c ->
  on_constructor (lift_typing typing) Σ kn md i b b.(ind_indices) c
    (assumption_sorts c.(cstr_args)).
Proof.
  intros hrel. unfold mvp_k_ctorb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [ha hty] hw] hiw] htw] hci] hc].
  apply eqb_eq in ha, hty.
  have hwl : wf_local Σa (md.(ind_params) ,,, c.(cstr_args)).
  { have h := mvp_k_wflb_sound (hup := hupa) Σa wfa lka hlka cva hcva wfu hwfua [] _ hw localenv_nil.
    rw app_context_nil_l in h. exact (h _ _). }
  have hconc := mvp_k_tyb_sound (hup := hupa) Σa wfa lka hlka cva hcva wfu hwfua _ _ _ hc hwl.
  have hokia := @mvp_poly_inst_sound cf Σa.
  have hci' := mvp_inst_check_cvi_sound lka mvp_poly_inst (hup := hupa) Σa wfa hlka hokia cva hcva _ _ _ hci hwl
    (mvp_k_forallb_impl _ _ _ hwfua hiw) (mvp_k_forallb_impl _ _ _ (fun d => hwfua _) htw).
  constructor.
  - exact ha.
  - rw hty. reflexivity.
  - rw hty. split; [exact tt|].
    exists (it_sort_of_prod md.(ind_params) (it_sort_of_prod c.(cstr_args) b.(ind_sort))).
    split; [exact (cstr_canonical_typing wfa hwl (hconc _ _))|].
    cbn. constructor. split; [exact I|]. cbn. rw !relevance_it_sort_of_prod. exact hrel.
  - exact (sorts_local_ctx_of_wf_local _ hwl).
  - exact (hci' _ _).
  - exact I.
Qed.

(** The universe side condition of a body, with the constructor universes
    the checked argument telescopes carry. *)
Definition mvp_k_sorts_ok (b : one_inductive_body) :=
  check_ind_sorts Σ b.(ind_kelim) b.(ind_ctors)
    (map (fun c => assumption_sorts c.(cstr_args)) b.(ind_ctors)) md.(ind_finite) b.(ind_sort).

Lemma mvp_k_on_body (wfa : wf Σa) (hcva : mvp_cv_sound Σa cva) i b :
  mvp_k_bodyb lk0 lka cv0 cva wfu kn md i b -> mvp_k_sorts_ok b ->
  on_ind_body (lift_typing typing) Σ kn md i b.
Proof.
  intros hb hs. have ha := mvp_k_arities_body i b hb.
  move: hb. unfold mvp_k_bodyb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [hty hts] hsw] hrel] hsp] hpr] hwi] hcs].
  apply eqb_eq in hty, hts, hrel.
  refine {| ind_cunivs := map (fun c => assumption_sorts c.(cstr_args)) b.(ind_ctors);
            ind_sorts := hs; ind_relevance_compat := hrel |}.
  - rw hty. reflexivity.
  - rw hts. reflexivity.
  - destruct ha as [_ _ hA _ _ _ _ _]. exact hA.
  - unfold on_constructors. clear hs ha hty hts hpr.
    elim: (ind_ctors b) hcs => [|c l IH] /=; [constructor|].
    move/andP => [hc hl]. constructor; [exact (mvp_k_on_ctor wfa hcva i b c hrel hc)|exact (IH hl)].
  - move: hpr. case: (ind_projs b) => [_|//]. exact tt.
Qed.

Lemma mvp_k_on_inductive (wfa : wf Σa) (hcva : mvp_cv_sound Σa cva) :
  mvp_k_keptb lk0 lka cv0 cva wfu kn md ->
  (forall i b, nth_error md.(ind_bodies) i = Some b -> mvp_k_sorts_ok b) ->
  on_inductive (pc := mvp_true_pc) (lift_typing typing) Σ kn md.
Proof.
  move=> /andP [/andP [/andP [/andP [hp hn] hr] hv] hb] hs.
  apply eqb_eq in hn. apply Nat.leb_le in hr.
  constructor.
  - exact (mvp_k_alli _ _ 0 (fun i a hi h => mvp_k_on_body wfa hcva i a h (hs i a hi)) hb).
  - exact (mvp_k_wflb0 _ hp).
  - exact hn.
  - exact hv.
  - exact hr.
  - right. exact tt.
Qed.

End KBlockSound.

(** ** The universe side condition from the source block

    [check_ind_sorts] reads the constructor universes, the elimination data
    and (outside [SProp]) only the constraints of the environment; renaming
    keeps all of it, and the constructor universes of a well-formed block are
    the sorts of its argument assumptions. *)

Lemma mvp_k_sorts_local_ctx_eq {cf : checker_flags} {gc : GuardChecker} Σ Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us -> us = assumption_sorts Δ.
Proof.
  induction Δ as [|[na [b|] T s] Δ IH] in us |- *; destruct us as [|u us]; cbn; intros h;
    try (by []); try (by destruct h).
  - exact (IH _ h.1).
  - exact (IH _ h.1).
  - destruct h as [h1 [_ [e]]]. subst. by rw (IH _ h1).
Qed.

Lemma mvp_k_assumption_sorts_map g Δ : assumption_sorts (map_context g Δ) = assumption_sorts Δ.
Proof. induction Δ as [|[na [b|] T s] Δ IH]; cbn; [done|exact IH|by rw IH]. Qed.

Lemma mvp_k_sorts_transfer {cf : checker_flags} (Σ Σ' : global_env_ext) k ctors ctors' cus fin s :
  global_ext_constraints Σ = global_ext_constraints Σ' -> ~~ Sort.is_sprop s ->
  check_ind_sorts Σ k ctors cus fin s -> check_ind_sorts Σ' k ctors' cus fin s.
Proof.
  intros e nsp [h1 [h2]]. split; [exact h1|]. constructor.
  destruct s; cbn in *; try done; try exact h2. by rw -e.
Qed.

Lemma mvp_k_sorts_ok_of_source {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  (Σs Σ : global_env_ext) kn' md f :
  global_ext_constraints Σs = global_ext_constraints Σ ->
  on_inductive (pc := pc) (lift_typing typing) Σs kn' md ->
  forall i b', nth_error (mvp_rename_mib f md).(ind_bodies) i = Some b' -> ~~ Sort.is_sprop b'.(ind_sort) ->
  check_ind_sorts Σ b'.(ind_kelim) b'.(ind_ctors)
    (map (fun c => assumption_sorts c.(cstr_args)) b'.(ind_ctors)) (mvp_rename_mib f md).(ind_finite)
    b'.(ind_sort).
Proof.
  intros e onI i b' hin nsp. cbn in hin. rw nth_error_map in hin.
  destruct (nth_error md.(ind_bodies) i) as [b|] eqn:hi; cbn in hin; [|discriminate].
  injection hin as <-.
  have ob := nth_error_alli (k := 0) hi (onInductives onI).
  destruct ob as [_ _ _ cus hcs _ hs _].
  have ecus : cus = map (fun c => assumption_sorts c.(cstr_args)) b.(ind_ctors).
  { clear -hcs. induction hcs as [|c cu l l' oc _ IH]; cbn; [done|].
    destruct oc as [_ _ _ hc _ _ _]. by rw (mvp_k_sorts_local_ctx_eq _ _ _ _ hc) IH. }
  subst cus. cbn in *.
  have -> : map (fun c => assumption_sorts c.(cstr_args)) (map (rename_cstr f) b.(ind_ctors))
          = map (fun c => assumption_sorts c.(cstr_args)) b.(ind_ctors).
  { rw map_map. apply map_ext => c. exact (mvp_k_assumption_sorts_map _ _). }
  exact (mvp_k_sorts_transfer _ _ _ _ _ _ _ _ e nsp hs).
Qed.
