(* Distributed under the terms of the MIT license. *)
(** * Transport of a block's model along a normalization of its fields
    (item 3, option N-B, part (iv))

    Two blocks [md] and [md'] at the same name [kn] that differ only in the
    TYPES of their constructor arguments, the types denoting the same sets
    at every environment the telescope's earlier values reach ([teqv]), have
    the same model: a realized model of [(kn, md') :: rest] is one of
    [(kn, md) :: rest], at the same interpretation.  The only syntactic
    reading of a field the model makes is the recognition of recursive
    arguments ([rec_ih], [ni_recarg]); so a field whose type changes must not
    be one in [md] ([nb_nonrec]).

    This is what the normalizing gate arm uses: [md'] is the block whose
    fields are the certified reducts of the fields of [md]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedEnvCons ModelNestedNewInd ModelNestedTauCert.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpNormPass ModelRealizedEnvironment.

(** ** The relation between the two blocks (syntactic part) *)

(** A field that is not a recursive argument of the block [kn], as the
    model recognises them. *)
Definition nb_nonrec (kn : kername) (ty : term) : Prop :=
  forall Δd ind' u' args' s', FixShape.decompose_prods ty sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) <> kn.

Definition nb_arg (kn : kername) (d d' : context_decl) : Prop :=
  d.(decl_body) = d'.(decl_body) /\ (d' = d \/ nb_nonrec kn d.(decl_type)).

Record nb_ctor (kn : kername) (c c' : constructor_body) : Prop := {
  nbc_indices : c'.(cstr_indices) = c.(cstr_indices);
  nbc_args : Forall2 (nb_arg kn) c.(cstr_args) c'.(cstr_args) }.

Record nb_body (kn : kername) (b b' : one_inductive_body) : Prop := {
  nbb_sort : b'.(ind_sort) = b.(ind_sort);
  nbb_indices : b'.(ind_indices) = b.(ind_indices);
  nbb_kelim : b'.(ind_kelim) = b.(ind_kelim);
  nbb_rel : b'.(ind_relevance) = b.(ind_relevance);
  nbb_projs : b.(ind_projs) = [];
  nbb_ctors : Forall2 (nb_ctor kn) b.(ind_ctors) b'.(ind_ctors) }.

Record nb_block (kn : kername) (md md' : mutual_inductive_body) : Prop := {
  nbk_params : md'.(ind_params) = md.(ind_params);
  nbk_npars : md'.(ind_npars) = md.(ind_npars);
  nbk_univs : md'.(ind_universes) = md.(ind_universes);
  nbk_bodies : Forall2 (nb_body kn) md.(ind_bodies) md'.(ind_bodies) }.

Lemma bodies_assumptions (T T' : list context_decl) :
  map decl_body T = map decl_body T' -> context_assumptions T = context_assumptions T'.
Proof.
  induction T as [|d T IH] in T' |- *; destruct T' as [|d' T']; cbn; try discriminate; [reflexivity|].
  intros [= e1 e2]. rw e1. destruct (decl_body d'); [exact (IH _ e2)|f_equal; exact (IH _ e2)].
Qed.

Lemma nb_args_bodies kn Δ Δ' : Forall2 (nb_arg kn) Δ Δ' -> map decl_body Δ = map decl_body Δ'.
Proof. intros h. induction h as [|d d' Δ Δ' hd _ IH]; cbn; [reflexivity|]. f_equal; [exact (proj1 hd)|exact IH]. Qed.

Lemma nb_ctor_facts kn c c' : nb_ctor kn c c' ->
  [/\ map decl_body (List.rev c.(cstr_args)) = map decl_body (List.rev c'.(cstr_args)),
      context_assumptions c'.(cstr_args) = context_assumptions c.(cstr_args),
      #|c'.(cstr_args)| = #|c.(cstr_args)| & c'.(cstr_indices) = c.(cstr_indices)].
Proof.
  intros [hi ha]. have e := nb_args_bodies _ _ _ ha. split.
  - rw !map_rev. now f_equal.
  - symmetry. exact (bodies_assumptions _ _ e).
  - have el := f_equal (@List.length _) e. rw !length_map in el. now symmetry.
  - exact hi.
Qed.

Lemma Forall2_nth_l {A B} (R : A -> B -> Prop) l l' n a : Forall2 R l l' -> nth_error l n = Some a ->
  exists b, nth_error l' n = Some b /\ R a b.
Proof.
  intros h. induction h as [|x y l l' hxy _ IH] in n |- *; destruct n; cbn; try discriminate.
  - intros [= <-]. now exists y.
  - apply IH.
Qed.

Lemma Forall2_nth_r {A B} (R : A -> B -> Prop) l l' n b : Forall2 R l l' -> nth_error l' n = Some b ->
  exists a, nth_error l n = Some a /\ R a b.
Proof.
  intros h. induction h as [|x y l l' hxy _ IH] in n |- *; destruct n; cbn; try discriminate.
  - intros [= <-]. now exists x.
  - apply IH.
Qed.

(** ** The normalization pass produces related blocks

    [mvp_norm_block] ([NestedMvpNormPass.v]) changes only the types of
    assumption fields, and a changed field has a head that is not the
    block ([mvp_nonrecb]). *)
Lemma mvp_nonrecb_nb kn ty : mvp_nonrecb kn ty -> nb_nonrec kn ty.
Proof.
  unfold mvp_nonrecb, nb_nonrec. intros h Δd ind' u' args' s' e. rw e in h. cbn in h.
  intros <-. now rw eqb_refl in h.
Qed.

Lemma mvp_norm_nb_block lk ncs kn md md' : mvp_norm_block lk ncs kn md = Some md' -> nb_block kn md md'.
Proof.
  intros hn. destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [[_ e2 _ e4] [e5 _ e7 _ _]].
  split; [exact e4|exact e2|exact e5|].
  eapply Forall2_impl; [exact (mvp_omapi_Forall2 _ _ _ _ e7)|].
  intros b b' [i hb]. destruct (mvp_norm_body_inv _ _ _ _ _ _ _ hb) as [cs' [hcs [hp ->]]].
  split; cbn; try reflexivity; [exact hp|].
  eapply Forall2_impl; [exact (mvp_omap_Forall2 _ _ _ hcs)|].
  intros c c'. unfold mvp_norm_ctor.
  destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate]. intros [= <-].
  split; cbn; [reflexivity|].
  eapply Forall2_impl; [exact (mvp_omap_Forall2 _ _ _ ha)|].
  intros d d' hd. destruct (mvp_norm_decl_inv _ _ _ _ _ hd) as [t' [_ [ed [ed' hnr]]]].
  split.
  - rw ed ed'. reflexivity.
  - destruct hnr as [->|hnr]; [left; rw ed'; exact (eq_sym ed)|right; exact (mvp_nonrecb_nb _ _ hnr)].
Qed.

(** The fields of a block the pass accepts are assumptions. *)
Lemma mvp_norm_args_assumptions lk ncs kn md md' : mvp_norm_block lk ncs kn md = Some md' ->
  forall i b k c, nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  Forall (fun d => d.(decl_body) = None) c.(cstr_args).
Proof.
  intros hn i b k c hb hc. destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [_ [_ _ e7 _ _]].
  destruct (proj2 (mvp_omapi_nth _ _ _ _ e7) _ _ hb) as [b' [_ hbb]].
  destruct (mvp_norm_body_inv _ _ _ _ _ _ _ hbb) as [cs' [hcs _]].
  destruct (All2_nth_error_Some _ _ (mvp_omap_All2 _ _ _ hcs) hc) as [c' [_ hcc]].
  move: hcc. unfold mvp_norm_ctor.
  destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate]. intros _.
  have h2 := mvp_omap_Forall2 _ _ _ ha. clear -h2.
  induction h2 as [|d d' l l' hd _ IH]; constructor; [|exact IH].
  destruct (mvp_norm_decl_inv _ _ _ _ _ hd) as [t' [_ [ed _]]]. now rw ed.
Qed.

Module ModelNestedNormBlock (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCert.ModelNestedTauCert Z C.
Import L.
Set Default Goal Selector "!".

(** ** Telescopes with equal denotations *)

Section Tele.
Context (g : genv) (v : valuation).

(** The types of [T] and [T'] denote the same sets, at the environments
    the values of [T] reach. *)
Fixpoint teqv (T T' : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T, T' with
  | d :: T, d' :: T' =>
    match d.(decl_body) with
    | Some b => teqv T T' (scons (interp g v γ b) γ)
    | None => interp g v γ d.(decl_type) ≡ interp g v γ d'.(decl_type) ∧
              (∀ a ∈ interp g v γ d.(decl_type), teqv T T' (scons a γ))
    end
  | _, _ => TrueS
  end.

Lemma tenv_bodies T T' γ bs : map decl_body T = map decl_body T' -> tenv g v T γ bs = tenv g v T' γ bs.
Proof.
  induction T as [|d T IH] in T', γ, bs |- *; destruct T' as [|d' T']; cbn; try discriminate; [reflexivity|].
  intros [= e1 e2]. rw -e1. destruct (decl_body d); apply IH; exact e2.
Qed.

Lemma teqv_tsat_fwd T T' γ bs : map decl_body T = map decl_body T' -> teqv T T' γ ->
  tsat g v T γ bs -> tsat g v T' γ bs.
Proof.
  induction T as [|d T IH] in T', γ, bs |- *; destruct T' as [|d' T']; cbn; try discriminate; [intros _ _ h; exact h|].
  intros [= e1 e2]. rw -e1. destruct (decl_body d) as [b|].
  - intros he. exact (IH _ _ _ e2 he).
  - intros [et he] [h1 h2]. split.
    + exact (transpS (fun X => hd ∅ bs ∈ X) et h1).
    + exact (IH _ _ _ e2 (he _ h1) h2).
Qed.

Lemma teqv_tsat_bwd T T' γ bs : map decl_body T = map decl_body T' -> teqv T T' γ ->
  tsat g v T' γ bs -> tsat g v T γ bs.
Proof.
  induction T as [|d T IH] in T', γ, bs |- *; destruct T' as [|d' T']; cbn; try discriminate; [intros _ _ h; exact h|].
  intros [= e1 e2]. rw -e1. destruct (decl_body d) as [b|].
  - intros he. exact (IH _ _ _ e2 he).
  - intros [et he] [h1 h2].
    pose proof (h1' := transpS (fun X => hd ∅ bs ∈ X) (sym et) h1). split; [exact h1'|].
    exact (IH _ _ _ e2 (he _ h1') h2).
Qed.

Lemma teqv_tsmall n T T' γ : map decl_body T = map decl_body T' -> teqv T T' γ ->
  tsmall g v n T' γ -> tsmall g v n T γ.
Proof.
  induction T as [|d T IH] in T', γ |- *; destruct T' as [|d' T']; cbn; try discriminate; [intros _ _ h; exact h|].
  intros [= e1 e2]. rw -e1. destruct (decl_body d) as [b|].
  - intros he. exact (IH _ _ e2 he).
  - intros [et he] [h1 h2]. split.
    + exact (transpS (fun X => X ∈ 𝕍 n) (sym et) h1).
    + intros a ha. apply (IH _ _ e2 (he a ha)). apply h2. exact (transpS (fun X => a ∈ X) et ha).
Qed.

Lemma teqv_tset T T' γ : map decl_body T = map decl_body T' -> teqv T T' γ ->
  tset g v T γ ≡ tset g v T' γ.
Proof.
  intros e he. have ea := bodies_assumptions _ _ e.
  apply ZFext; intros x hx; apply in_tset in hx; apply in_tset;
    destruct hx as [bs [h1 [h2 h3]]]; exists bs; split; try exact h1; split.
  - rw -ea. exact h2.
  - exact (teqv_tsat_fwd _ _ _ _ e he h3).
  - rw ea. exact h2.
  - exact (teqv_tsat_bwd _ _ _ _ e he h3).
Qed.

End Tele.

(** ** Telescopes whose types are equal in the model, field by field

    The form a typed conversion gives: the [q]-th types are equal at every
    environment that satisfies the context the [q]-th type of [T] is typed
    in. *)
Section Tele2.
Context (g : genv) (w : valuation).

Fixpoint tele_ceqv (Γ : context) (T T' : list context_decl) : SProp :=
  match T, T' with
  | d :: T, d' :: T' =>
    (forall γ, sat_ctx g w γ Γ -> interp g w γ d.(decl_type) ≡ interp g w γ d'.(decl_type)) ∧
    tele_ceqv (d :: Γ) T T'
  | _, _ => TrueS
  end.

Lemma tele_ceqv_teqv T T' Γ γ : Forall (fun d => d.(decl_body) = None) T ->
  sat_ctx g w γ Γ -> tele_ceqv Γ T T' -> teqv g w T T' γ.
Proof.
  intros ha. induction ha as [|d T hd _ IH] in T', Γ, γ |- *; destruct T' as [|d' T']; cbn;
    try (intros; exact ttS).
  rw hd. intros hγ [h1 h2]. split; [exact (h1 γ hγ)|].
  intros a ha'. apply (IH T' (d :: Γ)); [|exact h2].
  split; [exact hγ|split; [exact ha'|rw hd; exact ttS]].
Qed.

Lemma sat_ass_ctx Δ E : Forall (fun d => d.(decl_body) = None) Δ -> sat_ass g w E Δ -> sat_ctx g w E Δ.
Proof.
  intros ha. induction ha as [|d Δ hd _ IH] in E |- *; cbn; [intros; exact ttS|].
  rw hd. intros [h1 h2]. split; [exact (IH _ h1)|split; [exact h2|exact ttS]].
Qed.

End Tele2.

Lemma mapi_rec_eqS_two {A} (f f' : nat -> A -> ZFSet) l l' n : #|l| = #|l'| ->
  (forall k a a', nth_error l k = Some a -> nth_error l' k = Some a' -> f (n + k) a ≡ f' (n + k) a') ->
  mapi_rec f l n ≡ mapi_rec f' l' n.
Proof.
  induction l as [|a l IH] in l', n |- *; destruct l' as [|a' l']; cbn; try discriminate; [reflexivity|].
  intros [= el] h. refine (fequal2 (fun x y => x :: y) _ _).
  - specialize (h 0 a a' eq_refl eq_refl). now rw Nat.add_0_r in h.
  - apply IH; [exact el|]. intros k b b' hk hk'. specialize (h (S k) b b' hk hk'). now rw Nat.add_succ_r in h.
Qed.

(** ** The transport *)

Section Transport.
Context {cf : checker_flags}.
Context (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (kn : kername).
Context (md md' : mutual_inductive_body) (g0 g : genv).

Abbreviation Σr := (mk_global_env univs rest retro).
Abbreviation Σc := (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro).
Abbreviation Σn := (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro).

Context (wfr : wf Σr) (fkn : fresh_global kn rest).
Context (modeled0 : realized_env_model Σr g0) (modeled : realized_env_model Σn g).
Context (agree : genv_agree (fun c => negb (kn == c)) g g0).
Context (hud : on_udecl univs md.(ind_universes)) (mono : md.(ind_universes) = Monomorphic_ctx).
Context (rel : nb_block kn md md').
Context (hnov : md.(ind_variance) = None).
Context (cls : closedu_mindb md) (cls' : closedu_mindb md').
Context (clo : forall i b, nth_error md.(ind_bodies) i = Some b -> ind_closed (declared_name Σc) md b).
(** The semantic hypothesis: the constructor telescopes of the two blocks
    denote the same sets, at parameters that fit. *)
Context (heq : forall w pv i b b' k c c',
  satisfies w (global_ext_constraints (Σn, md.(ind_universes))) ->
  tsat g w (ptel md) junk pv ->
  nth_error md.(ind_bodies) i = Some b -> nth_error md'.(ind_bodies) i = Some b' ->
  nth_error b.(ind_ctors) k = Some c -> nth_error b'.(ind_ctors) k = Some c' ->
  teqv g w (ctel c) (ctel c') (penv g w md pv)).

Let hg : genv_ok g := rm_ok _ _ modeled.

Lemma nb_decl ind mdecl idecl : declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  mdecl = md /\ nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl.
Proof.
  intros [hdm hn] hm. rw hm in hdm.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]].
  - injection e as <-. split; [reflexivity|exact hn].
  - now elim hne.
Qed.

Lemma nb_decl' i b' : nth_error md'.(ind_bodies) i = Some b' ->
  declared_inductive Σn (mkInd kn i) md' b'.
Proof. intros hb. split; [|exact hb]. left. reflexivity. Qed.

Lemma nb_body_at i b : nth_error md.(ind_bodies) i = Some b ->
  exists b', nth_error md'.(ind_bodies) i = Some b' /\ nb_body kn b b'.
Proof. exact (Forall2_nth_l _ _ _ _ _ (nbk_bodies _ _ _ rel)). Qed.

Lemma nb_projs_nil i b : nth_error md.(ind_bodies) i = Some b -> b.(ind_projs) = [].
Proof. intros hb. destruct (nb_body_at _ _ hb) as [b' [_ rb]]. exact (nbb_projs _ _ _ rb). Qed.

Lemma nb_ctor_at b b' k c : nb_body kn b b' -> nth_error b.(ind_ctors) k = Some c ->
  exists c', nth_error b'.(ind_ctors) k = Some c' /\ nb_ctor kn c c'.
Proof. intros hb. exact (Forall2_nth_l _ _ _ _ _ (nbb_ctors _ _ _ hb)). Qed.

Lemma nb_ctor_at' b b' k c' : nb_body kn b b' -> nth_error b'.(ind_ctors) k = Some c' ->
  exists c, nth_error b.(ind_ctors) k = Some c /\ nb_ctor kn c c'.
Proof. intros hb. exact (Forall2_nth_r _ _ _ _ _ (nbb_ctors _ _ _ hb)). Qed.

Lemma nb_ptel : ptel md' = ptel md.
Proof. rw /ptel (nbk_params _ _ _ rel). reflexivity. Qed.

Lemma nb_penv w pv : penv g w md' pv = penv g w md pv.
Proof. rw /penv nb_ptel. reflexivity. Qed.

Lemma nb_pars_fit w args : pars_fit g md w args -> pars_fit g md' w args.
Proof. rw /pars_fit nb_ptel (nbk_npars _ _ _ rel). exact (fun h => h). Qed.

Lemma nb_pars_fit' w args : pars_fit g md' w args -> pars_fit g md w args.
Proof. rw /pars_fit nb_ptel (nbk_npars _ _ _ rel). exact (fun h => h). Qed.

Lemma nb_informative b b' : nb_body kn b b' -> ind_informative b' <-> ind_informative b.
Proof.
  intros hb. unfold ind_informative. rw (nbb_kelim _ _ _ hb).
  have h := nbb_ctors _ _ _ hb. split; (intros [hc|hk]; [left|right; exact hk]); intros e; apply hc.
  - rw e in h. now inversion h.
  - rw e in h. now inversion h.
Qed.

Lemma nb_sat_nil φ v : satisfies v (global_ext_constraints (Σc, φ)) ->
  satisfies (subst_instance_valuation [] v) (global_ext_constraints (Σn, md.(ind_universes))).
Proof.
  intros hv. refine (instance_valuation_satisfies Σc Σr φ md.(ind_universes) [] v wfr eq_refl hud _ hv).
  rw mono. reflexivity.
Qed.

Lemma nb_nil φ u : consistent_instance_ext (Σc, φ) md.(ind_universes) u -> u = [].
Proof. rw mono. cbn. destruct u; [reflexivity|discriminate]. Qed.

Lemma nb_ptel_closed : closedu_ctxb (ptel md).
Proof. rw /ptel closedu_ctxb_rev. exact (closedu_mindb_params md cls). Qed.

(** *** The carrier and the fitting of constructors *)

Section At.
Context (w : valuation) (pv : list ZFSet) (i : nat) (b b' : one_inductive_body).
Context (hw : satisfies w (global_ext_constraints (Σn, md.(ind_universes)))).
Context (hpv : tsat g w (ptel md) junk pv).
Context (hb : nth_error md.(ind_bodies) i = Some b) (hb' : nth_error md'.(ind_bodies) i = Some b').
Context (rb : nb_body kn b b').

Lemma nb_cindices c c' bs : nb_ctor kn c c' ->
  cindices g w md' c' pv bs = cindices g w md c pv bs.
Proof.
  intros rc. destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ e4].
  rw /cindices e4 nb_penv /ctel (tenv_bodies g w _ _ _ bs e1). reflexivity.
Qed.

Lemma nb_fits_fwd iv k bs : ctor_fits g w md b pv iv k bs -> ctor_fits g w md' b' pv iv k bs.
Proof.
  unfold ctor_fits. destruct (nth_error (ind_ctors b) k) as [c|] eqn:hc; [|intros []].
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]]. rw hc'.
  destruct (nb_ctor_facts _ _ _ rc) as [e1 e2 _ _].
  intros [h1 [h2 h3]]. split; [rw e2; exact h1|split].
  - rw nb_penv. exact (teqv_tsat_fwd g w _ _ _ _ e1 (heq w pv i b b' k c c' hw hpv hb hb' hc hc') h2).
  - rw (nb_cindices c c' bs rc). exact h3.
Qed.

Lemma nb_fits_bwd iv k bs : ctor_fits g w md' b' pv iv k bs -> ctor_fits g w md b pv iv k bs.
Proof.
  unfold ctor_fits. destruct (nth_error (ind_ctors b') k) as [c'|] eqn:hc'; [|intros []].
  destruct (nb_ctor_at' _ _ _ _ rb hc') as [c [hc rc]]. rw hc.
  destruct (nb_ctor_facts _ _ _ rc) as [e1 e2 _ _].
  intros [h1 [h2 h3]]. split; [rw -e2; exact h1|split].
  - rw nb_penv in h2. exact (teqv_tsat_bwd g w _ _ _ _ e1 (heq w pv i b b' k c c' hw hpv hb hb' hc hc') h2).
  - rw -(nb_cindices c c' bs rc). exact h3.
Qed.

Lemma nb_carrier : ind_carrier g w md b pv ≡ ind_carrier g w md' b' pv.
Proof.
  unfold ind_carrier. rw (nbb_sort _ _ _ rb).
  destruct (Sort.is_propositional (ind_sort b)); [reflexivity|].
  apply fequal. unfold mapi. apply mapi_rec_eqS_two.
  - exact (Forall2_length (nbb_ctors _ _ _ rb)).
  - intros k c c' hc hc'. cbn.
    destruct (nb_ctor_at _ _ _ _ rb hc) as [c2 [hc2 rc]]. rw hc' in hc2. injection hc2 as <-.
    destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ _].
    refine (fequal (fun X => repl X _) _). rw nb_penv.
    exact (teqv_tset g w _ _ _ e1 (heq w pv i b b' k c c' hw hpv hb hb' hc hc')).
Qed.

Lemma nb_ctor_val k bs : ctor_val b' k bs = ctor_val b k bs.
Proof. rw /ctor_val (nbb_sort _ _ _ rb). reflexivity. Qed.

End At.

Lemma nb_ind_sem u v args i b b' :
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σn, md.(ind_universes))) ->
  pars_fit g md (subst_instance_valuation u v) args ->
  nth_error md.(ind_bodies) i = Some b -> nth_error md'.(ind_bodies) i = Some b' -> nb_body kn b b' ->
  ind_sem g md b u v args ≡ ind_sem g md' b' u v args.
Proof.
  intros hw hf hb hb' rb. unfold ind_sem. cbn zeta. rw (nbk_npars _ _ _ rel).
  pose proof (hpv := sndS hf).
  apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 [k [bs [h2 h3]]]]; split.
  - exact (transpS (fun X => x ∈ X) (nb_carrier _ _ i b b' hw hpv hb hb' rb) h1).
  - exists k, bs. split; [rw (nb_ctor_val b b' rb); exact h2|].
    exact (nb_fits_fwd _ _ i b b' hw hpv hb hb' rb _ _ _ h3).
  - exact (transpS (fun X => x ∈ X) (sym (nb_carrier _ _ i b b' hw hpv hb hb' rb)) h1).
  - exists k, bs. split; [rw -(nb_ctor_val b b' rb); exact h2|].
    exact (nb_fits_bwd _ _ i b b' hw hpv hb hb' rb _ _ _ h3).
Qed.

(** *** The eighteen fields *)

Ltac nb_open hd hm i b b' hb hb' rb :=
  destruct (nb_decl _ _ _ hd hm) as [-> hb]; cbn in hm, hb; subst;
  destruct (nb_body_at _ _ hb) as [b' [hb' rb]].

Lemma nb_ni_ind : forall φ ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_informative idecl ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σc, φ)) ->
  pars_fit g mdecl (subst_instance_valuation u v) args ->
  Box (g.(g_ind) ind u v args ≡ ind_sem g mdecl idecl u v args).
Proof.
  intros φ [m i] mdecl b u v args hd hm hinf hu hv hf.
  nb_open hd hm i b b' hb hb' rb.
  have eu := nb_nil _ _ hu. subst u.
  have hu' : consistent_instance_ext (Σn, φ) md'.(ind_universes) [].
  { rw (nbk_univs _ _ _ rel). exact hu. }
  pose proof (hf' := nb_pars_fit _ _ hf).
  destruct (rm_ind _ _ modeled φ (mkInd kn i) md' b' [] v args (nb_decl' i b' hb')
              (proj2 (nb_informative _ _ rb) hinf) hu' hv hf') as [h].
  constructor. exact (trans h (sym (nb_ind_sem [] v args i b b' (nb_sat_nil φ v hv) hf hb hb' rb))).
Qed.

Lemma nb_ni_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  ind_informative idecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  x ∈ g.(g_ind) ind u v args ->
  Box (pars_fit g mdecl (subst_instance_valuation u v) args ∧
       x ∈ ind_sem g mdecl idecl u v args ∧ projs_ok idecl x).
Proof.
  intros φ [m i] mdecl b u v args x hd hm hinf hv hx.
  nb_open hd hm i b b' hb hb' rb.
  destruct (rm_sub _ _ modeled φ (mkInd kn i) md' b' u v args x (nb_decl' i b' hb')
              (proj2 (nb_informative _ _ rb) hinf) hv hx) as [h].
  constructor. destruct h as [hf'' [hx' _]]. pose proof (hf' := nb_pars_fit' _ _ hf'').
  split; [exact hf'|split].
  - pose proof (hf0 := pars_fit_inst g md v u [] args hg nb_ptel_closed hf').
    have hbc := closedu_mindb_body md i b cls hb.
    have hbc' := closedu_mindb_body md' i b' cls' hb'.
    pose proof (h1 := transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ args
             (closedu_ind_agree2 g v u [] md' b' hg (closedu_mindb_params md' cls') hbc')) hx').
    pose proof (h2 := transpS (fun X => x ∈ X)
             (sym (nb_ind_sem [] v args i b b' (nb_sat_nil φ v hv) hf0 hb hb' rb)) h1).
    exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ args
             (closedu_ind_agree2 g v [] u md b hg (closedu_mindb_params md cls) hbc)) h2).
  - apply projs_ok_nil. exact (nbb_projs _ _ _ rb).
Qed.

Lemma nb_ni_empty : forall ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ~ ind_informative idecl ->
  pars_fit g mdecl (subst_instance_valuation u v) args ->
  Box (g.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros [m i] mdecl b u v args hd hm hinf hf.
  nb_open hd hm i b b' hb hb' rb.
  pose proof (hf' := nb_pars_fit _ _ hf).
  have hinf' : ~ ind_informative b' by intros h; apply hinf; exact (proj1 (nb_informative _ _ rb) h).
  pose proof (h := rm_empty _ _ modeled (mkInd kn i) md' b' u v args (nb_decl' i b' hb') hinf' hf').
  rw (nbb_sort _ _ _ rb) in h. exact h.
Qed.

Lemma nb_ni_noctors : forall ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  idecl.(ind_ctors) = [] -> x ∈ g.(g_ind) ind u v args -> Box FalseS.
Proof.
  intros [m i] mdecl b u v args x hd hm hc hx.
  nb_open hd hm i b b' hb hb' rb.
  have hc' : b'.(ind_ctors) = [].
  { have h := nbb_ctors _ _ _ rb. rw hc in h. now inversion h. }
  exact (rm_noctors _ _ modeled (mkInd kn i) md' b' u v args x (nb_decl' i b' hb') hc' hx).
Qed.

Lemma nb_ni_ctor : forall ind k mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
Proof.
  intros [m i] k mdecl b u v args hd hm.
  nb_open hd hm i b b' hb hb' rb.
  pose proof (h := rm_ctor _ _ modeled (mkInd kn i) k md' b' u v args (nb_decl' i b' hb')).
  rw /ctor_sem (nb_ctor_val b b' rb) (nbk_npars _ _ _ rel) in h. exact h.
Qed.

Lemma nb_branch_sem b b' k u v pv cv : nb_body kn b b' ->
  branch_sem g md' b' k u v pv cv = branch_sem g md b k u v pv cv.
Proof.
  intros rb. unfold branch_sem.
  destruct (nth_error (ind_ctors b) k) as [c|] eqn:hc.
  - destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]]. rw hc'. cbn zeta.
    destruct (nb_ctor_facts _ _ _ rc) as [e1 e2 e3 _].
    rw e2 e3 nb_penv /branch_bs (nbb_sort _ _ _ rb). apply map_ext. intros n.
    rw /ctel (tenv_bodies g _ _ _ _ _ e1). reflexivity.
  - destruct (nth_error (ind_ctors b') k) as [c'|] eqn:hc'; [|reflexivity].
    destruct (nb_ctor_at' _ _ _ _ rb hc') as [c [hc2 _]]. rw hc in hc2. discriminate.
Qed.

Lemma nb_ni_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv).
Proof.
  intros [m i] k mdecl b u v pv cv hd hm.
  nb_open hd hm i b b' hb hb' rb.
  pose proof (h := rm_branch _ _ modeled (mkInd kn i) k md' b' u v pv cv (nb_decl' i b' hb')).
  rw (nb_branch_sem b b' k u v pv cv rb) in h. exact h.
Qed.

Lemma nb_ni_closed : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_closed (declared_name Σc) mdecl idecl.
Proof.
  intros [m i] mdecl b hd hm. destruct (nb_decl _ _ _ hd hm) as [-> hb]. exact (clo _ _ hb).
Qed.

Lemma nb_ni_udecl : forall mdecl, declared_minductive Σc kn mdecl ->
  on_udecl Σc.(universes) mdecl.(ind_universes).
Proof.
  intros mdecl hdm.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. exact hud.
Qed.

Lemma nb_ni_small : forall ind mdecl idecl k cdecl v pv,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat g v (ptel mdecl) junk pv ->
  Box (tsmall g v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv g v mdecl pv)).
Proof.
  intros [m i] mdecl b k c v pv hd hm hc hv hprop hl hpv.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ _].
  have hv' : satisfies v (global_ext_constraints (Σn, md'.(ind_universes))) by rw (nbk_univs _ _ _ rel).
  have hprop' : Sort.is_propositional b'.(ind_sort) = false by rw (nbb_sort _ _ _ rb).
  have hl' : #|pv| = context_assumptions md'.(ind_params) by rw (nbk_params _ _ _ rel).
  assert (hpv' : tsat g v (ptel md') junk pv) by (rw nb_ptel; exact hpv).
  destruct (rm_small _ _ modeled (mkInd kn i) md' b' k c' v pv (nb_decl' i b' hb') hc' hv' hprop' hl' hpv') as [h].
  constructor. rw (nbb_sort _ _ _ rb) nb_penv in h.
  exact (teqv_tsmall g v _ _ _ _ e1 (heq v pv i b b' k c c' hv hpv hb hb' hc hc') h).
Qed.

Lemma nb_ni_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0.
Proof.
  intros [m i] mdecl b s k c hd hm hp hs hk hc.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  refine (rm_single_ctors _ _ modeled (mkInd kn i) md' b' s k c' (nb_decl' i b' hb') _ hs _ hc').
  - rw (nbb_sort _ _ _ rb). exact hp.
  - rw (nbb_kelim _ _ _ rb). exact hk.
Qed.

Lemma nb_ni_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat g v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
  Box (all_in (fun x => x ≡ ∅) bs).
Proof.
  intros [m i] mdecl b s c v pv bs hd hm hp hs hk hc hv hl hpv hbs hsat.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  destruct (nb_ctor_facts _ _ _ rc) as [e1 e2 _ _].
  refine (rm_single_args _ _ modeled (mkInd kn i) md' b' s c' v pv bs (nb_decl' i b' hb') _ hs _ hc' _ _ _ _ _).
  - rw (nbb_sort _ _ _ rb). exact hp.
  - rw (nbb_kelim _ _ _ rb). exact hk.
  - rw (nbk_univs _ _ _ rel). exact hv.
  - rw (nbk_params _ _ _ rel). exact hl.
  - rw nb_ptel. exact hpv.
  - rw e2. exact hbs.
  - rw nb_penv. exact (teqv_tsat_fwd g v _ _ _ _ e1 (heq v pv i b b' 0 c c' hv hpv hb hb' hc hc') hsat).
Qed.

Lemma nb_ni_irr : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort).
Proof.
  intros [m i] mdecl b hd hm hr.
  nb_open hd hm i b b' hb hb' rb.
  rw -(nbb_sort _ _ _ rb). apply (rm_irr _ _ modeled (mkInd kn i) md' b' (nb_decl' i b' hb')).
  rw (nbb_rel _ _ _ rb). exact hr.
Qed.

Lemma nb_ni_rec : forall φ mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
  declared_minductive Σc kn mdecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| -> rec_step g kn mdecl u v P ->
  forall j a x, x ∈ g.(g_ind) (mkInd kn j) u v a -> Box (P j a x).
Proof.
  intros φ mdecl u v P hdm hv hu hstep j a x hx.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. rw mono in hu. destruct u; [|discriminate]. clear hu.
  have hu' : #|@nil Universe.t| = #|abstract_instance md'.(ind_universes)|.
  { rw (nbk_univs _ _ _ rel) mono. reflexivity. }
  refine (rm_rec _ _ modeled φ kn md' [] v P _ hv hu' _ j a x hx); [left; reflexivity|].
  intros i b' k c' pv iv bs hb' hc' hl hpv hfit hih.
  destruct (Forall2_nth_r _ _ _ _ _ (nbk_bodies _ _ _ rel) hb') as [b [hb rb]].
  destruct (nb_ctor_at' _ _ _ _ rb hc') as [c [hc rc]].
  destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ _].
  rw nb_ptel in hpv. rw (nbk_npars _ _ _ rel) in hl.
  have hw := nb_sat_nil φ v hv.
  rw (nb_ctor_val b b' rb). apply (hstep i b k c pv iv bs hb hc hl hpv).
  - exact (nb_fits_bwd _ _ i b b' hw hpv hb hb' rb _ _ _ hfit).
  - intros q dd Δd ind' u' args' s' hq hbd hdec hind.
    destruct (Forall2_nth_l _ _ _ _ _ (nbc_args _ _ _ rc) hq) as [dd' [hq' [_ [->|hnr]]]].
    + pose proof (h := hih q dd Δd ind' u' args' s' hq' hbd hdec hind).
      rw nb_penv /ctel -(tenv_bodies g _ _ _ _ bs e1) in h. exact h.
    + elim (hnr _ _ _ _ _ hdec hind).
Qed.

Lemma nb_ni_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
  FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl.
Proof.
  intros [m i] mdecl b k c q dd Δd ind' u' args' s' hd hm hc hq hbd hdec hind.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  destruct (Forall2_nth_l _ _ _ _ _ (nbc_args _ _ _ rc) hq) as [dd' [hq' [_ [->|hnr]]]].
  - pose proof (h := rm_recarg _ _ modeled (mkInd kn i) md' b' k c' q dd Δd ind' u' args' s'
      (nb_decl' i b' hb') hc' hq' hbd hdec hind).
    rw /abstract_ind_instance (nbk_univs _ _ _ rel) in h. exact h.
  - elim (hnr _ _ _ _ _ hdec hind).
Qed.

Lemma nb_ni_idxcl : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  tclosed (declared_name Σc) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)).
Proof.
  intros [m i] mdecl b hd hm.
  nb_open hd hm i b b' hb hb' rb.
  pose proof (h := rm_idxcl _ _ modeled (mkInd kn i) md' b' (nb_decl' i b' hb')).
  rw (nbk_params _ _ _ rel) (nbb_indices _ _ _ rb) in h. exact h.
Qed.

Lemma nb_ni_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat g v (ptel mdecl) junk pv ->
  tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
  Box (tsat g v (List.rev idecl.(ind_indices)) (penv g v mdecl pv) (cindices g v mdecl cdecl pv bs)).
Proof.
  intros [m i] mdecl b k c v pv bs hd hm hc hv hl hpv hsat.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ _].
  have hv' : satisfies v (global_ext_constraints (Σn, md'.(ind_universes))) by rw (nbk_univs _ _ _ rel).
  have hl' : #|pv| = context_assumptions md'.(ind_params) by rw (nbk_params _ _ _ rel).
  assert (hpv' : tsat g v (ptel md') junk pv) by (rw nb_ptel; exact hpv).
  assert (hsat' : tsat g v (ctel c') (penv g v md' pv) bs).
  { rw nb_penv. exact (teqv_tsat_fwd g v _ _ _ _ e1 (heq v pv i b b' k c c' hv hpv hb hb' hc hc') hsat). }
  pose proof (h := rm_cidx _ _ modeled (mkInd kn i) md' b' k c' v pv bs (nb_decl' i b' hb') hc' hv' hl' hpv' hsat').
  rw (nbb_indices _ _ _ rb) nb_penv (nb_cindices v pv c c' bs rc) in h. exact h.
Qed.

Definition nb_new_ind_model : new_ind_model Σc g kn.
Proof.
  refine {| ni_ind := nb_ni_ind; ni_sub := nb_ni_sub; ni_empty := nb_ni_empty; ni_noctors := nb_ni_noctors;
            ni_ctor := nb_ni_ctor; ni_branch := nb_ni_branch; ni_closed := nb_ni_closed;
            ni_udecl := nb_ni_udecl; ni_small := nb_ni_small; ni_single_ctors := nb_ni_single_ctors;
            ni_single_args := nb_ni_single_args; ni_irr := nb_ni_irr; ni_rec := nb_ni_rec;
            ni_recarg := nb_ni_recarg; ni_idxcl := nb_ni_idxcl; ni_cidx := nb_ni_cidx |}.
  - intros [m i] mdecl b hd hm hp. destruct (nb_decl _ _ _ hd hm) as [-> hb]. elim hp. exact (nb_projs_nil _ _ hb).
  - intros [m i] mdecl b c v pv bs hd hm hp. destruct (nb_decl _ _ _ hd hm) as [-> hb]. elim hp. exact (nb_projs_nil _ _ hb).  - (* no variance on a nested block ([mvp_block_okb]) *)
    intros φ [m i] mdecl b vr u u' v args hd hm hvr. destruct (nb_decl _ _ _ hd hm) as [-> _].
    rewrite hnov in hvr. discriminate.
Defined.

(** The model of the normalized block is a model of the declared one. *)
Theorem nb_env_model_cons : realized_env_model Σc g.
Proof. exact (env_model_cons_ind univs retro kn md rest g0 g fkn modeled0 hg agree nb_new_ind_model). Qed.

End Transport.

(** ** Field-by-field equality from typed conversions

    The conversions the normalization pass certifies ([tconv_ctx], in the
    context of the declared fields) are equalities in a model of the
    environment they hold in. *)
Lemma tele_ceqv_snoc g w Γ T T' d d' : #|T| = #|T'| -> tele_ceqv g w Γ T T' ->
  (forall γ, sat_ctx g w γ (List.rev T ++ Γ) -> interp g w γ d.(decl_type) ≡ interp g w γ d'.(decl_type)) ->
  tele_ceqv g w Γ (T ++ [d]) (T' ++ [d']).
Proof.
  induction T as [|d0 T IH] in Γ, T' |- *; destruct T' as [|d0' T']; cbn; try discriminate.
  - intros _ _ h. split; [exact h|exact ttS].
  - intros [= e] [h1 h2] h. split; [exact h1|]. apply (IH _ _ e h2).
    intros γ hγ. apply h. rw -app_assoc. exact hγ.
Qed.

Lemma tconv_ctx_length {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ Δ Δ' :
  tconv_ctx Σ Γ Δ Δ' -> #|Δ| = #|Δ'|.
Proof. induction 1; cbn; congruence. Qed.

Lemma tconv_tele_ceqv {cf : checker_flags} (Σ : global_env) (g : genv) φ w Γ Δ Δ' :
  (forall Γ0 t u A, convSpec0 typing (Σ, φ) Γ0 t u A -> Pcm (Σ, φ) g Γ0 t u A) ->
  satisfies w (global_ext_constraints (Σ, φ)) ->
  tconv_ctx (Σ, φ) Γ Δ Δ' -> tele_ceqv g w Γ (List.rev Δ) (List.rev Δ').
Proof.
  intros snd hw. induction 1 as [|Δ Δ' na s A A' hc IH cv]; cbn; [exact ttS|].
  apply tele_ceqv_snoc; [rw !List.length_rev; exact (tconv_ctx_length _ _ _ _ hc)|exact IH|].
  intros γ hγ. rw rev_involutive in hγ. cbn.
  destruct (snd _ _ _ _ cv) as [h]. exact (sndS (h w γ hw hγ)).
Qed.

(** The transport from the field-by-field form, for blocks without let-ins. *)
Theorem nb_env_model_cons_tele {cf : checker_flags} univs retro rest kn md md' (g0 g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g0 ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro) g ->
  genv_agree (fun c => negb (kn == c)) g g0 ->
  on_udecl univs md.(ind_universes) -> md.(ind_universes) = Monomorphic_ctx ->
  nb_block kn md md' -> md.(ind_variance) = None -> closedu_mindb md -> closedu_mindb md' ->
  (forall i b, nth_error md.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)) md b) ->
  Forall (fun d => d.(decl_body) = None) md.(ind_params) ->
  (forall i b k c, nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
     Forall (fun d => d.(decl_body) = None) c.(cstr_args)) ->
  (forall w i b b' k c c',
     satisfies w (global_ext_constraints (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro, md.(ind_universes))) ->
     nth_error md.(ind_bodies) i = Some b -> nth_error md'.(ind_bodies) i = Some b' ->
     nth_error b.(ind_ctors) k = Some c -> nth_error b'.(ind_ctors) k = Some c' ->
     tele_ceqv g w md.(ind_params) (ctel c) (ctel c')) ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) g.
Proof.
  intros wfr fkn m0 m agree hud mono rel hnov cls cls' clo hpa hca htele.
  refine (nb_env_model_cons univs retro rest kn md md' g0 g wfr fkn m0 m agree hud mono rel hnov cls cls' clo _).
  intros w pv i b b' k c c' hw hpv hb hb' hc hc'.
  apply (tele_ceqv_teqv g w _ _ md.(ind_params)).
  - apply Forall_rev. exact (hca i b k c hb hc).
  - apply sat_ass_ctx; [exact hpa|]. exact (tsat_sat_ass g w _ _ _ hpv).
  - exact (htele w i b b' k c c' hw hb hb' hc hc').
Qed.

End ModelNestedNormBlock.
