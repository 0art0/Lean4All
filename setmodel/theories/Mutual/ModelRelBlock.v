(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICReflect PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas
  ModelGlobal ConsistencySpec SupportedPositivity.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape PositivityShape.

(** * The values of a recursive block in [Type] form small sets

    A value of a recursive block in [Type] is a tree: a constructor, the
    values of its arguments that are not recursive, and for each recursive
    argument, a family of values of the block indexed by the tuples of its
    domains, at parameters computed from the tuple.  When no argument
    depends on a recursive one, the constructor and the arguments that are
    not recursive range, at given parameters, over a small set that does
    not depend on the block, and so do the tuples.  The parameters of a node
    are determined by the path of these small choices from the root, so
    [ModelW] bounds the block's values by a small family indexed by the
    paths.  The small sets come from the typing of the constructors'
    arguments, read in the arities with the block's types made trivial. *)

Module ModelRelBlock (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGlobal.ModelGlobal Z C.
Import L.

Set Default Goal Selector "!".

(** ** The shape of a recursive argument's type *)

(** Products and harmless lets ending in one of the block's [nb] types. *)
Fixpoint rtype (kn : kername) (nb : nat) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && rtype kn nb B
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && rtype kn nb B
  | tInd ind _ _ => (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? nb)
  | _ => false
  end.

Lemma rtype_rshape kn nb t : rtype kn nb t -> rshape t.
Proof.
  induction t; cbn; try discriminate; try reflexivity.
  - intros h. rtoProp. now apply IHt2.
  - intros h. rtoProp. now apply IHt3.
Qed.

Lemma rtype_dom_noocc kn nb t : rtype kn nb t -> dom_noocc kn t.
Proof.
  induction t; cbn; try discriminate; try reflexivity.
  - intros h. rtoProp. now rw IHt2.
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
Qed.

(** ** What positivity adds to the shape of a recursive argument

    The review surface only asks a recursive argument's type to be a chain
    of products and harmless lets ending in an inductive type ([plain_tel]), the restriction
    positivity does not imply.  The model reads it with the rest: domains
    and indices free of the block, and a conclusion that is one of the
    block's types at its own instance. *)

Fixpoint pos_shape (kn : kername) (nb : nat) (u0 : Instance.t) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && pos_shape kn nb u0 B
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && pos_shape kn nb u0 B
  | tInd ind u l =>
    (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? nb) && (u == u0) && forallb (no_ind_occ kn) l
  | _ => false
  end.

Fixpoint rec_concl_strong (kn : kername) (mdecl : mutual_inductive_body) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && rec_concl_strong kn mdecl B
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && rec_concl_strong kn mdecl B
  | tInd ind u l =>
    (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? #|mdecl.(ind_bodies)|) &&
    (u == abstract_ind_instance mdecl) && forallb (no_ind_occ kn) l
  | _ => false
  end.

Fixpoint rec_args_strong (kn : kername) (mdecl : mutual_inductive_body) (recs : list nat)
    (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    forallb (fun i => noccur_between i 1 d.(decl_type) &&
                      option_default (noccur_between i 1) d.(decl_body) true) recs &&
    let isrec := match d.(decl_body) with
                 | None => negb (no_ind_occ kn d.(decl_type))
                 | Some _ => false
                 end in
    (negb isrec || rec_concl_strong kn mdecl d.(decl_type)) &&
    rec_args_strong kn mdecl (if isrec then 0 :: map S recs else map S recs) T
  end.

Lemma rec_concl_strong_of kn mdecl t :
  pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) t ->
  rec_concl_strong kn mdecl t.
Proof.
  induction t; cbn; try discriminate.
  - intros h2. apply andb_prop in h2 as [h2 h2'].
    rw h2 /=. now apply IHt2.
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
  - intros h2. exact h2.
Qed.

Lemma rec_args_strong_of kn mdecl recs T :
  rec_args_ok kn recs T ->
  (forall q d, nth_error T q = Some d -> d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false ->
     pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) d.(decl_type)) ->
  rec_args_strong kn mdecl recs T.
Proof.
  induction T as [|d T IH] in recs |- *; cbn; [reflexivity|]. intros h hp.
  apply andb_prop in h as [h1 h3].
  rw h1 /=. apply andb_true_intro. split.
  - destruct (decl_body d) eqn:hb; [reflexivity|]. destruct (no_ind_occ kn (decl_type d)) eqn:hno; [reflexivity|].
    cbn. exact (rec_concl_strong_of _ _ _ (hp 0 d eq_refl hb hno)).
  - apply IH; [exact h3|]. intros q d' hq. exact (hp (S q) d' hq).
Qed.

(** The binder spine of products and lets ending in an inductive type. *)
Fixpoint pshape (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => pshape B
  | tUp _ _ A => pshape A
  | tLetIn _ _ _ _ B _ => pshape B
  | tInd _ _ _ => true
  | _ => false
  end.

Lemma prod_ind_pshape kn t : prod_ind_shape kn t -> pshape t.
Proof.
  induction t; cbn; try discriminate; try reflexivity.
  - exact IHt2.
  - intros h. apply andb_and in h as [_ body]. exact (IHt3 body).
Qed.

Inductive substs_of (kn : kername) : term -> term -> Type :=
| so_refl t : substs_of kn t t
| so_step s k t t' : forallb (no_ind_occ kn) s ->
    substs_of kn (subst s k t) t' -> substs_of kn t t'.

Lemma pshape_subst s k t : pshape t -> pshape (subst s k t).
Proof. induction t in k |- *; cbn; try discriminate; try reflexivity; [apply IHt|apply IHt2|apply IHt3]. Qed.

Lemma pos_shape_subst kn nb u0 s k t :
  pshape t -> pos_shape kn nb u0 (subst s k t) -> pos_shape kn nb u0 t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - intros hs h. apply andb_prop in h as [h1 h2]. apply andb_true_intro.
    split; [exact (no_ind_occ_subst_rev _ _ _ _ h1)|exact (IHt2 _ hs h2)].
  - intros hs h. apply andb_and in h as [prefix body].
    apply andb_and in prefix as [value domain].
    apply andb_and. split.
    + apply andb_and. split; eapply no_ind_occ_subst_rev; eassumption.
    + exact (IHt3 _ hs body).
  - intros _ h. apply andb_prop in h as [h h4]. rw h /=. rw forallb_map in h4.
    apply forallb_forall. intros x hx. exact (no_ind_occ_subst_rev _ s k _ (proj1 (forallb_forall _ _) h4 x hx)).
Qed.

Lemma pos_shape_substs kn nb u0 t t' :
  substs_of kn t t' -> pshape t -> pos_shape kn nb u0 t' -> pos_shape kn nb u0 t.
Proof.
  induction 1 as [t|s k t t' free _ IH]; intros hs h; [exact h|].
  apply (pos_shape_subst _ _ _ s k _ hs). apply IH; [exact (pshape_subst _ _ _ hs)|exact h].
Qed.

Lemma pos_shape_of_positive kn mdecl Γ t :
  mpos_arg kn mdecl Γ t -> no_ind_occ kn t = false -> prod_ind_shape kn t ->
  pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) t.
Proof.
  induction 1 as [Γ ty hty|Γ l ind idecl hl hall [hk hn]|Γ na s b ty ty' T _ IH|Γ na sA sB ty ty' hty _ IH|Γ su su' ty _ IH];
    cbn; intros hno hs; try discriminate.
  - congruence.
  - rw hk eqb_refl (proj2 (Nat.ltb_lt _ _) (nth_error_Some_length hn)) eqb_refl /=.
    apply All_forallb. eapply All_impl; [exact hall|]. intros x absent. exact absent.
  - apply andb_and in hs as [prefix body].
    apply andb_and in prefix as [value domain].
    rw value domain. cbn.
    apply (pos_shape_subst _ _ _ [b] 0 ty' (prod_ind_pshape _ _ body)).
    apply IH.
    + destruct (no_ind_occ kn (subst [b] 0 ty')) eqn:absent; [|reflexivity].
      pose proof (no_ind_occ_subst_rev _ _ _ _ absent) as absent_body.
      rw value domain absent_body in hno. discriminate.
    + apply prod_ind_shape_subst; [cbn; now rw value|exact body].
  - rw hty /=. rw hty in hno. cbn in hno. exact (IH hno hs).
Qed.

(** The types of a telescope's assumptions are strictly positive, once the
    [let]s before them are substituted. *)
Lemma postel_args kn mdecl i T t :
  postel kn mdecl i T t ->
  forall q d, nth_error T q = Some d -> d.(decl_body) = None ->
  ∑ Γ ty', substs_of kn d.(decl_type) ty' × mpos_arg kn mdecl Γ ty'.
Proof.
  induction 1 as [Σ0 Γ t hp|Γ d T t hb ha _ IH|d b T t hb free _ IH]; intros q d' hq hb'.
  - destruct q; discriminate.
  - destruct q as [|q]; cbn in hq.
    + injection hq as <-. exact (Γ; (_; (so_refl kn _, ha))).
    + exact (IH q d' hq hb').
  - destruct q as [|q]; cbn in hq; [injection hq as <-; congruence|].
    have hq' : nth_error (subst_telescope [b] 0 T) q = Some (map_decl (subst [b] (q + 0)) d').
    { unfold subst_telescope. rw nth_error_mapi hq. reflexivity. }
    destruct (IH q _ hq' ltac:(cbn; now rw hb')) as [Γ' [ty' [hs hp]]].
    exact (Γ'; (ty'; (so_step kn [b] (q + 0) _ _ ltac:(cbn; now rw free) hs, hp))).
Qed.

Lemma noocc_substs kn t t' : substs_of kn t t' -> no_ind_occ kn t' -> no_ind_occ kn t.
Proof. induction 1 as [t|s k t t' free _ IH]; intros h; [exact h|]. exact (no_ind_occ_subst_rev _ _ _ _ (IH h)). Qed.

Lemma pshape_substs kn t t' : substs_of kn t t' -> pshape t -> pshape t'.
Proof. induction 1 as [t|s k t t' free _ IH]; intros h; [exact h|]. exact (IH (pshape_subst _ _ _ h)). Qed.

Lemma prod_shape_substs kn t t' :
  substs_of kn t t' -> prod_ind_shape kn t -> prod_ind_shape kn t'.
Proof.
  induction 1 as [t|s k t t' free _ IH]; intros shape; [exact shape|].
  apply IH. exact (prod_ind_shape_subst _ _ _ _ free shape).
Qed.

Lemma rec_args_prod_shape kn T q d :
  plain_tel kn T -> nth_error T q = Some d -> d.(decl_body) = None ->
  no_ind_occ kn d.(decl_type) = false -> prod_ind_shape kn d.(decl_type).
Proof.
  intros h hq hb hno. destruct (proj1 (Forall_forall _ _) h d (nth_error_In _ _ hq)) as [_ h2].
  have h3 := h2 hb. rw hno in h3. exact h3.
Qed.

(** A recursive block's constructor, checked positive, has recursive
    arguments of the shape the model reads. *)
Lemma rec_args_of_positive kn mdecl i cdecl :
  postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl) ->
  rec_args_ok kn [] (ctel cdecl) -> plain_tel kn (ctel cdecl) -> rec_args_strong kn mdecl [] (ctel cdecl).
Proof.
  intros hpos h hpl. apply (rec_args_strong_of _ _ _ _ h). intros q d hq hb hno.
  have hq' : nth_error (ptel mdecl ++ ctel cdecl) (#|ptel mdecl| + q) = Some d
    by (rw nth_error_app2; [lia|]; now replace (#|ptel mdecl| + q - #|ptel mdecl|) with q by lia).
  destruct (postel_args _ _ _ _ _ hpos _ _ hq' hb) as [Γ [ty' [hs hp]]].
  have hsh := rec_args_prod_shape _ _ _ _ hpl hq hb hno.
  apply (pos_shape_substs _ _ _ _ _ hs (prod_ind_pshape _ _ hsh)).
  apply (pos_shape_of_positive _ _ _ _ hp); [|exact (prod_shape_substs _ _ _ hs hsh)].
  destruct (no_ind_occ kn ty') eqn:e; [|reflexivity].
  now rw (noocc_substs _ _ _ hs e) in hno.
Qed.


Lemma rec_concl_rtype kn mdecl t : rec_concl_strong kn mdecl t -> rtype kn #|mdecl.(ind_bodies)| t.
Proof.
  induction t; cbn; try discriminate.
  - intros h. apply andb_prop in h as [h2 h3].
    rw h2 /=. exact (IHt2 h3).
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
  - intros h. now rtoProp.
Qed.

(** The arguments of the conclusion of a product ending in an inductive
    type. *)
Definition dargs (t : term) : list term :=
  match dconcl t with tInd _ _ l => l | _ => [] end.

Definition concl_ind (t : term) : nat :=
  match dconcl t with tInd ind _ _ => ind.(inductive_ind) | _ => 0 end.

Lemma pos_shape_rtype kn nb u0 t : pos_shape kn nb u0 t -> rtype kn nb t.
Proof.
  induction t; cbn; try discriminate.
  - intros h. apply andb_prop in h as [h1 h2]. rw h1 /=. exact (IHt2 h2).
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
  - intros h. now rtoProp.
Qed.

Lemma dsmall_incl g v n n' t γ : 𝕍 n ⊂ 𝕍 n' -> dsmall g v n t γ -> dsmall g v n' t γ.
Proof.
  intros hn. induction t in γ |- *; cbn [dsmall]; try (intros h; exact h).
  all: try solve [apply IHt3].
  destruct (Sort.is_propositional sB); [intros h; exact h|].
  intros [h1 h2]. split; [exact (hn _ h1)|]. intros a ha. exact (IHt2 _ (h2 a ha)).
Qed.


(** ** Inverting the typing of a product *)

Section Inv.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).
Context (hcm : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A).

Lemma prod_inv Γ na s1 s2 A B T :
  Σ ⨾ Γ ⊢ tProd na s1 s2 A B : T ->
  (Σ ⨾ Γ ⊢ A : tSort s1) × (Σ ⨾ Γ ,, vass na s1 A ⊢ B : tSort s2) ×
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         interp g v γ T ≡ interp_sort v (Sort.sort_of_product s1 s2)).
Proof.
  intros h. remember (tProd na s1 s2 A B) as t eqn:e. induction h; try discriminate.
  - injection e as -> -> -> -> ->. destruct (lift_sort l) as [hA _].
    split; [exact hA|]. split; [exact h|]. constructor. intros v γ _ _. reflexivity.
  - destruct (IHh1 hsnd hcm e) as [hA [hB [hT]]]. split; [exact hA|]. split; [exact hB|].
    destruct (hcm _ _ _ _ c) as [hc']. constructor. intros v γ hv hγ.
    exact (trans (sym (sndS (hc' v γ hv hγ))) (hT v γ hv hγ)).
  - destruct (IHh1 hsnd hcm e) as [hA [hB [hT]]]. split; [exact hA|]. split; [exact hB|].
    constructor. intros v γ hv hγ. have h' := hT v γ hv hγ. cbn [interp] in h' |- *. exact h'.
  - destruct (IHh1 hsnd hcm e) as [hA [hB [hT]]]. split; [exact hA|]. split; [exact hB|].
    constructor. intros v γ hv hγ. have h' := hT v γ hv hγ. cbn [interp] in h' |- *. exact h'.
Qed.

(** A let binds its interpreted value; its result type is read in that
    extended environment, including when typing ends with conversion. *)
Lemma let_inv Γ na s b B t T U :
  Σ ⨾ Γ ⊢ tLetIn na s b B t T : U ->
  (Σ ⨾ Γ ⊢ b : B) × (Σ ⨾ Γ ,, vdef na s b B ⊢ t : T) ×
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    interp g v γ U ≡ interp g v (scons (interp g v γ b) γ) T).
Proof.
  intros h. remember (tLetIn na s b B t T) as source eqn:e.
  induction h; try discriminate.
  - injection e as -> -> -> -> -> ->.
    split; [exact (unlift_TermTyp l)|]. split; [assumption|].
    constructor. intros v γ _ _. exact (interp_subst0 _ _ _ _ _).
  - destruct (IHh1 hsnd hcm e) as [hb [ht [hU]]].
    split; [exact hb|]. split; [exact ht|].
    destruct (hcm _ _ _ _ c) as [hc]. constructor. intros v γ hv hγ.
    exact (trans (sym (sndS (hc v γ hv hγ))) (hU v γ hv hγ)).
  - destruct (IHh1 hsnd hcm e) as [hb [ht [hU]]]. split; [exact hb|]. split; [exact ht|].
    constructor. intros v γ hv hγ. have h' := hU v γ hv hγ. cbn [interp] in h' |- *. exact h'.
  - destruct (IHh1 hsnd hcm e) as [hb [ht [hU]]]. split; [exact hb|]. split; [exact ht|].
    constructor. intros v γ hv hγ. have h' := hU v γ hv hγ. cbn [interp] in h' |- *. exact h'.
Qed.

(** The typing of an inductive type gives its declaration, its instance and
    the typing of its arguments. *)
Lemma ind_inv Γ ind u args T :
  Σ ⨾ Γ ⊢ tInd ind u args : T ->
  ∑ mdecl idecl, declared_inductive Σ ind mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ T ≡ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros h. remember (tInd ind u args) as t eqn:e. induction h; try discriminate.
  - injection e as -> -> ->. exists mdecl, idecl.
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    constructor. intros v γ _ _. reflexivity.
  - destruct (IHh1 hsnd hcm e) as [mdecl [idecl [hd [hu [hc [hT]]]]]].
    exists mdecl, idecl. split; [exact hd|]. split; [exact hu|]. split; [exact hc|].
    destruct (hcm _ _ _ _ c) as [hc']. constructor. intros v γ hv hγ.
    exact (trans (sym (sndS (hc' v γ hv hγ))) (hT v γ hv hγ)).
  - destruct (IHh1 hsnd hcm e) as [mdecl [idecl [hd [hu [hc [hT]]]]]].
    exists mdecl, idecl. split; [exact hd|]. split; [exact hu|]. split; [exact hc|].
    constructor. intros v γ hv hγ. have h' := hT v γ hv hγ. cbn [interp] in h' |- *. exact h'.
  - destruct (IHh1 hsnd hcm e) as [mdecl [idecl [hd [hu [hc [hT]]]]]].
    exists mdecl, idecl. split; [exact hd|]. split; [exact hu|]. split; [exact hc|].
    constructor. intros v γ hv hγ. have h' := hT v γ hv hγ. cbn [interp] in h' |- *. exact h'.
Qed.

(** The values of the arguments of an inductive type fit its telescope. *)
Lemma ind_tsat Γ ind u args T :
  Σ ⨾ Γ ⊢ tInd ind u args : T ->
  ∑ mdecl idecl, declared_inductive Σ ind mdecl idecl ×
    (#|args| = context_assumptions (List.rev (ind_telescope mdecl idecl u))) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           tsat g v (List.rev (ind_telescope mdecl idecl u)) γ (map (interp g v γ) args)) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ T ≡ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros h. destruct (ind_inv _ _ _ _ _ h) as [mdecl [idecl [hd [_ [hc hT]]]]].
  exists mdecl, idecl. split; [exact hd|]. split; [exact (ctx_inst_length hc)|]. split; [|exact hT].
  constructor. intros v γ hv hγ. apply (ctx_inst_tsat g v (fun γ => sat_ctx g v γ Γ) Γ args _); [|exact hγ].
  eapply ctx_inst_impl; [exact hc|]. intros t U ht. destruct (hsnd _ _ _ ht) as [_ [hs]]. constructor.
  intros γ' hγ'. exact (hs v γ' hv hγ').
Qed.

Lemma interp_sort_relevant' v (s : sort) :
  Sort.is_propositional s = false -> interp_sort v s = 𝕍 (lvl v s).
Proof. destruct s; easy. Qed.

(** The canonical value of a recursive argument's type whose conclusion
    holds [∅]: the constant function.  Where the conclusion is at the
    instance [u0], its arguments have a property [Fit] its typing gives,
    also knowing the conclusion's type of the block and that the
    conclusion's type is within the universe [n]. *)
Lemma canon_typed' kn nb n u0 (Fit : valuation -> nat -> list ZFSet -> SProp)
    (hbot : forall v γ ind u l, inductive_mind ind = kn -> inductive_ind ind < nb ->
       ∅ ∈ interp g v γ (tInd ind u l))
    (hfit : forall Γ ind l T v γ, inductive_mind ind = kn -> Σ ⨾ Γ ⊢ tInd ind u0 l : T ->
       satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ -> (∀ X ∈ interp g v γ T, X ∈ 𝕍 n) ->
       Fit v (inductive_ind ind) (map (interp g v γ) l)) :
  forall t Γ T, rtype kn nb t -> Σ ⨾ Γ ⊢ t : T ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         (∀ X ∈ interp g v γ T, X ∈ 𝕍 n) ->
         cur g v t γ (fun _ => ∅) ∈ interp g v γ t ∧ dsmall g v n t γ ∧
         (pos_shape kn nb u0 t -> ∀ e ∈ dset g v t γ, Fit v (concl_ind t) (map (interp g v (denv g v t γ e)) (dargs t)))).
Proof.
  induction t; intros Γ T; cbn [rtype]; try discriminate.
  - intros hr ht. apply andb_prop in hr as [_ hr2].
    destruct (prod_inv _ _ _ _ _ _ _ ht) as [hA [hB [hT]]].
    destruct (hsnd _ _ _ hA) as [_ [hAs]]. destruct (hsnd _ _ _ hB) as [_ [hBs]].
    destruct (IHt2 _ _ hr2 hB) as [IH].
    destruct (Sort.is_propositional sB) eqn:hs2.
    { (* A product into a proposition: its one value is [∅]. *)
      constructor. intros v γ hv hγ _. cbn [cur dsmall]. rw hs2. split; [|split; [exact ttS|]].
      2:{ intros _ e he. cbn in he. rw hs2 in he. destruct (ZFinempty _ he). }
      cbn. rw hs2. apply empty_in_propPi. intros a ha.
      assert (hsat : sat_ctx g v (scons a γ) (Γ ,, vass na sA t1))
        by (cbn; split; [exact hγ|split; [exact ha|exact ttS]]).
      pose proof (hBs v _ hv hsat) as hP. rw interp_tSort interp_sort_prop in hP; [exact hs2|].
      assert (hn : forall X, X ∈ interp g v (scons a γ) (tSort sB) -> X ∈ 𝕍 n).
      { intros X hX. rw interp_tSort interp_sort_prop in hX; [exact hs2|].
        apply sub_oneS_in_univ. apply ZFinpower in hX. exact hX. }
      have hc := fstS (IH v _ hv hsat hn).
      exact (transpS (fun x => x ∈ _) (in_prop_empty _ _ hP hc) hc). }
    constructor. intros v γ hv hγ hTn.
    set (m := lvl v (Sort.sort_of_product sA sB)).
    have hsop : interp_sort v (Sort.sort_of_product sA sB) = 𝕍 m.
    { apply interp_sort_relevant'. now rw sort_of_product_propositional. }
    pose proof (hAs v γ hv hγ) as hA'. rw interp_tSort in hA'.
    have hAm := lvl_product_dom v sA sB _ hs2 hA'.
    assert (hAn : interp g v γ t1 ∈ 𝕍 n).
    { apply hTn. refine (transpS (fun X => _ ∈ X) (sym (hT v γ hv hγ)) _). rw hsop. exact hAm. }
    assert (hsat : forall a, a ∈ interp g v γ t1 -> sat_ctx g v (scons a γ) (Γ ,, vass na sA t1)).
    { intros a ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
    assert (hBm : ∀ a ∈ interp g v γ t1, interp g v (scons a γ) t2 ∈ 𝕍 m).
    { intros a ha. pose proof (hBs v _ hv (hsat a ha)) as h. rw interp_tSort in h.
      exact (lvl_product_cod v sA sB _ hs2 h). }
    assert (hIH : ∀ a ∈ interp g v γ t1,
              cur g v t2 (scons a γ) (fun _ => ∅) ∈ interp g v (scons a γ) t2 ∧
              dsmall g v n t2 (scons a γ) ∧
              (pos_shape kn nb u0 t2 -> ∀ e ∈ dset g v t2 (scons a γ),
                 Fit v (concl_ind t2) (map (interp g v (denv g v t2 (scons a γ) e)) (dargs t2)))).
    { intros a ha. apply (IH v _ hv (hsat a ha)). intros X hX. rw interp_tSort in hX.
      apply hTn. refine (transpS (fun Y => _ ∈ Y) (sym (hT v γ hv hγ)) _). rw hsop.
      exact (lvl_product_cod v sA sB _ hs2 hX). }
    split; [|split].
    + rw interp_prod_rel; [exact hs2|]. cbn [cur]. rw hs2.
      apply lam_in_pi; [exact hBm|]. intros a ha. exact (fstS (hIH a ha)).
    + cbn [dsmall]. rw hs2. split; [exact hAn|]. intros a ha. exact (fstS (sndS (hIH a ha))).
    + intros hps e he. cbn [pos_shape] in hps. apply andb_prop in hps as [_ hps].
      apply (in_dset_prod _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]]. destruct (sym ee).
      change (dargs (tProd na sA sB t1 t2)) with (dargs t2).
      change (concl_ind (tProd na sA sB t1 t2)) with (concl_ind t2). cbn [denv].
      refine (transp2S (fun x y => Fit v (concl_ind t2) (map (interp g v (denv g v t2 (scons x γ) y)) (dargs t2)))
                (sym (pfst_pair a e')) (sym (psnd_pair a e')) _).
      exact (sndS (sndS (hIH a ha)) hps e' he').
  - intros hr ht. apply andb_prop in hr as [_ hrbody].
    destruct (let_inv _ _ _ _ _ _ _ _ ht) as [hb [hbody [hU]]].
    destruct (hsnd _ _ _ hb) as [_ [hbsem]].
    destruct (IHt3 _ _ hrbody hbody) as [IH].
    constructor. intros v γ hv hγ hUn.
    assert (hsat : sat_ctx g v (scons (interp g v γ t1) γ) (Γ ,, vdef na sB t1 t2)).
    { cbn. split; [exact hγ|]. split; [exact (hbsem v γ hv hγ)|reflexivity]. }
    assert (hTn : ∀ X ∈ interp g v (scons (interp g v γ t1) γ) t4, X ∈ 𝕍 n).
    { intros X hX. apply hUn.
      exact (transpS (fun Y => X ∈ Y) (sym (hU v γ hv hγ)) hX). }
    destruct (IH v _ hv hsat hTn) as [hc [hd hf]].
    cbn [cur dsmall]. split; [exact hc|]. split; [exact hd|].
    intros shape e he. cbn [pos_shape] in shape. apply andb_prop in shape as [_ shape].
    exact (hf shape e he).
  - intros hr ht. apply andb_prop in hr as [hk hj]. constructor. intros v γ hv hγ hTn. cbn [cur dsmall].
    split; [apply hbot; [now apply eqb_eq|now apply Nat.ltb_lt]|]. split; [exact ttS|].
    intros hps e _. cbn [pos_shape] in hps. apply andb_prop in hps as [hps _].
    apply andb_prop in hps as [_ hu]. apply eqb_eq in hu. subst ui.
    exact (hfit Γ ind args T v γ (eqb_eq _ _ hk) ht hv hγ hTn).
Qed.

Lemma canon_typed kn nb n
    (hbot : forall v γ ind u l, inductive_mind ind = kn -> inductive_ind ind < nb ->
       ∅ ∈ interp g v γ (tInd ind u l)) :
  forall t Γ T, rtype kn nb t -> Σ ⨾ Γ ⊢ t : T ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         (∀ X ∈ interp g v γ T, X ∈ 𝕍 n) ->
         cur g v t γ (fun _ => ∅) ∈ interp g v γ t ∧ dsmall g v n t γ).
Proof.
  intros t Γ T hr ht.
  destruct (canon_typed' kn nb n Instance.empty (fun _ _ _ => TrueS) hbot (fun _ _ _ _ _ _ _ _ _ _ _ => ttS)
              t Γ T hr ht) as [h].
  constructor. intros v γ hv hγ hn. destruct (h v γ hv hγ hn) as [h1 [h2 _]]. split; [exact h1|exact h2].
Qed.

End Inv.

(** ** Telescopes whose types satisfy a property of the type and its
    environment *)

Section TallD.
Context (g : genv) (v : valuation).

Fixpoint tallD (Q : term -> (nat -> ZFSet) -> SProp) (T : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tallD Q T (scons (interp g v γ b) γ)
    | None => Q d.(decl_type) γ ∧ (∀ a ∈ interp g v γ d.(decl_type), tallD Q T (scons a γ))
    end
  end.

Lemma tallD_app Q T1 T2 γ :
  tallD Q T1 γ -> (forall bs, tsat g v T1 γ bs -> tallD Q T2 (tenv g v T1 γ bs)) ->
  tallD Q (T1 ++ T2) γ.
Proof.
  induction T1 as [|[na [b|] ty s] T1 IH] in γ |- *; cbn.
  - intros _ h. exact (h [] ttS).
  - intros h1 h2. exact (IH _ h1 h2).
  - intros [hq h1] h2. split; [exact hq|]. intros a ha.
    apply (IH _ (h1 a ha)). intros bs hbs. apply (h2 (a :: bs)). cbn.
    split; [exact ha|exact hbs].
Qed.

Lemma tallD_tsmall n Q T γ :
  (forall t E, Q t E -> interp g v E t ∈ 𝕍 n) -> tallD Q T γ -> tsmall g v n T γ.
Proof.
  intros hQ. induction T as [|[na [b|] ty s] T IH] in γ |- *; cbn; [intros h; exact h|apply IH|].
  intros [h1 h2]. split; [exact (hQ _ _ h1)|]. intros a ha. exact (IH _ (h2 a ha)).
Qed.

Lemma tallD_impl (Q Q' : term -> (nat -> ZFSet) -> SProp) T γ :
  (forall t E, Q t E -> Q' t E) -> tallD Q T γ -> tallD Q' T γ.
Proof.
  intros hQ. induction T as [|[na [b|] ty s] T IH] in γ |- *; cbn; [intros h; exact h|apply IH|].
  intros [h1 h2]. split; [exact (hQ _ _ h1)|]. intros a ha. exact (IH _ (h2 a ha)).
Qed.

End TallD.

Section SortsCtxD.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

Lemma sorts_ctx_tallD (Q : term -> (nat -> ZFSet) -> SProp) Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v, satisfies v (global_ext_constraints Σ) ->
  (forall Γ' t s, Σ ⨾ Γ' ⊢ t : tSort s -> In s us ->
     forall E, sat_ctx g v E Γ' -> Q t E) ->
  forall γ, sat_ctx g v γ Γ -> tallD g v Q (List.rev Δ) γ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v _ _ γ _. exact ttS.
  - intros [hΔ _] v hv hq γ hγ. apply tallD_app; [exact (IH _ hΔ v hv hq γ hγ)|].
    intros bs _. cbn. exact ttS.
  - destruct us as [|u us]; [intros []|].
    intros [hΔ [hj [e]]] v hv hq γ hγ.
    apply tallD_app; [exact (IH _ hΔ v hv (fun Γ' t s ht hs => hq Γ' t s ht (or_intror hs)) γ hγ)|].
    intros bs hbs. cbn. split; [|intros a _; exact ttS].
    set (E := tenv g v (List.rev Δ) γ bs).
    assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
    { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
      have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
    have hsat := sorts_ctx_sat Σ g hsnd Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hbs).
    destruct (lift_sort hj) as [hty _].
    exact (hq _ _ s hty (or_introl (eq_sym e)) E hsat).
Qed.

End SortsCtxD.

(** ** The recursive arguments among a constructor's arguments *)

Definition precs (recs : list nat) : nat -> bool := fun i => existsb (Nat.eqb i) recs.

Lemma precs_noccur recs t b :
  forallb (fun i => noccur_between i 1 t && option_default (noccur_between i 1) b true) recs ->
  (forall k, precs recs k -> noccur_between k 1 t) /\
  (forall k, precs recs k -> option_default (noccur_between k 1) b true).
Proof.
  intros h. split; intros k hk; unfold precs in hk; apply existsb_exists in hk as [i [hi e]];
    apply Nat.eqb_eq in e; subst i; eapply forallb_forall in h; try exact hi; now rtoProp.
Qed.

Lemma precs_map_S recs i : precs (map S recs) (S i) = precs recs i.
Proof.
  unfold precs. induction recs as [|r recs IH]; cbn; [reflexivity|]. now rw IH.
Qed.

Lemma agree_scons_same recs a a' γ γ' :
  a ≡ a' -> (forall i, precs recs i = false -> γ i ≡ γ' i) ->
  forall i, precs (map S recs) i = false -> scons a γ i ≡ scons a' γ' i.
Proof. intros ea h [|i] hi; [exact ea|]. apply h. now rw precs_map_S in hi. Qed.

Lemma agree_scons_rec recs a a' γ γ' :
  (forall i, precs recs i = false -> γ i ≡ γ' i) ->
  forall i, precs (0 :: map S recs) i = false -> scons a γ i ≡ scons a' γ' i.
Proof.
  intros h [|i] hi; [discriminate|]. apply h. unfold precs in hi |- *. cbn in hi.
  change (precs (map S recs) (S i) = false) in hi. now rw precs_map_S in hi.
Qed.

Lemma rec_args_cons kn mdecl recs d T :
  rec_args_strong kn mdecl recs (d :: T) ->
  (forall j, precs recs j -> noccur_between j 1 d.(decl_type)) /\
  (forall j, precs recs j -> option_default (noccur_between j 1) d.(decl_body) true) /\
  (match d.(decl_body) with
   | None => no_ind_occ kn d.(decl_type) = false -> rec_concl_strong kn mdecl d.(decl_type)
   | Some _ => True end) /\
  rec_args_strong kn mdecl
    (match d.(decl_body) with
     | None => if no_ind_occ kn d.(decl_type) then map S recs else 0 :: map S recs
     | Some _ => map S recs end) T.
Proof.
  cbn. intros h. apply andb_prop in h as [h1 h]. apply andb_prop in h as [h2 h3].
  destruct (precs_noccur _ _ _ h1) as [hn1 hn2]. split; [exact hn1|]. split; [exact hn2|].
  destruct (decl_body d); [split; [exact I|exact h3]|].
  destruct (no_ind_occ kn (decl_type d)); cbn in h2, h3; split; try exact h3.
  - intros e; discriminate.
  - intros _; exact h2.
Qed.

(** The types of the recursive arguments have the expected shape. *)
Definition rtypes (kn : kername) (nb : nat) (T : list context_decl) : Prop :=
  Forall (fun d => d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false -> rtype kn nb d.(decl_type)) T.

Lemma rec_args_rtypes kn mdecl recs T :
  rec_args_strong kn mdecl recs T -> rtypes kn #|mdecl.(ind_bodies)| T.
Proof.
  induction T as [|d T IH] in recs |- *; intros h; constructor.
  - destruct (rec_args_cons _ _ _ _ _ h) as [_ [_ [h3 _]]].
    intros hb hno. rw hb in h3. exact (rec_concl_rtype _ _ _ (h3 hno)).
  - destruct (rec_args_cons _ _ _ _ _ h) as [_ [_ [_ h4]]]. exact (IH _ h4).
Qed.

(** The types of the recursive arguments are products ending in one of the
    block's types at the instance [u0], with arguments free of the block. *)
Definition ptypes (kn : kername) (nb : nat) (u0 : Instance.t) (T : list context_decl) : Prop :=
  Forall (fun d => d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false ->
                   pos_shape kn nb u0 d.(decl_type)) T.

Lemma ptypes_rtypes kn nb u0 T : ptypes kn nb u0 T -> rtypes kn nb T.
Proof. intros h. eapply Forall_impl; [exact h|]. intros d hd hb hno. exact (pos_shape_rtype _ _ _ _ (hd hb hno)). Qed.

Lemma rec_concl_pos_shape kn mdecl t :
  rec_concl_strong kn mdecl t -> pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) t.
Proof.
  induction t; cbn; try discriminate.
  - intros h. apply andb_prop in h as [h1 h2]. rw h1 /=. exact (IHt2 h2).
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
  - intros h. exact h.
Qed.

Lemma rec_args_ptypes kn mdecl recs T :
  rec_args_strong kn mdecl recs T -> ptypes kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) T.
Proof.
  induction T as [|d T IH] in recs |- *; intros h; constructor.
  - destruct (rec_args_cons _ _ _ _ _ h) as [_ [_ [h3 _]]].
    intros hb hno. rw hb in h3. exact (rec_concl_pos_shape _ _ _ (h3 hno)).
  - destruct (rec_args_cons _ _ _ _ _ h) as [_ [_ [_ h4]]]. exact (IH _ h4).
Qed.

Lemma rtype_concl kn nb t :
  rtype kn nb t -> exists ind u l, dconcl t = tInd ind u l /\ inductive_mind ind = kn.
Proof.
  induction t; cbn; try discriminate.
  - intros h. apply andb_prop in h as [_ h]. exact (IHt2 h).
  - intros h. apply andb_prop in h as [_ h]. exact (IHt3 h).
  - intros h. apply andb_prop in h as [h _]. do 3 eexists. split; [reflexivity|]. now apply eqb_eq.
Qed.

Lemma cons_inj (x y : ZFSet) l l' : x :: l ≡ y :: l' -> x ≡ y ∧ l ≡ l'.
Proof. intros e. split; [exact (fequal (hd ∅) e)|exact (fequal (@tl _) e)]. Qed.

(** ** The tree of a value of a recursive block *)

Section Walks.
Context (kn : kername) (gT : genv) (w : valuation).

(** The values of the arguments, with the recursive ones replaced by the
    constant function, read in [gT]. *)
Fixpoint shadow (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) : list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some b => shadow T (scons (interp gT w γ b) γ) bs
    | None =>
      let a := if no_ind_occ kn d.(decl_type) then hd ∅ bs
               else cur gT w d.(decl_type) γ (fun _ => ∅) in
      a :: shadow T (scons a γ) (tl bs)
    end
  end.

(** The values of the arguments, the recursive ones given by their values
    at the tuples of their domains. *)
Fixpoint merge (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet)
    (h : nat -> ZFSet -> ZFSet) (q : nat) : list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some b => merge T (scons (interp gT w γ b) γ) bs h (S q)
    | None =>
      (if no_ind_occ kn d.(decl_type) then hd ∅ bs else cur gT w d.(decl_type) γ (h q))
        :: merge T (scons (hd ∅ bs) γ) (tl bs) h (S q)
    end
  end.

(** The tuples of the domains of the [p]-th argument, if recursive. *)
Fixpoint domw (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) (q p : nat) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T =>
    match d.(decl_body) with
    | Some b => if p =? q then ∅ else domw T (scons (interp gT w γ b) γ) bs (S q) p
    | None =>
      if p =? q then (if no_ind_occ kn d.(decl_type) then ∅ else dset gT w d.(decl_type) γ)
      else domw T (scons (hd ∅ bs) γ) (tl bs) (S q) p
    end
  end.

(** The values of the arguments of the conclusion of the [p]-th argument,
    if recursive, at a tuple of its domains. *)
Fixpoint cargw (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) (q p : nat) (e : ZFSet) :
    list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some b => if p =? q then [] else cargw T (scons (interp gT w γ b) γ) bs (S q) p e
    | None =>
      if p =? q then
        (if no_ind_occ kn d.(decl_type) then []
         else map (interp gT w (denv gT w d.(decl_type) γ e)) (dargs d.(decl_type)))
      else cargw T (scons (hd ∅ bs) γ) (tl bs) (S q) p e
    end
  end.

End Walks.

(** The values of the [p]-th argument at the tuples of its domains. *)
Fixpoint hact (T : list context_decl) (bs : list ZFSet) (q p : nat) (e : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T =>
    match d.(decl_body) with
    | Some _ => hact T bs (S q) p e
    | None => if p =? q then unc d.(decl_type) (hd ∅ bs) e else hact T (tl bs) (S q) p e
    end
  end.

(** The type of the block the values of the [p]-th argument are in. *)
Fixpoint cbw (T : list context_decl) (q p : nat) : nat :=
  match T with
  | [] => 0
  | d :: T => if p =? q then concl_ind d.(decl_type) else cbw T (S q) p
  end.

Section WalkLemmas.
Context (kn : kername) (gT : genv) (w : valuation).

Lemma domw_range T γ bs q p e : e ∈ domw kn gT w T γ bs q p -> q <= p.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; cbn; [intros h; destruct (ZFinempty _ h)|].
  destruct (decl_body d); destruct (Nat.eqb_spec p q); try lia; intros h; have := IH _ _ _ h; lia.
Qed.

Lemma merge_hext T γ bs h h' q :
  (forall p e, q <= p -> h p e ≡ h' p e) -> merge kn gT w T γ bs h q ≡ merge kn gT w T γ bs h' q.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros he; cbn; [reflexivity|].
  destruct (decl_body d); [apply IH; intros p e hp; apply he; lia|].
  refine (fequal2 (fun x y => x :: y) _ (IH (scons (hd ∅ bs) γ) (tl bs) (S q) (fun p e hp => he p e ltac:(lia)))).
  destruct no_ind_occ; [reflexivity|]. apply cur_ext_all. intros e. apply he. lia.
Qed.

Lemma merge_ext T γ bs h h' q :
  (forall p e, e ∈ domw kn gT w T γ bs q p -> h p e ≡ h' p e) ->
  merge kn gT w T γ bs h q ≡ merge kn gT w T γ bs h' q.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros he; cbn; [reflexivity|].
  destruct (decl_body d) eqn:hb.
  - apply IH. intros p e hp. apply he. cbn. rw hb. destruct (Nat.eqb_spec p q); [|exact hp].
    have := domw_range _ _ _ _ _ _ hp. lia.
  - refine (fequal2 (fun x y => x :: y) _ _).
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno; [reflexivity|]. apply cur_ext.
      intros e he'. apply he. cbn. rw hb Nat.eqb_refl hno. exact he'.
    + apply IH. intros p e hp. apply he. cbn. rw hb. destruct (Nat.eqb_spec p q); [|exact hp].
      have := domw_range _ _ _ _ _ _ hp. lia.
Qed.

Lemma merge_length T γ bs h q : #|merge kn gT w T γ bs h q| = context_assumptions T.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; cbn; [reflexivity|].
  destruct (decl_body d); cbn; [apply IH|]. now rw IH.
Qed.

Lemma shadow_length T γ bs : #|shadow kn gT w T γ bs| = context_assumptions T.
Proof.
  induction T as [|d T IH] in γ, bs |- *; cbn; [reflexivity|].
  destruct (decl_body d); cbn; [apply IH|]. now rw IH.
Qed.

(** What the typing of a constructor's arguments says of their types, read
    in [gT]. *)
Definition QT (n nb : nat) (t : term) (E : nat -> ZFSet) : SProp :=
  interp gT w E t ∈ 𝕍 n ∧
  (rtype kn nb t -> cur gT w t E (fun _ => ∅) ∈ interp gT w E t ∧ dsmall gT w n t E).

(** The same, with what the typing says of the arguments of a recursive
    argument's conclusion at the instance [u0]. *)
Definition QTf (n nb : nat) (u0 : Instance.t) (Fit : nat -> list ZFSet -> SProp) (t : term) (E : nat -> ZFSet) : SProp :=
  QT n nb t E ∧
  (pos_shape kn nb u0 t -> ∀ e ∈ dset gT w t E, Fit (concl_ind t) (map (interp gT w (denv gT w t E e)) (dargs t))).

Lemma domw_small n nb T γ bs q p :
  rtypes kn nb T -> tallD gT w (QT n nb) T γ -> tsat gT w T γ bs ->
  domw kn gT w T γ bs q p ∈ 𝕍 n.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros hr ht hs; cbn; [apply empty_in_univ|].
  inversion hr as [|? ? hd hr']; subst. cbn in ht, hs.
  destruct (decl_body d) eqn:hb.
  - destruct (p =? q); [apply empty_in_univ|]. exact (IH _ _ _ hr' ht hs).
  - destruct (p =? q).
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno; [apply empty_in_univ|].
      apply dset_in_univ. exact (sndS (sndS (fstS ht) (hd eq_refl eq_refl))).
    + destruct ht as [_ ht]. destruct hs as [ha hs]. exact (IH _ _ _ hr' (ht _ ha) hs).
Qed.

Lemma cargw_fit n nb u0 Fit T γ bs q p e :
  ptypes kn nb u0 T -> tallD gT w (QTf n nb u0 Fit) T γ -> tsat gT w T γ bs ->
  e ∈ domw kn gT w T γ bs q p -> Fit (cbw T q p) (cargw kn gT w T γ bs q p e).
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros hr ht hs he; cbn in he |- *; [destruct (ZFinempty _ he)|].
  inversion hr as [|? ? hd hr']; subst. cbn in ht, hs.
  destruct (decl_body d) eqn:hb.
  - destruct (p =? q); [destruct (ZFinempty _ he)|]. exact (IH _ _ _ hr' ht hs he).
  - destruct (p =? q).
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno; [destruct (ZFinempty _ he)|].
      exact (sndS (fstS ht) (hd eq_refl eq_refl) e he).
    + destruct ht as [_ ht]. destruct hs as [ha hs]. exact (IH _ _ _ hr' (ht _ ha) hs he).
Qed.

Lemma QT_incl n n' nb t E : 𝕍 n ⊂ 𝕍 n' -> QT n nb t E -> QT n' nb t E.
Proof.
  intros hn [h1 h2]. split; [exact (hn _ h1)|]. intros hr. destruct (h2 hr) as [h3 h4].
  split; [exact h3|exact (dsmall_incl _ _ _ _ _ _ hn h4)].
Qed.

Lemma QTf_incl n n' nb u0 (Fit Fit' : nat -> list ZFSet -> SProp) t E :
  𝕍 n ⊂ 𝕍 n' -> (forall j al, Fit j al -> Fit' j al) -> QTf n nb u0 Fit t E -> QTf n' nb u0 Fit' t E.
Proof.
  intros hn hF [h1 h2]. split; [exact (QT_incl _ _ _ _ _ hn h1)|]. intros hps e he. exact (hF _ _ (h2 hps e he)).
Qed.

Lemma merge_small n nb T γ bs h q :
  rtypes kn nb T -> tallD gT w (QT n nb) T γ -> tsat gT w T γ bs ->
  (forall p e, e ∈ domw kn gT w T γ bs q p -> h p e ∈ 𝕍 n) ->
  all_in (fun x => x ∈ 𝕍 n) (merge kn gT w T γ bs h q).
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros hr ht hs hh; cbn; [exact ttS|].
  inversion hr as [|? ? hd hr']; subst. cbn in ht, hs.
  destruct (decl_body d) eqn:hb.
  - apply (IH _ _ _ hr' ht hs). intros p e he. apply hh. cbn. rw hb.
    destruct (Nat.eqb_spec p q); [|exact he]. have := domw_range _ _ _ _ _ _ he. lia.
  - destruct ht as [hq ht]. destruct hs as [ha hs]. split.
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno.
      * exact (ZFuniv_trans _ _ _ ha (fstS hq)).
      * apply cur_in_univ; [exact (sndS (sndS hq (hd eq_refl eq_refl)))|].
        intros e he. apply hh. cbn. rw hb Nat.eqb_refl hno. exact he.
    + apply (IH _ _ _ hr' (ht _ ha) hs). intros p e he. apply hh. cbn. rw hb.
      destruct (Nat.eqb_spec p q); [|exact he]. have := domw_range _ _ _ _ _ _ he. lia.
Qed.

Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).

Lemma merge_inj nb T γ bs1 bs2 h h' q :
  rtypes kn nb T -> tsat gT w T γ bs1 -> tsat gT w T γ bs2 ->
  #|bs1| = context_assumptions T -> #|bs2| = context_assumptions T ->
  merge kn gT w T γ bs1 h q ≡ merge kn gT w T γ bs2 h' q ->
  bs1 ≡ bs2 ∧ (forall p e, e ∈ domw kn gT w T γ bs1 q p -> h p e ≡ h' p e).
Proof.
  induction T as [|d T IH] in γ, bs1, bs2, q |- *; intros hr hs1 hs2 hl1 hl2 e; cbn in *.
  - destruct bs1, bs2; try discriminate. split; [reflexivity|]. intros p x hx. destruct (ZFinempty _ hx).
  - inversion hr as [|? ? hd hr']; subst.
    destruct (decl_body d) eqn:hb.
    + destruct (IH _ _ _ _ hr' hs1 hs2 hl1 hl2 e) as [h1 h2]. split; [exact h1|].
      intros p x hx. destruct (Nat.eqb_spec p q); [destruct (ZFinempty _ hx)|]. exact (h2 _ _ hx).
    + destruct bs1 as [|a1 bs1]; [discriminate|]. destruct bs2 as [|a2 bs2]; [discriminate|].
      cbn in hs1, hs2, hl1, hl2, e. destruct hs1 as [ha1 hs1]. destruct hs2 as [ha2 hs2].
      destruct (cons_inj _ _ _ _ e) as [eh et].
      destruct (no_ind_occ kn (decl_type d)) eqn:hno.
      * destruct eh. destruct (IH _ _ _ _ hr' hs1 hs2 ltac:(lia) ltac:(lia) et) as [h1 h2].
        split; [exact (fequal2 (fun x y => x :: y) (eqS_refl a1) h1)|].
        intros p x hx. destruct (Nat.eqb_spec p q); [destruct (ZFinempty _ hx)|]. exact (h2 _ _ hx).
      * have hrt := hd eq_refl eq_refl.
        assert (e12 : a1 ≡ a2).
        { apply (rshape_unique _ _ _ _ _ _ (rtype_rshape _ _ _ hrt) ha1 ha2).
          intros x y _ hy. destruct (rtype_concl _ _ _ hrt) as [ind [u [l [el hk]]]].
          rw el in hy. exact (hTbot _ _ _ _ _ _ hk hy). }
        destruct e12. destruct (IH _ _ _ _ hr' hs1 hs2 ltac:(lia) ltac:(lia) et) as [h1 h2].
        split; [exact (fequal2 (fun x y => x :: y) (eqS_refl a1) h1)|].
        intros p x hx. destruct (Nat.eqb_spec p q); [|exact (h2 _ _ hx)]. subst p.
        refine (trans (sym (unc_cur _ _ _ _ (h q) _ hx)) _).
        refine (trans (fequal (fun f => unc (decl_type d) f x) eh) _).
        exact (unc_cur _ _ _ _ _ _ hx).
Qed.

End WalkLemmas.

(** ** Taking a value of a recursive block apart *)
(** The arguments of a recursive argument's conclusion are read alike by two
    interpretations that agree but on the block, in environments that agree
    but on variables it does not mention. *)
Lemma dargs_agree g1 g2 v kn nb u0 t (P : nat -> bool) γ γ' e :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  pos_shape kn nb u0 t -> (forall k, P k -> noccur_between k 1 t) ->
  (forall i, P i = false -> γ i ≡ γ' i) ->
  map (interp g1 v (denv g1 v t γ e)) (dargs t) ≡ map (interp g2 v (denv g2 v t γ' e)) (dargs t).
Proof.
  intros hc hg. induction t in P, γ, γ', e |- *; cbn [pos_shape]; try discriminate.
  - intros hps hP he. apply andb_prop in hps as [_ hps]. cbn [denv].
    change (dargs (tProd na sA sB t1 t2)) with (dargs t2).
    apply (IHt2 (pshift 1 P)); [exact hps| |exact (pshift_scons _ _ _ _ he)].
    apply pshift_noccur. intros k hk. specialize (hP k hk). cbn in hP. now rtoProp.
  - intros hps hP he. apply andb_prop in hps as [prefix body].
    apply andb_prop in prefix as [value domain].
    assert (hb : interp g1 v γ t1 ≡ interp g2 v γ' t1).
    { refine (trans (interp_genv_noocc g1 g2 v t1 γ kn hc hg value) _).
      apply (interp_noccur _ _ _ P); [|exact he].
      intros k hk. specialize (hP k hk). cbn in hP. now rtoProp. }
    cbn [denv dargs dconcl]. destruct hb.
    apply (IHt3 (pshift 1 P)); [exact body| |exact (pshift_scons _ _ _ _ he)].
    apply pshift_noccur. intros k hk. specialize (hP k hk). cbn in hP. now rtoProp.
  - intros hps hP he. apply andb_prop in hps as [_ hl]. cbn [denv dargs dconcl].
    refine (trans (map_interp_noocc g1 g2 v kn γ args hc hg hl) _).
    assert (hall : forall k, P k -> forallb (noccur_between k 1) args).
    { intros k hk. specialize (hP k hk). cbn in hP. exact hP. }
    clear hl hP. induction args as [|a l IHl]; [reflexivity|]. cbn.
    refine (fequal2 (fun x y => x :: y) _ (IHl _)).
    + apply (interp_noccur _ _ _ P); [|exact he]. intros k hk. specialize (hall k hk). cbn in hall. now rtoProp.
    + intros k hk. specialize (hall k hk). cbn in hall. now rtoProp.
Qed.


Section Decomp.
Context (kn : kername) (mdecl : mutual_inductive_body) (g0 gT : genv) (w : valuation) (R : vfam).
Context (hc : forall c u v, g0.(g_const) c u v ≡ gT.(g_const) c u v).
Context (hag : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT).

(** The valuation the recursive occurrences of the block are read at. *)
Definition wabs : valuation := subst_instance_valuation (abstract_ind_instance mdecl) w.

(** The value of a recursive argument at a tuple of its domains is a value
    of the block at the arguments of the argument's conclusion. *)
Lemma rec_child ty γ f e :
  rec_concl_strong kn mdecl ty -> f ∈ interp (gV g0 kn mdecl R) w γ ty ->
  e ∈ dset (gV g0 kn mdecl R) w ty γ ->
  R wabs (concl_ind ty) (map (interp (gV g0 kn mdecl R) w (denv (gV g0 kn mdecl R) w ty γ e)) (dargs ty)) (unc ty f e).
Proof.
  induction ty in γ, f, e |- *; cbn [rec_concl_strong]; try discriminate.
  - intros hok hf he.
    apply andb_prop in hok as [_ hB].
    destruct (Sort.is_propositional sB) eqn:hs2; [cbn in he; rw hs2 in he; destruct (ZFinempty _ he)|].
    rw interp_prod_rel in hf; [exact hs2|].
    apply (in_dset_prod _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]]. destruct (sym ee).
    refine (transp2S (fun x y => R wabs (concl_ind ty2)
                       (map (interp (gV g0 kn mdecl R) w (denv (gV g0 kn mdecl R) w ty2 (scons x γ) y)) (dargs ty2)) (unc ty2 (app f x) y))
              (sym (pfst_pair a e')) (sym (psnd_pair a e')) _).
    exact (IHty2 (scons a γ) (app f a) e' hB (app_in_pi _ _ _ _ _ hf ha) he').
  - intros hok hf he. apply andb_prop in hok as [_ body].
    exact (IHty3 _ _ _ body hf he).
  - intros hok hf _.
    apply andb_prop in hok as [hok _]. apply andb_prop in hok as [hok hu]. apply andb_prop in hok as [hk _].
    apply eqb_eq in hu. subst ui.
    cbn in hf. rw hk in hf. apply ZFincomp in hf. destruct hf as [_ hR]. exact hR.
Qed.

Lemma decomp n T : forall recs q γa γs bs,
  rec_args_strong kn mdecl recs T ->
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) T ->
  (forall i, precs recs i = false -> γa i ≡ γs i) ->
  tsat (gV g0 kn mdecl R) w T γa bs -> #|bs| = context_assumptions T ->
  tallD gT w (QT kn gT w n #|mdecl.(ind_bodies)|) T γs ->
  tsat gT w T γs (shadow kn gT w T γs bs) ∧
  merge kn gT w T γs (shadow kn gT w T γs bs) (hact T bs q) q ≡ bs ∧
  (forall p e, e ∈ domw kn gT w T γs (shadow kn gT w T γs bs) q p ->
     R wabs (cbw T q p) (cargw kn gT w T γs (shadow kn gT w T γs bs) q p e) (hact T bs q p e)).
Proof.
  assert (hgc : forall t E, no_ind_occ kn t ->
    interp (gV g0 kn mdecl R) w E t ≡ interp gT w E t).
  { intros t E h. exact (interp_genv_noocc (gV g0 kn mdecl R) gT w t E kn hc hag h). }
  induction T as [|d T IH]; intros recs q γa γs bs hok hlets hagr hsat hlen htl.
  - destruct bs; [|discriminate]. cbn. split; [exact ttS|]. split; [reflexivity|].
    intros p e he. destruct (ZFinempty _ he).
  - destruct (rec_args_cons _ _ _ _ _ hok) as [hn1 [hn2 [hrc hok']]].
    inversion hlets as [|? ? hlet hlets']; subst.
    destruct d as [na [b|] ty sd]; cbn in hn1, hn2, hrc, hok', hlet, hsat, hlen, htl |- *.
    + assert (eb : interp (gV g0 kn mdecl R) w γa b ≡ interp gT w γs b).
      { refine (trans (hgc _ _ hlet) _). apply (interp_noccur _ _ _ (precs recs)); [exact hn2|exact hagr]. }
      destruct (IH (map S recs) (S q) _ _ bs hok' hlets' (agree_scons_same _ _ _ _ _ eb hagr)
                  hsat hlen htl) as [h1 [h2 h3]].
      split; [exact h1|]. split; [exact h2|].
      intros p e he. destruct (Nat.eqb_spec p q) as [->|hne]; [destruct (ZFinempty _ he)|]. exact (h3 p e he).
    + destruct (no_ind_occ kn ty) eqn:hno.
      * destruct bs as [|a bs]; [discriminate|]. cbn in hsat, hlen |- *.
        destruct hsat as [ha hsat]. destruct htl as [hq htl].
        assert (ea : interp (gV g0 kn mdecl R) w γa ty ≡ interp gT w γs ty).
        { refine (trans (hgc _ _ hno) _). apply (interp_noccur _ _ _ (precs recs)); [exact hn1|exact hagr]. }
        have ha' := transpS (fun X => a ∈ X) ea ha.
        destruct (IH (map S recs) (S q) (scons a γa) (scons a γs) bs hok' hlets'
                    (agree_scons_same _ _ _ _ _ (eqS_refl a) hagr) hsat ltac:(lia)
                    (htl a ha')) as [h1 [h2 h3]].
        split; [split; [exact ha'|exact h1]|]. split.
        -- refine (fequal2 (fun x y => x :: y) (eqS_refl a) (trans _ h2)).
           apply merge_hext. intros p e hp. cbn. destruct (Nat.eqb_spec p q); [lia|reflexivity].
        -- intros p e he. destruct (Nat.eqb_spec p q) as [->|hne]; [destruct (ZFinempty _ he)|].
           exact (h3 p e he).
      * have hrok := hrc eq_refl. have hrt := rec_concl_rtype _ _ _ hrok.
        destruct bs as [|f bs]; [discriminate|]. cbn in hsat, hlen |- *.
        destruct hsat as [hf hsat]. destruct htl as [hq htl].
        destruct (sndS hq hrt) as [hcn _].
        destruct (IH (0 :: map S recs) (S q) (scons f γa) (scons (cur gT w ty γs (fun _ => ∅)) γs) bs
                    hok' hlets' (agree_scons_rec _ _ _ _ _ hagr) hsat ltac:(lia)
                    (htl _ hcn)) as [h1 [h2 h3]].
        assert (hdag : dagree gT (gV g0 kn mdecl R) w ty γs γa).
        { apply (dagree_of _ _ _ kn _ (precs recs)).
          - intros c u v. exact (sym (hc c u v)).
          - exact (genv_agree_sym _ _ _ hag).
          - exact (rtype_dom_noocc _ _ _ hrt).
          - exact hn1.
          - intros i hi. exact (sym (hagr i hi)). }
        split; [split; [exact hcn|exact h1]|]. split.
        -- refine (fequal2 (fun x y => x :: y) _ (trans _ h2)).
           ++ refine (trans (cur_ext_all _ _ _ _ _ (unc ty f) _) _).
              { intros e. cbn. rw Nat.eqb_refl. reflexivity. }
              refine (trans (dagree_cur _ _ _ _ _ _ _ hdag) _).
              exact (cur_unc _ _ _ _ _ (rtype_rshape _ _ _ hrt) hf).
           ++ apply merge_hext. intros p e hp. cbn. destruct (Nat.eqb_spec p q); [lia|reflexivity].
        -- intros p e he. destruct (Nat.eqb_spec p q) as [->|hne]; [|exact (h3 p e he)].
           have he' := transpS (fun X => e ∈ X) (dagree_dset _ _ _ _ _ _ hdag) he.
           refine (transpS (fun al => R wabs _ al _) _ (rec_child ty γa f e hrok hf he')).
           exact (dargs_agree (gV g0 kn mdecl R) gT w kn _ _ ty (precs recs) γa γs e hc hag
                    (rec_concl_pos_shape _ _ _ hrok) hn1 hagr).
Qed.

End Decomp.

(** ** The kinds of nodes of a block's trees *)

Lemma domw_bound kn gT w T γ bs q p e : e ∈ domw kn gT w T γ bs q p -> p < q + #|T|.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; cbn; [intros h; destruct (ZFinempty _ h)|].
  destruct (decl_body d); destruct (Nat.eqb_spec p q); try lia; intros h; have := IH _ _ _ h; lia.
Qed.

(** A bound on the number of constructors of each type of a block. *)
Definition kbound (mdecl : mutual_inductive_body) : nat :=
  S (fold_right (fun idecl acc => #|idecl.(ind_ctors)| + acc) 0 mdecl.(ind_bodies)).

Lemma kbound_lt mdecl j idecl :
  nth_error mdecl.(ind_bodies) j = Some idecl -> #|idecl.(ind_ctors)| < kbound mdecl.
Proof.
  unfold kbound. generalize (ind_bodies mdecl) as l. intros l.
  induction l as [|id l IH] in j |- *; [destruct j; discriminate|].
  destruct j as [|j]; cbn; intros h.
  - injection h as ->. lia.
  - specialize (IH j h). cbn in IH. lia.
Qed.

Lemma kind_div mdecl j k : k < kbound mdecl ->
  (j * kbound mdecl + k) / kbound mdecl = j /\ (j * kbound mdecl + k) mod kbound mdecl = k.
Proof.
  intros hk. have hK : kbound mdecl <> 0 by (unfold kbound; lia).
  split.
  - rw Nat.div_add_l; [exact hK|]. rw Nat.div_small; [exact hk|]. lia.
  - rw Nat.add_comm Nat.Div0.mod_add. now apply Nat.mod_small.
Qed.

Lemma kind_eq mdecl c c' :
  c / kbound mdecl = c' / kbound mdecl -> c mod kbound mdecl = c' mod kbound mdecl -> c = c'.
Proof.
  intros e1 e2. have hK : kbound mdecl <> 0 by (unfold kbound; lia).
  rw (Nat.div_mod_eq c (kbound mdecl)) (Nat.div_mod_eq c' (kbound mdecl)) e1 e2. reflexivity.
Qed.

Definition kctor (mdecl : mutual_inductive_body) (c : nat) : option constructor_body :=
  match nth_error mdecl.(ind_bodies) (c / kbound mdecl) with
  | Some idecl => nth_error idecl.(ind_ctors) (c mod kbound mdecl)
  | None => None
  end.

Lemma kctor_spec mdecl c cdecl : kctor mdecl c = Some cdecl ->
  exists idecl, nth_error mdecl.(ind_bodies) (c / kbound mdecl) = Some idecl /\
                nth_error idecl.(ind_ctors) (c mod kbound mdecl) = Some cdecl.
Proof.
  unfold kctor. destruct nth_error as [idecl|]; [|discriminate]. intros h. now exists idecl.
Qed.

Lemma kctor_of mdecl j idecl k cdecl :
  nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  kctor mdecl (j * kbound mdecl + k) = Some cdecl /\ (j * kbound mdecl + k) / kbound mdecl = j /\
  (j * kbound mdecl + k) mod kbound mdecl = k /\ j * kbound mdecl + k < #|mdecl.(ind_bodies)| * kbound mdecl.
Proof.
  intros hj hk.
  have hkl : k < kbound mdecl.
  { have := kbound_lt _ _ _ hj. apply nth_error_Some_length in hk. lia. }
  destruct (kind_div mdecl j k hkl) as [e1 e2].
  split; [unfold kctor; now rw e1 hj e2|]. split; [exact e1|]. split; [exact e2|].
  apply nth_error_Some_length in hj. nia.
Qed.

Section Kinds.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv : list ZFSet).

Definition kE0 : nat -> ZFSet := penv gT w mdecl pv.

Definition kNR (c : nat) : ZFSet :=
  match kctor mdecl c with Some cdecl => tset gT w (ctel cdecl) kE0 | None => ∅ end.

Definition knpos (c : nat) : nat :=
  match kctor mdecl c with Some cdecl => #|ctel cdecl| | None => 0 end.

Definition kDom (c p : nat) (nr : ZFSet) : ZFSet :=
  match kctor mdecl c with
  | Some cdecl => domw kn gT w (ctel cdecl) kE0 (dec (context_assumptions (ctel cdecl)) nr) 0 p
  | None => ∅
  end.

Definition kcb (c p : nat) : nat :=
  match kctor mdecl c with Some cdecl => cbw (ctel cdecl) 0 p | None => 0 end.

Definition kmkv (c : nat) (nr : ZFSet) (h : nat -> ZFSet -> ZFSet) : ZFSet :=
  match kctor mdecl c with
  | Some cdecl =>
    ⟨ tag (c mod kbound mdecl) ;
      enc (merge kn gT w (ctel cdecl) kE0 (dec (context_assumptions (ctel cdecl)) nr) h 0) ⟩
  | None => ∅
  end.

Definition kbd (c : nat) : nat := c / kbound mdecl.

Definition knsh : nat := #|mdecl.(ind_bodies)| * kbound mdecl.

End Kinds.

(** The sort of the [j]-th type of a block. *)
Definition ksort (mdecl : mutual_inductive_body) (j : nat) : sort :=
  match nth_error mdecl.(ind_bodies) j with Some idecl => idecl.(ind_sort) | None => Sort.type0 end.

(** What the typing of a recursive argument's conclusion of a constructor of
    the kind [c] says, given the levels [nl] of the block's types: the
    parameters fit, and the universe of the conclusion's type is included in
    the one of [c]'s type. *)
Definition kFit (gT : genv) (mdecl : mutual_inductive_body) (w : valuation) (nl : nat -> nat) (c : nat)
    (j : nat) (al : list ZFSet) : SProp :=
  pars_fit gT mdecl w al ∧ (𝕍 (nl j) ⊂ 𝕍 (nl (kbd mdecl c))).

(** The values of the arguments of a node in [gT]. *)
Lemma kNR_inv mdecl gT w pv c cdecl nr :
  kctor mdecl c = Some cdecl -> nr ∈ kNR mdecl gT w pv c ->
  exS (list ZFSet) (fun bs => nr ≡ enc bs ∧ #|bs| ≡ context_assumptions (ctel cdecl) ∧
    dec (context_assumptions (ctel cdecl)) nr ≡ bs ∧ tsat gT w (ctel cdecl) (kE0 mdecl gT w pv) bs).
Proof.
  intros hc hnr. unfold kNR in hnr. rw hc in hnr. apply in_tset in hnr.
  destruct hnr as [bs [e [hl hs]]]. apply (eqS_nat_elim _ _ _ hl). intros hl'.
  exists bs. split; [exact e|]. split; [exact hl|]. split; [|exact hs].
  refine (trans (fequal _ e) _). rw -hl'. apply dec_enc.
Qed.


(** ** The kinds of nodes at given parameters, one at a time *)

Section KindFacts.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv : list ZFSet) (n : nat).
Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).
Context (hrt : forall c cdecl, kctor mdecl c = Some cdecl -> rtypes kn #|mdecl.(ind_bodies)| (ctel cdecl)).
Context (adm : nat -> SProp).
Context (htall : forall c cdecl, adm c -> kctor mdecl c = Some cdecl ->
  tallD gT w (QT kn gT w n #|mdecl.(ind_bodies)|) (ctel cdecl) (kE0 mdecl gT w pv)).

Lemma kNR_small c : adm c -> kNR mdecl gT w pv c ∈ 𝕍 n.
Proof.
  intros ha. unfold kNR. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|apply empty_in_univ].
  apply tset_in_univ. apply (tallD_tsmall _ _ n (QT kn gT w n #|mdecl.(ind_bodies)|)); [|exact (htall _ _ ha hc)].
  intros t E h. exact (fstS h).
Qed.

Lemma kDom_small c p nr : adm c -> nr ∈ kNR mdecl gT w pv c -> kDom kn mdecl gT w pv c p nr ∈ 𝕍 n.
Proof.
  intros ha hnr. unfold kDom. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|apply empty_in_univ].
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs [_ [_ [ed hs]]]].
  refine (transpS (fun l => domw kn gT w _ _ l 0 p ∈ 𝕍 n) (sym ed) _).
  exact (domw_small kn gT w n _ _ _ _ _ _ (hrt _ _ hc) (htall _ _ ha hc) hs).
Qed.

Lemma kmkv_ext c nr h h' :
  (forall p d, p < knpos mdecl c -> d ∈ kDom kn mdecl gT w pv c p nr -> h p d ≡ h' p d) ->
  kmkv kn mdecl gT w pv c nr h ≡ kmkv kn mdecl gT w pv c nr h'.
Proof.
  intros he. unfold kmkv. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|reflexivity].
  apply fequal, fequal. apply merge_ext. intros p e hp. apply he; [|unfold kDom; rw hc; exact hp].
  unfold knpos. rw hc. have := domw_bound _ _ _ _ _ _ _ _ _ hp. lia.
Qed.

Lemma kmkv_small c nr h : adm c -> nr ∈ kNR mdecl gT w pv c ->
  (forall p d, p < knpos mdecl c -> d ∈ kDom kn mdecl gT w pv c p nr -> h p d ∈ 𝕍 n) ->
  kmkv kn mdecl gT w pv c nr h ∈ 𝕍 n.
Proof.
  intros ha hnr hh. unfold kmkv. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|apply empty_in_univ].
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs [_ [_ [ed hs]]]].
  apply setMkPair_sorting; [apply tag_in_univ|]. apply enc_in_univ.
  refine (transpS (fun l => all_in _ (merge kn gT w _ _ l h 0)) (sym ed) _).
  apply (merge_small kn gT w n _ _ _ _ _ _ (hrt _ _ hc) (htall _ _ ha hc) hs).
  intros p e he. apply hh; [|unfold kDom; rw hc; exact (transpS (fun l => e ∈ domw kn gT w _ _ l 0 p) (sym ed) he)].
  unfold knpos. rw hc. have := domw_bound _ _ _ _ _ _ _ _ _ he. lia.
Qed.

Lemma kmkv_inj c c' nr nr' h h' : kbd mdecl c = kbd mdecl c' ->
  nr ∈ kNR mdecl gT w pv c -> nr' ∈ kNR mdecl gT w pv c' ->
  kmkv kn mdecl gT w pv c nr h ≡ kmkv kn mdecl gT w pv c' nr' h' ->
  c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, d ∈ kDom kn mdecl gT w pv c p nr -> h p d ≡ h' p d).
Proof.
  intros hbd hnr hnr' e. unfold kmkv in e.
  destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|unfold kNR in hnr; rw hc in hnr; destruct (ZFinempty _ hnr)].
  destruct (kctor mdecl c') as [cdecl'|] eqn:hc'; [|unfold kNR in hnr'; rw hc' in hnr'; destruct (ZFinempty _ hnr')].
  destruct (pair_inj _ _ _ _ e) as [et eb].
  apply (eqS_nat_elim _ _ _ (tag_inj _ _ et)). intros hm.
  have ecc := kind_eq _ _ _ hbd hm. subst c'. rw hc in hc'. injection hc' as <-.
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs1 [e1 [hl1 [ed1 hs1]]]].
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr') as [bs2 [e2 [hl2 [ed2 hs2]]]].
  apply (eqS_nat_elim _ _ _ hl1). clear hl1. intros hl1.
  apply (eqS_nat_elim _ _ _ hl2). clear hl2. intros hl2.
  have em := enc_inj _ _ (eq_trans (merge_length _ _ _ _ _ _ _ _) (eq_sym (merge_length _ _ _ _ _ _ _ _))) eb.
  have em' := trans (trans (fequal (fun l => merge kn gT w _ _ l h 0) (sym ed1)) em)
                    (fequal (fun l => merge kn gT w _ _ l h' 0) ed2).
  destruct (merge_inj kn gT w hTbot _ _ _ _ _ _ _ _ (hrt _ _ hc) hs1 hs2 hl1 hl2 em') as [eb12 eh].
  split; [reflexivity|]. split; [exact (trans e1 (trans (fequal enc eb12) (sym e2)))|].
  intros p d hd. unfold kDom in hd. rw hc in hd. apply eh.
  exact (transpS (fun l => d ∈ domw kn gT w _ _ l 0 p) ed1 hd).
Qed.

End KindFacts.

(** ** Finite and countable unions *)

Lemma in_union_list_map {A : Set} (F : A -> ZFSet) l y (Q : SProp) :
  y ∈ union_list (map F l) -> (forall x, In x l -> y ∈ F x -> Q) -> Q.
Proof.
  induction l as [|x l IH]; cbn; [intros h; destruct (ZFinempty _ h)|].
  intros h hQ. apply inSetUnion in h. destruct h as [h|h].
  - exact (hQ x (or_introl eq_refl) h).
  - exact (IH h (fun x' hx => hQ x' (or_intror hx))).
Qed.

Lemma union_list_map_in {A : Set} (F : A -> ZFSet) l x y :
  In x l -> y ∈ F x -> y ∈ union_list (map F l).
Proof.
  induction l as [|x' l IH]; cbn; [intros []|]. intros [<-|hx] hy; apply inSetUnion; [left; exact hy|right].
  exact (IH hx hy).
Qed.

Lemma union_list_map_in_univ {A : Set} n (F : A -> ZFSet) l :
  (forall x, In x l -> F x ∈ 𝕍 n) -> union_list (map F l) ∈ 𝕍 n.
Proof.
  induction l as [|x l IH]; cbn; intros h; [apply empty_in_univ|].
  apply setUnion_typing; [exact (h x (or_introl eq_refl))|]. apply IH. intros x' hx. exact (h x' (or_intror hx)).
Qed.

Lemma union_repl_in_univ n A f : A ∈ 𝕍 n -> (∀ a ∈ A, f a ∈ 𝕍 n) -> ⋃ (repl A f) ∈ 𝕍 n.
Proof.
  intros hA hf. apply union_in_univ; [exact (repl_in_univ _ _ _ hA hf)|].
  intros y hy. apply in_repl in hy. destruct hy as [a [ha e]]. exact (transpS (fun X => X ∈ 𝕍 n) (sym e) (hf a ha)).
Qed.

Lemma some_guard_In {A : Type} (G : A -> SProp) (F : A -> ZFSet) l x v :
  In x l -> G x -> F x ≡ v -> some_guard (map (fun y => (G y, F y)) l) v.
Proof.
  induction l as [|y l IH]; cbn; [intros []|]. intros [<-|hx] hg hv; [left; split; [exact hg|exact hv]|right].
  exact (IH hx hg hv).
Qed.

Lemma dec_length k x : #|dec k x| = k.
Proof. induction k in x |- *; cbn; [reflexivity|]. now rw IHk. Qed.

(** ** Paths of reachable parameters

    With non-uniform parameters, the children of a node are values of the
    block at parameters computed from the node's datum and the child's
    index.  The parameters of a node are recorded by the path of small
    choices that leads to it from the root: the kind, the datum, the
    position and the index at each step.  The parameters themselves need
    not be small, the paths are. *)

Lemma comp_in_univ n A (φ : ZFSet -> SProp) : A ∈ 𝕍 n -> ZFcomp A φ ∈ 𝕍 n.
Proof. intros hA. refine (sub_in_univ _ _ _ _ hA). intros x hx. apply ZFincomp in hx. exact (fstS hx). Qed.

(** The kinds whose type's universe, given the levels [nl] of the block's
    types, is included in [𝕍 n]. *)
Definition kadm (mdecl : mutual_inductive_body) (nl : nat -> nat) (n : nat) (c : nat) : SProp :=
  𝕍 (nl (kbd mdecl c)) ⊂ 𝕍 n.

Section KindsNU.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv0 : list ZFSet).

(** The arguments of the conclusion of the [p]-th argument of the kind [c],
    at a node with datum [nr] and a tuple [d] of the argument's domains. *)
Definition kcarg (pv : list ZFSet) (c p : nat) (nr d : ZFSet) : list ZFSet :=
  match kctor mdecl c with
  | Some cdecl => cargw kn gT w (ctel cdecl) (kE0 mdecl gT w pv) (dec (context_assumptions (ctel cdecl)) nr) 0 p d
  | None => []
  end.

(** The parameters of the child. *)
Definition kcpar (pv : list ZFSet) (c p : nat) (nr d : ZFSet) : list ZFSet :=
  firstn mdecl.(ind_npars) (kcarg pv c p nr d).

(** A bound on the positions of all kinds. *)
Definition kP : nat := fold_right (fun c m => knpos mdecl c + m) 0 (seq 0 (knsh mdecl)).

Lemma knpos_le c : c < knsh mdecl -> knpos mdecl c <= kP.
Proof.
  intros hc. unfold kP. have hin : In c (seq 0 (knsh mdecl)) by (apply in_seq; lia).
  revert hin. generalize (seq 0 (knsh mdecl)). intros l. induction l as [|c' l IH]; cbn; [easy|].
  intros [->|h]; [lia|]. specialize (IH h). lia.
Qed.

Definition kstep (ρ : ZFSet) (c : nat) (nr : ZFSet) (p : nat) (d : ZFSet) : ZFSet :=
  ⟨ ρ ; ⟨ tag c ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩ ⟩.

Definition kgrid : list (nat * nat) := list_prod (seq 0 (knsh mdecl)) (seq 0 kP).

Lemma in_kgrid c p : c < knsh mdecl -> p < kP -> In (c, p) kgrid.
Proof. intros hc hp. apply in_prod; apply in_seq; lia. Qed.

Lemma in_kgrid_inv cp : In cp kgrid -> cp.1 < knsh mdecl /\ cp.2 < kP.
Proof. destruct cp as [c p]. intros h. apply in_prod_iff in h as [h1 h2]. apply in_seq in h1, h2. cbn. lia. Qed.

(** The parameters at the end of a step, read off the step. *)
Definition kendS (s : ZFSet) (pv : list ZFSet) : ZFSet :=
  choose (map (fun cp => (pfst s ≡ tag cp.1 ∧ pfst (psnd (psnd s)) ≡ tag cp.2,
                          enc (kcpar pv cp.1 cp.2 (pfst (psnd s)) (psnd (psnd (psnd s)))))) kgrid).

(** The parameters at the end of a path of length [k], encoded. *)
Fixpoint kend (k : nat) (ρ : ZFSet) : ZFSet :=
  match k with
  | 0 => enc pv0
  | S k => kendS (psnd ρ) (dec mdecl.(ind_npars) (kend k (pfst ρ)))
  end.

Definition kpv (k : nat) (ρ : ZFSet) : list ZFSet := dec mdecl.(ind_npars) (kend k ρ).

Lemma kend_step k ρ c nr p d : c < knsh mdecl -> p < kP ->
  kend (S k) (kstep ρ c nr p d) ≡ enc (kcpar (kpv k ρ) c p nr d).
Proof.
  intros hc hp. cbn [kend]. unfold kpv.
  refine (trans (fequal2 (fun a b => kendS b (dec mdecl.(ind_npars) (kend k a))) (pfst_pair _ _) (psnd_pair _ _)) _).
  set (s := ⟨ tag c ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩).
  assert (e1 : pfst s ≡ tag c) by exact (pfst_pair _ _).
  assert (e2 : pfst (psnd s) ≡ nr) by exact (trans (fequal pfst (psnd_pair _ _)) (pfst_pair _ _)).
  assert (e3 : pfst (psnd (psnd s)) ≡ tag p)
    by exact (trans (fequal (fun x => pfst (psnd x)) (psnd_pair _ _)) (trans (fequal pfst (psnd_pair _ _)) (pfst_pair _ _))).
  assert (e4 : psnd (psnd (psnd s)) ≡ d)
    by exact (trans (fequal (fun x => psnd (psnd x)) (psnd_pair _ _)) (trans (fequal psnd (psnd_pair _ _)) (psnd_pair _ _))).
  unfold kendS. apply choose_eq.
  - generalize kgrid. intros l. induction l as [|[c' p'] l IH]; cbn; [exact ttS|].
    split; [|exact IH]. intros [g1 g2].
    destruct (tag_inj _ _ (trans (sym e1) g1)). destruct (tag_inj _ _ (trans (sym e3) g2)).
    exact (fequal2 (fun a b => enc (kcpar _ c p a b)) e2 e4).
  - apply (some_guard_In _ _ _ (c, p)); [exact (in_kgrid c p hc hp)|split; [exact e1|exact e3]|].
    exact (fequal2 (fun a b => enc (kcpar _ c p a b)) e2 e4).
Qed.

Context (nl : nat -> nat) (n : nat).

(** The paths of length [k], through kinds whose type is in [𝕍 n]. *)
Fixpoint kPaths (k : nat) : ZFSet :=
  match k with
  | 0 => setSingl ∅
  | S k => union_list (map (fun cp =>
             ⋃ (repl (ZFcomp (kPaths k) (fun ρ => kadm mdecl nl n cp.1)) (fun ρ =>
               ⋃ (repl (kNR mdecl gT w (kpv k ρ) cp.1) (fun nr =>
                 repl (kDom kn mdecl gT w (kpv k ρ) cp.1 cp.2 nr) (fun d => kstep ρ cp.1 nr cp.2 d))))))
           kgrid)
  end.

Lemma in_kPaths_S k ρ' : ρ' ∈ kPaths (S k) ->
  exS nat (fun c => ltS c (knsh mdecl) ∧ kadm mdecl nl n c ∧ exS nat (fun p => ltS p kP ∧
    exS ZFSet (fun ρ => ρ ∈ kPaths k ∧ exS ZFSet (fun nr => nr ∈ kNR mdecl gT w (kpv k ρ) c ∧
      exS ZFSet (fun d => d ∈ kDom kn mdecl gT w (kpv k ρ) c p nr ∧ kstep ρ c nr p d ≡ ρ'))))).
Proof.
  cbn [kPaths]. intros h. apply (in_union_list_map _ _ _ _ h). intros [c p] hcp h'. clear h. rename h' into h.
  destruct (in_kgrid_inv _ hcp) as [hc hp]. cbn in hc, hp, h.
  apply ZFinunion in h. destruct h as [X [hX h]]. apply in_repl in hX. destruct hX as [ρ [hρ e]].
  apply ZFincomp in hρ. destruct hρ as [hρ ha].
  exists c. split; [exact (lt_ltS _ _ hc)|]. split; [exact ha|]. exists p. split; [exact (lt_ltS _ _ hp)|].
  have h1 := transpS (fun Y => ρ' ∈ Y) e h. apply ZFinunion in h1. destruct h1 as [Y [hY h1]].
  apply in_repl in hY. destruct hY as [nr [hnr e']].
  have h2 := transpS (fun Z => ρ' ∈ Z) e' h1. apply in_repl in h2. destruct h2 as [d [hd e'']].
  exists ρ. split; [exact hρ|]. exists nr. split; [exact hnr|]. exists d. split; [exact hd|exact (sym e'')].
Qed.

Lemma kstep_in k ρ c nr p d : ρ ∈ kPaths k -> c < knsh mdecl -> kadm mdecl nl n c -> p < kP ->
  nr ∈ kNR mdecl gT w (kpv k ρ) c -> d ∈ kDom kn mdecl gT w (kpv k ρ) c p nr ->
  kstep ρ c nr p d ∈ kPaths (S k).
Proof.
  intros hρ hc ha hp hnr hd. cbn [kPaths].
  apply (union_list_map_in _ _ (c, p)); [exact (in_kgrid c p hc hp)|]. cbn.
  assert (hρ' : ρ ∈ ZFcomp (kPaths k) (fun ρ => kadm mdecl nl n c)) by (apply ZFincomp; split; [exact hρ|exact ha]).
  apply ZFinunion. eexists. split; [exact (repl_in _ _ ρ hρ')|].
  apply ZFinunion. eexists. split; [exact (repl_in (kNR mdecl gT w (kpv k ρ) c) _ nr hnr)|].
  exact (repl_in _ (fun d => kstep ρ c nr p d) d hd).
Qed.

(** Where the parameters fit and the constructors' arguments are typed, the
    parameters of the children fit, so do the parameters at the end of
    every path, and the paths of each length form a small set. *)
Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).
Context (hpt : forall c cdecl, kctor mdecl c = Some cdecl ->
  ptypes kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (ctel cdecl)).
Context (htallf : forall pv c cdecl, #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (nl (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w nl c))
    (ctel cdecl) (kE0 mdecl gT w pv)).
Context (hpv0 : #|pv0| = context_assumptions mdecl.(ind_params)).
Context (hfit0 : tsat gT w (ptel mdecl) junk pv0).

Lemma kpv_length k ρ : #|kpv k ρ| = context_assumptions mdecl.(ind_params).
Proof. unfold kpv. rw dec_length. exact hnp. Qed.

Lemma khrt c cdecl : kctor mdecl c = Some cdecl -> rtypes kn #|mdecl.(ind_bodies)| (ctel cdecl).
Proof. intros hc. exact (ptypes_rtypes _ _ _ _ (hpt c cdecl hc)). Qed.

Lemma khtall pv : #|pv| = context_assumptions mdecl.(ind_params) -> tsat gT w (ptel mdecl) junk pv ->
  forall c cdecl, kadm mdecl nl n c -> kctor mdecl c = Some cdecl ->
  tallD gT w (QT kn gT w n #|mdecl.(ind_bodies)|) (ctel cdecl) (kE0 mdecl gT w pv).
Proof.
  intros hl hs c cdecl ha hc.
  apply (tallD_impl _ _ (QTf kn gT w (nl (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w nl c)));
    [|exact (htallf pv c cdecl hl hs hc)].
  intros t E h. exact (QT_incl _ _ _ _ _ _ _ _ ha (fstS h)).
Qed.

Lemma kcarg_fit pv c p nr d : #|pv| = context_assumptions mdecl.(ind_params) -> tsat gT w (ptel mdecl) junk pv ->
  nr ∈ kNR mdecl gT w pv c -> d ∈ kDom kn mdecl gT w pv c p nr ->
  kFit gT mdecl w nl c (kcb mdecl c p) (kcarg pv c p nr d).
Proof.
  intros hl hs hnr hd. unfold kDom in hd. unfold kcarg, kcb.
  destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|destruct (ZFinempty _ hd)].
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs [_ [_ [ed hbs]]]].
  have hd' := transpS (fun l => d ∈ domw kn gT w _ _ l 0 p) ed hd.
  refine (transpS (fun l => kFit gT mdecl w nl c (cbw (ctel cdecl) 0 p) (cargw kn gT w _ _ l 0 p d)) (sym ed) _).
  exact (cargw_fit kn gT w _ _ _ _ _ _ _ _ _ _ (hpt c cdecl hc) (htallf pv c cdecl hl hs hc) hbs hd').
Qed.

Lemma kpv_step k ρ c nr p d : c < knsh mdecl -> p < kP ->
  mdecl.(ind_npars) <= #|kcarg (kpv k ρ) c p nr d| ->
  kpv (S k) (kstep ρ c nr p d) ≡ kcpar (kpv k ρ) c p nr d.
Proof.
  intros hc hp hl. unfold kpv at 1. refine (trans (fequal _ (kend_step k ρ c nr p d hc hp)) _).
  have hl' : #|kcpar (kpv k ρ) c p nr d| = mdecl.(ind_npars)
    by (unfold kcpar; rw length_firstn; exact (Nat.min_l _ _ hl)).
  rw -{1}hl'. apply dec_enc.
Qed.

(** Fitting preservation. *)
Lemma kfit k ρ : ρ ∈ kPaths k -> tsat gT w (ptel mdecl) junk (kpv k ρ).
Proof.
  induction k as [|k IH] in ρ |- *.
  - intros _. unfold kpv. cbn [kend].
    refine (transpS (fun l => tsat gT w (ptel mdecl) junk l) (sym _) hfit0).
    rw hnp -hpv0. apply dec_enc.
  - intros h. destruct (in_kPaths_S k ρ h) as [c [hc [_ [p [hp [ρ0 [hρ0 [nr [hnr [d [hd e]]]]]]]]]]].
    destruct e. have hc' := ltS_lt _ _ hc. have hp' := ltS_lt _ _ hp.
    have hf := kcarg_fit (kpv k ρ0) c p nr d (kpv_length k ρ0) (IH ρ0 hρ0) hnr hd.
    destruct hf as [[hle hs] _].
    have hle' : mdecl.(ind_npars) <= #|kcarg (kpv k ρ0) c p nr d|.
    { destruct (Nat.leb_spec mdecl.(ind_npars) #|kcarg (kpv k ρ0) c p nr d|); [exact H|destruct hle]. }
    refine (transpS (fun l => tsat gT w (ptel mdecl) junk l) (sym (kpv_step k ρ0 c nr p d hc' hp' hle')) hs).
Qed.

Lemma kNR_small' k ρ c : ρ ∈ kPaths k -> kadm mdecl nl n c -> kNR mdecl gT w (kpv k ρ) c ∈ 𝕍 n.
Proof. intros hρ. exact (kNR_small kn mdecl gT w _ n _ (khtall _ (kpv_length k ρ) (kfit k ρ hρ)) c). Qed.

Lemma kDom_small' k ρ c p nr : ρ ∈ kPaths k -> kadm mdecl nl n c -> nr ∈ kNR mdecl gT w (kpv k ρ) c ->
  kDom kn mdecl gT w (kpv k ρ) c p nr ∈ 𝕍 n.
Proof. intros hρ. exact (kDom_small kn mdecl gT w _ n khrt _ (khtall _ (kpv_length k ρ) (kfit k ρ hρ)) c p nr). Qed.

Lemma kPaths_small k : kPaths k ∈ 𝕍 n.
Proof.
  induction k as [|k IH]; cbn [kPaths]; [apply setSingl_sorting, empty_in_univ|].
  apply union_list_map_in_univ. intros [c p] _. cbn.
  apply union_repl_in_univ; [exact (comp_in_univ _ _ _ IH)|]. intros ρ hρ.
  apply ZFincomp in hρ. destruct hρ as [hρ ha].
  apply union_repl_in_univ; [exact (kNR_small' k ρ c hρ ha)|]. intros nr hnr.
  apply repl_in_univ; [exact (kDom_small' k ρ c p nr hρ ha hnr)|]. intros d hd. unfold kstep.
  apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hρ IH)|].
  apply setMkPair_sorting; [apply tag_in_univ|].
  apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hnr (kNR_small' k ρ c hρ ha))|].
  apply setMkPair_sorting; [apply tag_in_univ|].
  exact (ZFuniv_trans _ _ _ hd (kDom_small' k ρ c p nr hρ ha hnr)).
Qed.

End KindsNU.

(** ** Families indexed by paths, closed under the nodes *)

Section KindsBoundNU.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv0 : list ZFSet).
Context (nl : nat -> nat) (n : nat).

Abbreviation kpv' := (kpv kn mdecl gT w pv0).
Abbreviation kPaths' := (kPaths kn mdecl gT w pv0 nl n).

(** A family indexed by the length of a path, the path and a type of the
    block, closed under the nodes: a node at the end of a path, whose
    children are in the family at the paths one step further, is in the
    family at its path, for the kinds whose type is in [𝕍 n]. *)
Definition kclosed' (Sb : nat -> ZFSet -> nat -> ZFSet) : SProp :=
  forall k ρ c nr h, ρ ∈ kPaths' k -> c < knsh mdecl -> kadm mdecl nl n c -> nr ∈ kNR mdecl gT w (kpv' k ρ) c ->
    (forall p d, p < knpos mdecl c -> d ∈ kDom kn mdecl gT w (kpv' k ρ) c p nr ->
       h p d ∈ Sb (S k) (kstep ρ c nr p d) (kcb mdecl c p)) ->
    kmkv kn mdecl gT w (kpv' k ρ) c nr h ∈ Sb k ρ (kbd mdecl c).

Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).
Context (hpt : forall c cdecl, kctor mdecl c = Some cdecl ->
  ptypes kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (ctel cdecl)).
Context (htallf : forall pv c cdecl, #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (nl (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w nl c))
    (ctel cdecl) (kE0 mdecl gT w pv)).
Context (hpv0 : #|pv0| = context_assumptions mdecl.(ind_params)).
Context (hfit0 : tsat gT w (ptel mdecl) junk pv0).

Definition kKd (k : nat) : ZFSet :=
  union_list (map (fun c => repl (ZFcomp (kPaths' k) (fun ρ => kadm mdecl nl n c)) (fun ρ => ⟨ ρ ; tag c ⟩)) (seq 0 (knsh mdecl))).
Definition kbdd (k : nat) (x : ZFSet) : ZFSet := ⟨ pfst x ; tsel (knsh mdecl) (psnd x) (fun c => tag (kbd mdecl c)) ⟩.
Definition kNRd (k : nat) (x : ZFSet) : ZFSet := tsel (knsh mdecl) (psnd x) (fun c => kNR mdecl gT w (kpv' k (pfst x)) c).
Definition kDomd (k : nat) (x : ZFSet) (p : nat) (nr : ZFSet) : ZFSet :=
  tsel (knsh mdecl) (psnd x) (fun c => if p <? knpos mdecl c then kDom kn mdecl gT w (kpv' k (pfst x)) c p nr else ∅).
Definition kcbd (k : nat) (x : ZFSet) (p : nat) (nr d : ZFSet) : ZFSet :=
  ⟨ ⟨ pfst x ; ⟨ psnd x ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩ ⟩ ; tsel (knsh mdecl) (psnd x) (fun c => tag (kcb mdecl c p)) ⟩.
Definition kmkvd (k : nat) (x nr : ZFSet) (h : nat -> ZFSet -> ZFSet) : ZFSet :=
  tsel (knsh mdecl) (psnd x) (fun c => kmkv kn mdecl gT w (kpv' k (pfst x)) c nr h).

Lemma in_kKd k x : x ∈ kKd k -> exS nat (fun c => ltS c (knsh mdecl) ∧ kadm mdecl nl n c ∧
  exS ZFSet (fun ρ => ρ ∈ kPaths' k ∧ ⟨ ρ ; tag c ⟩ ≡ x)).
Proof.
  unfold kKd. intros h. apply in_union_seq in h. destruct h as [c [hc h]].
  apply in_repl in h. destruct h as [ρ [hρ e]]. apply ZFincomp in hρ. destruct hρ as [hρ ha]. exists c. split.
  - apply lt_ltS. destruct (Nat.leb_spec 0 c), (Nat.ltb_spec c (0 + knsh mdecl)); cbn in hc; try destruct hc; lia.
  - split; [exact ha|]. exists ρ. split; [exact hρ|exact (sym e)].
Qed.

Lemma kKd_in k ρ c : c < knsh mdecl -> kadm mdecl nl n c -> ρ ∈ kPaths' k -> ⟨ ρ ; tag c ⟩ ∈ kKd k.
Proof.
  intros hc ha hρ. unfold kKd. apply in_union_seq. exists c. split.
  - destruct (Nat.leb_spec 0 c), (Nat.ltb_spec c (0 + knsh mdecl)); try lia. exact ttS.
  - assert (hρ' : ρ ∈ ZFcomp (kPaths' k) (fun ρ => kadm mdecl nl n c)) by (apply ZFincomp; split; [exact hρ|exact ha]).
    exact (repl_in _ (fun ρ => ⟨ ρ ; tag c ⟩) ρ hρ').
Qed.

Lemma tsel_pair {A : Set} (F : A -> nat -> ZFSet) (G : ZFSet -> A) ρ c : c < knsh mdecl ->
  tsel (knsh mdecl) (psnd ⟨ ρ ; tag c ⟩) (F (G (pfst ⟨ ρ ; tag c ⟩))) ≡ F (G ρ) c.
Proof.
  intros hc. refine (trans (fequal2 (fun a b => tsel (knsh mdecl) b (F (G a))) (pfst_pair _ _) (psnd_pair _ _)) _).
  exact (tsel_tag _ _ _ hc).
Qed.

Lemma kNRd_eq k ρ c : c < knsh mdecl -> kNRd k ⟨ ρ ; tag c ⟩ ≡ kNR mdecl gT w (kpv' k ρ) c.
Proof. intros hc. exact (tsel_pair (fun r c => kNR mdecl gT w (kpv' k r) c) (fun r => r) ρ c hc). Qed.

Lemma kDomd_eq k ρ c p nr : c < knsh mdecl ->
  kDomd k ⟨ ρ ; tag c ⟩ p nr ≡ (if p <? knpos mdecl c then kDom kn mdecl gT w (kpv' k ρ) c p nr else ∅).
Proof.
  intros hc.
  exact (tsel_pair (fun r c => if p <? knpos mdecl c then kDom kn mdecl gT w (kpv' k r) c p nr else ∅)
           (fun r => r) ρ c hc).
Qed.

Lemma kmkvd_eq k ρ c nr h : c < knsh mdecl -> kmkvd k ⟨ ρ ; tag c ⟩ nr h ≡ kmkv kn mdecl gT w (kpv' k ρ) c nr h.
Proof. intros hc. exact (tsel_pair (fun r c => kmkv kn mdecl gT w (kpv' k r) c nr h) (fun r => r) ρ c hc). Qed.

Lemma kbdd_eq k ρ c : c < knsh mdecl -> kbdd k ⟨ ρ ; tag c ⟩ ≡ ⟨ ρ ; tag (kbd mdecl c) ⟩.
Proof.
  intros hc. unfold kbdd. refine (fequal2 ZFpair (pfst_pair _ _) _).
  refine (trans (fequal (fun b => tsel (knsh mdecl) b _) (psnd_pair _ _)) _). exact (tsel_tag _ _ _ hc).
Qed.

Lemma kcbd_eq k ρ c p nr d : c < knsh mdecl ->
  kcbd k ⟨ ρ ; tag c ⟩ p nr d ≡ ⟨ kstep ρ c nr p d ; tag (kcb mdecl c p) ⟩.
Proof.
  intros hc. unfold kcbd, kstep.
  refine (fequal2 ZFpair (fequal2 (fun a b => ⟨ a ; ⟨ b ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩ ⟩) (pfst_pair _ _) (psnd_pair _ _)) _).
  refine (trans (fequal (fun b => tsel (knsh mdecl) b _) (psnd_pair _ _)) _). exact (tsel_tag _ _ _ hc).
Qed.

Lemma kDomd_inv k ρ c p nr d : c < knsh mdecl -> d ∈ kDomd k ⟨ ρ ; tag c ⟩ p nr ->
  p < knpos mdecl c /\ Box (d ∈ kDom kn mdecl gT w (kpv' k ρ) c p nr).
Proof.
  intros hc hd. have hd' := transpS (fun X => d ∈ X) (kDomd_eq k ρ c p nr hc) hd. cbn beta in hd'.
  destruct (Nat.ltb_spec p (knpos mdecl c)); [split; [easy|exact (box hd')]|destruct (ZFinempty _ hd')].
Qed.

Lemma kDomd_in k ρ c p nr d : c < knsh mdecl -> p < knpos mdecl c ->
  d ∈ kDom kn mdecl gT w (kpv' k ρ) c p nr -> d ∈ kDomd k ⟨ ρ ; tag c ⟩ p nr.
Proof.
  intros hc hp hd. refine (transpS (fun X => d ∈ X) (sym (kDomd_eq k ρ c p nr hc)) _). cbn beta.
  rw (proj2 (Nat.ltb_lt _ _) hp). exact hd.
Qed.

Lemma kbound_exists' :
  exS (nat -> ZFSet -> nat -> ZFSet) (fun Sb => (forall k ρ j, Sb k ρ j ∈ 𝕍 n) ∧ kclosed' Sb).
Proof.
  have hrt := khrt kn mdecl hpt.
  have hfit := kfit kn mdecl gT w pv0 nl n hnp hpt htallf hpv0 hfit0.
  have htl := fun k ρ hρ => khtall kn mdecl gT w nl n htallf (kpv' k ρ) (kpv_length kn mdecl gT w pv0 hnp k ρ) (hfit k ρ hρ).
  have hPs := kPaths_small kn mdecl gT w pv0 nl n hnp hpt htallf hpv0 hfit0.
  destruct (W_bound_nat n kKd kbdd kNRd (kP mdecl) kDomd kcbd kmkvd) as [Sb [hS hcl]].
  - intros k. unfold kKd. apply union_seq_in_univ. intros c _ _.
    apply repl_in_univ; [exact (comp_in_univ _ _ _ (hPs k))|]. intros ρ hρ.
    apply ZFincomp in hρ. destruct hρ as [hρ _].
    apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hρ (hPs k))|apply tag_in_univ].
  - intros k x hx. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kbdd_eq k ρ c hc')) _).
    apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hρ (hPs k))|apply tag_in_univ].
  - intros k x hx. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kNRd_eq k ρ c hc')) _).
    exact (kNR_small kn mdecl gT w _ n _ (htl k ρ hρ) c ha).
  - intros k x p nr hx _ hnr. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    have hnr' := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kDomd_eq k ρ c p nr hc')) _). cbn beta.
    destruct (p <? knpos mdecl c); [exact (kDom_small kn mdecl gT w _ n hrt _ (htl k ρ hρ) c p nr ha hnr')|apply empty_in_univ].
  - intros k x p nr d hx hp hnr hd. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    have hnr' := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    destruct (kDomd_inv k ρ c p nr d hc' hd) as [hp' [hd']].
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kcbd_eq k ρ c p nr d hc')) _).
    apply setMkPair_sorting; [|apply tag_in_univ].
    exact (ZFuniv_trans _ _ _ (kstep_in kn mdecl gT w pv0 nl n k ρ c nr p d hρ hc' ha hp hnr' hd') (hPs (S k))).
  - intros k x nr h h' hx hnr _ he. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    have hnr' := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    refine (trans (kmkvd_eq k ρ c nr h hc') (trans _ (sym (kmkvd_eq k ρ c nr h' hc')))).
    apply kmkv_ext. intros p d hp hd. apply he; [have := knpos_le mdecl c hc'; lia|exact (kDomd_in k ρ c p nr d hc' hp hd)].
  - intros k x nr h hx hnr hh. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    have hnr' := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kmkvd_eq k ρ c nr h hc')) _).
    apply (kmkv_small kn mdecl gT w _ n hrt _ (htl k ρ hρ) c nr h ha hnr'). intros p d hp hd.
    apply hh; [have := knpos_le mdecl c hc'; lia|exact (kDomd_in k ρ c p nr d hc' hp hd)].
  - intros k x x' nr nr' h h' hx hx' hbd hnr hnr' _ _ e.
    destruct (in_kKd k x hx) as [c [hc [_ [ρ [hρ ex]]]]]. destruct ex. have hc' := ltS_lt _ _ hc.
    destruct (in_kKd k x' hx') as [c' [hc2 [_ [ρ' [hρ' ex']]]]]. destruct ex'. have hc2' := ltS_lt _ _ hc2.
    destruct (pair_inj _ _ _ _ (trans (sym (kbdd_eq k ρ c hc')) (trans hbd (kbdd_eq k ρ' c' hc2')))) as [eρ eb].
    destruct eρ.
    have hnr1 := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    have hnr2 := transpS (fun X => nr' ∈ X) (kNRd_eq k ρ c' hc2') hnr'.
    have e' := trans (sym (kmkvd_eq k ρ c nr h hc')) (trans e (kmkvd_eq k ρ c' nr' h' hc2')).
    apply (eqS_nat_elim _ _ _ (tag_inj _ _ eb)). intros eb'.
    destruct (kmkv_inj kn mdecl gT w _ hTbot hrt c c' nr nr' h h' eb' hnr1 hnr2 e') as [ec [enr eh]].
    split; [exact (fequal (fun c => ⟨ ρ ; tag c ⟩) ec)|]. split; [exact enr|].
    intros p d _ hd. destruct (kDomd_inv k ρ c p nr d hc' hd) as [_ [hd']]. exact (eh p d hd').
  - exists (fun k ρ j => Sb k ⟨ ρ ; tag j ⟩). split; [intros k ρ j; exact (hS _ _)|].
    intros k ρ c nr h hρ hc ha hnr hch.
    have hnr' := transpS (fun X => nr ∈ X) (sym (kNRd_eq k ρ c hc)) hnr.
    have hm := hcl k ⟨ ρ ; tag c ⟩ nr h (kKd_in k ρ c hc ha hρ) hnr'.
    refine (transp2S (fun X Y => X ∈ Sb k Y) (kmkvd_eq k ρ c nr h hc) (kbdd_eq k ρ c hc) (hm _)).
    intros p d _ hd. destruct (kDomd_inv k ρ c p nr d hc hd) as [hp [hd']].
    refine (transpS (fun X => h p d ∈ Sb (S k) X) (sym (kcbd_eq k ρ c p nr d hc)) _).
    exact (hch p d hp hd').
Qed.

End KindsBoundNU.

(** ** The values of a recursive block are in every family closed under the
    nodes *)

Section KindIn.
Context (kn : kername) (mdecl : mutual_inductive_body) (g0 gT : genv) (w : valuation)
  (pv0 : list ZFSet) (nl : nat -> nat) (n : nat) (R : vfam).
Context (hc : forall c u v, g0.(g_const) c u v ≡ gT.(g_const) c u v).
Context (hag : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT).
Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hparT : tagree (gV g0 kn mdecl R) w gT w (ptel mdecl)).
Context (hrel : forall c cdecl, kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl)).
Context (hrelv : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false).
Context (htallf : forall pv c cdecl, #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (nl (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w nl c))
    (ctel cdecl) (kE0 mdecl gT w pv)).
Context (hpv0 : #|pv0| = context_assumptions mdecl.(ind_params)).
Context (hfit0 : tsat gT w (ptel mdecl) junk pv0).

Lemma khpt c cdecl : kctor mdecl c = Some cdecl ->
  ptypes kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (ctel cdecl).
Proof. intros hk. exact (rec_args_ptypes _ _ _ _ (proj1 (hrel c cdecl hk))). Qed.

(** A value of the block at the parameters at the end of a path is in a
    family closed under the nodes, if its children, values of the block at
    the parameters at the end of the paths one step further, are; for a
    type of the block in [𝕍 n], whose children's types are then in [𝕍 n]. *)
Lemma kind_in Sb k ρ j idecl args x :
  kclosed' kn mdecl gT w pv0 nl n Sb -> ρ ∈ kPaths kn mdecl gT w pv0 nl n k -> 𝕍 (nl j) ⊂ 𝕍 n ->
  (forall ρ' j' args' y, ρ' ∈ kPaths kn mdecl gT w pv0 nl n (S k) -> 𝕍 (nl j') ⊂ 𝕍 n ->
     firstn mdecl.(ind_npars) args' ≡ kpv kn mdecl gT w pv0 (S k) ρ' ->
     R (wabs mdecl w) j' args' y -> y ∈ Sb (S k) ρ' j') ->
  nth_error mdecl.(ind_bodies) j = Some idecl ->
  firstn mdecl.(ind_npars) args ≡ kpv kn mdecl gT w pv0 k ρ ->
  x ∈ ind_sem_v (gV g0 kn mdecl R) mdecl idecl w args -> x ∈ Sb k ρ j.
Proof.
  intros hS hρ hjn hch hj hpv' hx.
  set (pv := kpv kn mdecl gT w pv0 k ρ) in *.
  have hpvl : #|pv| = context_assumptions mdecl.(ind_params) := kpv_length kn mdecl gT w pv0 hnp k ρ.
  have hfit := kfit kn mdecl gT w pv0 nl n hnp khpt htallf hpv0 hfit0 k ρ hρ.
  apply in_ind_sem_v in hx. destruct hx as [kc [bs [ex hfitc]]].
  unfold ctor_fits in hfitc. destruct (nth_error (ind_ctors idecl) kc) as [cdecl|] eqn:hk; [|destruct hfitc].
  destruct hfitc as [hl [hs _]].
  destruct (kctor_of _ _ _ _ _ hj hk) as [hkc [ediv [emod hlt]]].
  set (c := j * kbound mdecl + kc) in *.
  assert (ha : kadm mdecl nl n c) by (unfold kadm, kbd; rw ediv; exact hjn).
  have hs' := transpS (fun p => tsat (gV g0 kn mdecl R) w (ctel cdecl) (penv (gV g0 kn mdecl R) w mdecl p) bs)
                hpv' hs.
  apply (eqS_nat_elim _ _ _ hl). intros hl'.
  destruct (hrel _ _ hkc) as [hok hlets].
  have hl'' : #|bs| = context_assumptions (ctel cdecl) by (unfold ctel; rw context_assumptions_rev; exact hl').
  have hpen := penv_agree _ _ _ _ mdecl pv hparT.
  destruct (decomp kn mdecl g0 gT w R hc hag n (ctel cdecl) [] 0
              (penv (gV g0 kn mdecl R) w mdecl pv) (kE0 mdecl gT w pv) bs hok hlets
              (fun i _ => hpen i) hs' hl'' (khtall kn mdecl gT w nl n htallf pv hpvl hfit c cdecl ha hkc))
    as [h1 [h2 h3]].
  set (sh := shadow kn gT w (ctel cdecl) (kE0 mdecl gT w pv) bs) in *.
  have hshl := shadow_length kn gT w (ctel cdecl) (kE0 mdecl gT w pv) bs. fold sh in hshl.
  assert (hnr : enc sh ∈ kNR mdecl gT w pv c).
  { unfold kNR. rw hkc. apply in_tset. exists sh. split; [reflexivity|]. split; [rw hshl; reflexivity|].
    exact h1. }
  assert (hdec : dec (context_assumptions (ctel cdecl)) (enc sh) ≡ sh).
  { rw -hshl. apply dec_enc. }
  have hcl := hS k ρ c (enc sh) (hact (ctel cdecl) bs 0) hρ hlt ha hnr.
  unfold kmkv, kbd, knpos, kcb in hcl. rw hkc ediv emod in hcl.
  refine (transpS (fun y => y ∈ Sb k ρ j) (sym ex) _).
  unfold ctor_val. rw (hrelv _ _ hj).
  refine (transpS (fun l => ⟨ tag kc ; enc l ⟩ ∈ Sb k ρ j) h2 _).
  refine (transpS (fun l => ⟨ tag kc ; enc (merge kn gT w (ctel cdecl) (kE0 mdecl gT w pv) l _ 0) ⟩ ∈ Sb k ρ j)
            hdec _).
  apply hcl. intros p d hp hdk.
  assert (hd : d ∈ domw kn gT w (ctel cdecl) (kE0 mdecl gT w pv) (dec (context_assumptions (ctel cdecl)) (enc sh)) 0 p)
    by (unfold kDom in hdk; rw hkc in hdk; exact hdk).
  have hd' := transpS (fun l => d ∈ domw kn gT w _ _ l 0 p) hdec hd.
  have hp' : p < kP mdecl.
  { have hle0 := knpos_le mdecl c hlt. unfold knpos in hle0. rw hkc in hle0. lia. }
  destruct (kcarg_fit kn mdecl gT w nl khpt htallf pv c p (enc sh) d hpvl hfit hnr hdk) as [[hle _] hlv].
  unfold kcb, kbd in hlv. rw hkc ediv in hlv.
  have hle' : mdecl.(ind_npars) <= #|kcarg kn mdecl gT w pv c p (enc sh) d|.
  { destruct (Nat.leb_spec mdecl.(ind_npars) #|kcarg kn mdecl gT w pv c p (enc sh) d|); [exact H|destruct hle]. }
  apply (hch (kstep ρ c (enc sh) p d) (cbw (ctel cdecl) 0 p) (cargw kn gT w (ctel cdecl) (kE0 mdecl gT w pv) sh 0 p d)).
  - exact (kstep_in kn mdecl gT w pv0 nl n k ρ c (enc sh) p d hρ hlt ha hp' hnr hdk).
  - intros X hX. exact (hjn _ (hlv _ hX)).
  - refine (sym (trans (kpv_step kn mdecl gT w pv0 k ρ c (enc sh) p d hlt hp' hle') _)).
    unfold kcpar, kcarg. rw hkc. exact (fequal (fun l => firstn mdecl.(ind_npars) (cargw kn gT w _ _ l 0 p d)) hdec).
  - exact (h3 p d hd').
Qed.

End KindIn.

Section LfpBound.
Context (kn : kername) (mdecl : mutual_inductive_body) (g0 gT : genv) (nlvl : valuation -> nat -> nat).
Context (hg0 : genv_ok g0).
Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hpar : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl)).
Context (hmono : ctor_mono g0 kn mdecl).
Context (hc : forall c u v, g0.(g_const) c u v ≡ gT.(g_const) c u v).
Context (hag : forall R, genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT).
Context (hparT : forall R w, tagree (gV g0 kn mdecl R) w gT w (ptel mdecl)).
Context (hrel : forall c cdecl, kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl)).
Context (hrelv : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false).
(** The valuations where the typing of the constructors' arguments is
    known: they agree with their normal form, at which the recursive
    occurrences are read. *)
Context (Gd : valuation -> Prop).
Context (hGd_inv : forall w w', vagree w w' -> Gd w -> Gd w').
Context (hGd_norm : forall w, Gd w -> vagree w (wabs mdecl w)).
Context (htallf : forall w pv c cdecl, Gd w -> #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (nlvl w (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w (nlvl w) c))
    (ctel cdecl) (kE0 mdecl gT w pv)).

(** The values of the least fixed point that are, where the typing is
    known, in every family closed under the nodes whose types are in a
    universe [𝕍 n] including their type's, at the end of every path from
    parameters that fit to their own parameters. *)
Definition Rgood : vfam :=
  fun w j args x => block_lfp g0 kn mdecl w j args x ∧
    (Gd w -> forall w', vagree w w' -> forall n, 𝕍 (nlvl w' j) ⊂ 𝕍 n ->
       forall pv0, #|pv0| = context_assumptions mdecl.(ind_params) ->
       tsat gT w' (ptel mdecl) junk pv0 -> forall k ρ, ρ ∈ kPaths kn mdecl gT w' pv0 (nlvl w') n k ->
       kpv kn mdecl gT w' pv0 k ρ ≡ firstn mdecl.(ind_npars) args ->
       forall Sb, kclosed' kn mdecl gT w' pv0 (nlvl w') n Sb -> x ∈ Sb k ρ j).

Lemma vagree_trans' w1 w2 w3 : vagree w1 w2 -> vagree w2 w3 -> vagree w1 w3.
Proof. intros [h1 h2] [h3 h4]. split; intros; [now rw h1 h3|now rw h2 h4]. Qed.

Lemma Rgood_inv : vfam_inv Rgood.
Proof.
  intros w w2 hw j args x [hL hS]. split; [exact (block_lfp_inv g0 kn mdecl w w2 hw j args x hL)|].
  intros hG w' hw'. apply (hS (hGd_inv _ _ (vagree_sym' _ _ hw) hG) w' (vagree_trans' _ _ _ hw hw')).
Qed.

Lemma Rgood_closed : vfam_le (blockΨ g0 kn mdecl Rgood) Rgood.
Proof.
  intros w j args x hΨ. split.
  - apply (block_lfp_closed g0 kn mdecl hnp hpar hmono).
    refine (blockΨ_mono g0 kn mdecl hnp hpar hmono Rgood _ _ (fun _ _ _ _ y => y) w j args x hΨ).
    intros w0 j0 a0 x0 h. exact (fstS h).
  - intros hG w' hw n hjn pv0 hpv0 hfit0 k ρ hρ hend Sb hS.
    have hΨ' := blockΨ_inv g0 kn mdecl hg0 Rgood Rgood_inv w w' hw j args x hΨ.
    unfold blockΨ in hΨ'. destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|destruct hΨ'].
    destruct hΨ' as [hle [hp [hx _]]].
    have hG' := hGd_inv _ _ hw hG.
    apply (kind_in kn mdecl g0 gT w' pv0 (nlvl w') n Rgood hc (hag Rgood) hnp (hparT Rgood w') hrel hrelv
             (fun pv c cdecl hpv hs hc' => htallf w' pv c cdecl hG' hpv hs hc') hpv0 hfit0
             Sb k ρ j idecl args x hS hρ hjn); [|exact hj|exact (sym hend)|exact hx].
    intros ρ' j' args' y hρ' hj' hpars' hR.
    exact (sndS hR (hGd_inv _ _ (hGd_norm _ hG') hG') w' (vagree_sym' _ _ (hGd_norm _ hG')) n hj' pv0 hpv0 hfit0
             (S k) ρ' hρ' (sym hpars') Sb hS).
Qed.

(** Where the typing is known, a type of the block is within every family
    closed under the nodes in a universe including its own, at the end of a
    path from parameters that fit to its parameters. *)
Lemma lfp_in_closed w j args x pv0 n k ρ Sb :
  Gd w -> 𝕍 (nlvl w j) ⊂ 𝕍 n -> #|pv0| = context_assumptions mdecl.(ind_params) -> tsat gT w (ptel mdecl) junk pv0 ->
  ρ ∈ kPaths kn mdecl gT w pv0 (nlvl w) n k -> kpv kn mdecl gT w pv0 k ρ ≡ firstn mdecl.(ind_npars) args ->
  kclosed' kn mdecl gT w pv0 (nlvl w) n Sb -> block_lfp g0 kn mdecl w j args x -> x ∈ Sb k ρ j.
Proof.
  intros hG hjn hpv0 hfit0 hρ he hS hx.
  have h := block_lfp_least_le g0 kn mdecl hmono Rgood Rgood_inv Rgood_closed (fun _ _ _ _ y => fstS y) w j args x hx.
  exact (sndS h hG w (vagree_sym' _ _ (vagree_sym' _ _ (conj (fun _ => eq_refl) (fun _ => eq_refl))))
           n hjn pv0 hpv0 hfit0 k ρ hρ he Sb hS).
Qed.

End LfpBound.

(** ** Valuations at their normal form *)

Lemma satisfies_vagree w w' φ : vagree w w' -> satisfies w φ -> satisfies w' φ.
Proof.
  intros hv h c hc. specialize (h c hc).
  destruct h; constructor; now rw -?(val_agree _ _ _ hv).
Qed.

Lemma wabs_vagree mdecl w w' : vagree w w' -> vagree (wabs mdecl w) (wabs mdecl w').
Proof. intros hv. split; [exact (proj1 hv)|]. intros i. cbn. now apply val_agree. Qed.

(** At an instance of the right length, the valuation of a block's terms is
    its own normal form. *)
Lemma wabs_normal mdecl u v :
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  vagree (subst_instance_valuation u v) (wabs mdecl (subst_instance_valuation u v)).
Proof.
  intros hl. split; [reflexivity|]. intros i.
  have h := proj2 (inst_agree_abstract u (ind_universes mdecl) v hl) i.
  rw nth_subst_instance_val in h. cbn. exact (eq_sym h).
Qed.

(** ** Arguments that agree in two interpretations *)

(** The assumptions' types and the [let]s' bodies of a telescope, the only
    terms of it the model reads, agree in two interpretations. *)
Fixpoint tagreeA g1 v1 g2 v2 (T : list context_decl) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => (forall γ, interp g1 v1 γ b ≡ interp g2 v2 γ b) ∧ tagreeA g1 v1 g2 v2 T
    | None => (forall γ, interp g1 v1 γ d.(decl_type) ≡ interp g2 v2 γ d.(decl_type)) ∧ tagreeA g1 v1 g2 v2 T
    end
  end.

Lemma tenv_agreeA g1 v1 g2 v2 T γ γ' bs :
  tagreeA g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  forall i, tenv g1 v1 T γ bs i ≡ tenv g2 v2 T γ' bs i.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ e; exact e|].
  destruct (decl_body d) as [b|].
  - intros [hb ha] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [_ ha] e. apply IH; [exact ha|]. apply scons_ext; [reflexivity|exact e].
Qed.

Lemma tsmall_agreeA g1 v1 g2 v2 n T γ γ' :
  tagreeA g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsmall g1 v1 n T γ -> tsmall g2 v2 n T γ'.
Proof.
  induction T as [|d T IH] in γ, γ' |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [hb ha] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2].
    pose proof (trans (hty γ) (interp_ext g2 v2 (decl_type d) _ _ e)) as et.
    split.
    + exact (transpS (fun X => X ∈ 𝕍 n) et h1).
    + intros a ha'. apply (IH _ _ ha (scons_ext _ _ _ _ (eqS_refl a) e)).
      apply h2. exact (transpS (fun X => a ∈ X) (sym et) ha').
Qed.

Lemma tsat_agreeA g1 v1 g2 v2 T γ γ' bs :
  tagreeA g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsat g1 v1 T γ bs -> tsat g2 v2 T γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [hb ha] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2]. split.
    + exact (transpS (fun X => _ ∈ X) (trans (hty γ) (interp_ext _ _ _ _ _ e)) h1).
    + exact (IH _ _ _ ha (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

Lemma tagreeA_sym g1 v1 g2 v2 T : tagreeA g1 v1 g2 v2 T -> tagreeA g2 v2 g1 v1 T.
Proof.
  induction T as [|d T IH]; cbn; [easy|].
  destruct (decl_body d); intros [h1 h2]; (split; [intros γ; exact (sym (h1 γ))|exact (IH h2)]).
Qed.

(** A recursive argument's type is read alike by two interpretations that
    agree but on the block's constructors and matches. *)
Lemma interp_rec_genv kn mdecl g1 g2 v t γ :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  (forall ind u v args, g1.(g_ind) ind u v args ≡ g2.(g_ind) ind u v args) ->
  rec_concl_strong kn mdecl t -> interp g1 v γ t ≡ interp g2 v γ t.
Proof.
  intros hc hg hi. induction t in γ |- *; cbn [rec_concl_strong]; try discriminate.
  - intros h. apply andb_prop in h as [hA hB].
    have eA := interp_genv_noocc g1 g2 v t1 γ kn hc hg hA.
    cbn. destruct Sort.is_propositional.
    + apply propPi_ext; [exact eA|]. intros a _. exact (IHt2 _ hB).
    + apply setPi_ext; [exact eA|]. intros a _. exact (IHt2 _ hB).
  - intros h. apply andb_prop in h as [prefix body].
    apply andb_prop in prefix as [value domain].
    have eb := interp_genv_noocc g1 g2 v t1 γ kn hc hg value.
    cbn. destruct eb. exact (IHt3 _ body).
  - intros h. apply andb_prop in h as [_ hl].
    cbn. refine (trans (hi _ _ _ _) _). apply fequal.
    exact (map_interp_noocc _ _ _ _ _ _ hc hg hl).
Qed.

Lemma genv_agree_refl P g : genv_agree P g g.
Proof. split; [|split; [|split]]; intros; reflexivity. Qed.

Lemma tagreeA_rec kn mdecl g1 g2 v recs T :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  (forall ind u v args, g1.(g_ind) ind u v args ≡ g2.(g_ind) ind u v args) ->
  rec_args_strong kn mdecl recs T ->
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) T ->
  tagreeA g1 v g2 v T.
Proof.
  intros hc hg hi. induction T as [|d T IH] in recs |- *; intros hok hl; cbn; [exact ttS|].
  destruct (rec_args_cons _ _ _ _ _ hok) as [_ [_ [hrc hok']]].
  inversion hl as [|? ? hd hl']; subst.
  destruct (decl_body d) as [b|] eqn:hb; cbn in hd.
  - split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hd)|exact (IH _ hok' hl')].
  - split; [|exact (IH _ hok' hl')]. intros γ.
    destruct (no_ind_occ kn (decl_type d)) eqn:hno.
    + exact (interp_genv_noocc _ _ _ _ γ kn hc hg hno).
    + exact (interp_rec_genv kn mdecl _ _ _ _ γ hc hg hi (hrc eq_refl)).
Qed.

(** ** Fields read alike without the block's syntax (run 250)

    [tkfree kn k T]: the terms of the telescope [T] that the model reads (an
    assumption's type, a [let]'s body) mention the block [kn] at most as an
    inductive type, never through its constructors, matches or projections.
    Two interpretations that agree but on the block's constructors and matches
    read such a telescope alike, whatever their fibres, so this covers a field
    in which a container is applied to the block. *)
Definition kfree_name kn : kername -> bool := fun c => negb (kn == c).

Fixpoint tkfree kn (k : nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    wfm2 (fun _ _ => true) (kfree_name kn) k
      (match d.(decl_body) with Some b => b | None => d.(decl_type) end) && tkfree kn (S k) T
  end.

Lemma tkfree_app_inv kn k T1 T2 :
  tkfree kn k (T1 ++ T2) -> tkfree kn k T1 && tkfree kn (#|T1| + k) T2.
Proof.
  induction T1 as [|d T1 IH] in k |- *; cbn; [intros h; exact h|].
  intros h. apply andb_prop in h as [h1 h2]. apply IH in h2. apply andb_prop in h2 as [h2 h3].
  rw h1 h2. cbn. replace (S (#|T1| + k)) with (#|T1| + S k) by lia. exact h3.
Qed.

(** A constructor all of whose parameters, arguments and conclusion are so. *)
Definition ctor_kfree kn mdecl i cdecl : bool :=
  tkfree kn 0 (ptel mdecl ++ ctel cdecl) &&
  wfm2 (fun _ _ => true) (kfree_name kn) #|ptel mdecl ++ ctel cdecl| (cstr_concl kn mdecl i cdecl).

Lemma tagreeA_kfree kn g1 g2 v k T :
  genv_agree2 (fun _ _ => true) (kfree_name kn) g1 g2 -> tkfree kn k T -> tagreeA g1 v g2 v T.
Proof.
  intros hg. induction T as [|d T IH] in k |- *; cbn; [intros; exact ttS|].
  intros h. apply andb_prop in h as [hd hT].
  destruct (decl_body d) as [b|]; (split; [|exact (IH _ hT)]); intros γ.
  - destruct (interp_genv2_box g1 g2 v b _ _ hg) as [hi]. exact (hi k γ hd).
  - destruct (interp_genv2_box g1 g2 v (decl_type d) _ _ hg) as [hi]. exact (hi k γ hd).
Qed.

Lemma ctor_kfree_transfer kn mdecl i cdecl g1 g2 v γ bs :
  genv_agree2 (fun _ _ => true) (kfree_name kn) g1 g2 -> ctor_kfree kn mdecl i cdecl ->
  forall ind u l, cstr_concl kn mdecl i cdecl = tInd ind u l ->
  (tsat g1 v (ptel mdecl ++ ctel cdecl) γ bs -> tsat g2 v (ptel mdecl ++ ctel cdecl) γ bs) ∧
  map (interp g1 v (tenv g1 v (ptel mdecl ++ ctel cdecl) γ bs)) l ≡
    map (interp g2 v (tenv g2 v (ptel mdecl ++ ctel cdecl) γ bs)) l.
Proof.
  intros hg h ind u l e. apply andb_prop in h as [hT hc]. rw e in hc. cbn in hc.
  have ha := tagreeA_kfree kn g1 g2 v 0 _ hg hT.
  split; [exact (tsat_agreeA _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _))|].
  have he := tenv_agreeA _ _ _ _ _ γ γ bs ha (fun _ => eqS_refl _).
  clear e.
  induction l as [|t l IHl]; cbn in hc |- *; [reflexivity|].
  apply andb_prop in hc as [ht hl].
  refine (fequal2 (fun x y => x :: y) _ (IHl hl)).
  destruct (interp_genv2_box g1 g2 v t _ _ hg) as [hi].
  exact (trans (hi _ _ ht) (interp_ext _ _ _ _ _ he)).
Qed.

(** ** A recursive block in [Type] checked against its arities *)

(** The trivial family: the types of the block hold [∅] only. *)
Definition Tfam : vfam := fun _ _ _ x => x ≡ ∅.

Lemma Tfam_inv : vfam_inv Tfam.
Proof. intros w w' _ j args x h. exact h. Qed.

Lemma rel_block_body kn mdecl j idecl :
  rel_block kn mdecl -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false /\
  Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) cdecl.(cstr_args) /\
                       rec_args_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors).
Proof.
  intros h hj. unfold rel_block in h. eapply Forall_forall in h; [|exact (nth_error_In _ _ hj)].
  destruct h as [h1 h2]. now split.

Qed.

(** ** Fields that are proofs *)

Lemma sorts_ctx_sorts {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us -> map decl_sort (filter is_ass Δ) = us.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn.
  - destruct us; [reflexivity|intros []].
  - intros [h _]. exact (IH _ h).
  - destruct us as [|u us]; [intros []|]. intros [h [_ [e]]]. rw (IH _ h). now rw e.
Qed.

Section Props.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

(** The values of the arguments whose sort is a proposition are the one
    proof. *)
Lemma sorts_ctx_props Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v γ bs, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  tsat g v (List.rev Δ) γ bs -> #|bs| = context_assumptions Δ ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts Δ) Sort.type0) -> nth j bs ∅ ≡ ∅.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v γ bs _ _ _ hl j hj. cbn in hl. lia.
  - intros [hΔ _] v γ bs hv hγ hs hl j hj hp.
    apply tsat_app in hs. destruct hs as [hs _].
    exact (IH _ hΔ v γ bs hv hγ hs hl j hj hp).
  - destruct us as [|u us]; [intros []|]. intros [hΔ [hjd e]] v γ bs hv hγ hs hl j hj hp.
    cbn in hl. apply tsat_app in hs. destruct hs as [hs1 hs2].
    have hca : context_assumptions (List.rev Δ) = context_assumptions Δ by apply context_assumptions_rev.
    have has : asorts ({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |} :: Δ) =
               asorts Δ ++ [s] by reflexivity.
    rw has in hp.
    destruct (Nat.ltb_spec j (context_assumptions Δ)) as [hjl|hjl].
    + rw app_nth1 in hp; [rw asorts_length; lia|].
      assert (hs1' : tsat g v (List.rev Δ) γ (firstn (context_assumptions Δ) bs)).
      { apply (tsat_args_app _ _ _ _ _ (skipn (context_assumptions Δ) bs)); [rw length_firstn; lia|].
        now rw firstn_skipn. }
      have h := IH _ hΔ v γ _ hv hγ hs1' ltac:(rw length_firstn; lia) j ltac:(rw length_firstn; lia) hp.
      rw nth_firstn in h. destruct (Nat.ltb_spec j (context_assumptions Δ)); [exact h|lia].
    + replace j with (context_assumptions Δ) in * by lia.
      rw app_nth2 in hp; [rw asorts_length; lia|]. rw asorts_length Nat.sub_diag in hp. cbn in hp.
      rw hca in hs2. cbn in hs2. destruct hs2 as [hb _].
      set (E := tenv g v (List.rev Δ) γ bs) in *.
      assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
      { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
        have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
      have hsat := sorts_ctx_sat Σ g hsnd Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hs1).
      destruct (lift_sort hjd) as [hty _]. destruct (hsnd _ _ _ hty) as [_ [hm]].
      pose proof (hm v E hv hsat) as hX. rw interp_tSort interp_sort_prop in hX; [exact hp|].
      have hnth : forall (l : list ZFSet) n, nth n l ∅ = hd ∅ (skipn n l).
      { clear. intros l. induction l as [|b l IH]; intros [|n]; cbn; try reflexivity.
        all: rw ?skipn_nil ?skipn_S; try reflexivity. apply IH. }
      rw hnth. exact (in_prop_empty _ _ hX hb).
Qed.

End Props.



(** ** The relevant block, generically (run 221)

    [ro_*] facts about a relevant block in [Type] over any interpretation
    [g] of the declarations before it, for any premise [Sp] of the model
    records ([GM]); [ModelBlocks] uses them through [GMB.block_ok_of]. *)
Module GMRel.
Section Gen.
Context {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gsh : GuardShape} {g : genv} (Sp : global_env -> universes_decl -> valuation -> Prop)
  (hS : forall Σ φ v, satisfies v (global_ext_constraints (Σ, φ)) -> Sp Σ φ v)
  (hSu : forall univs d rest retro φ v,
     Sp (mk_global_env univs (d :: rest) retro) φ v -> Sp (mk_global_env univs rest retro) φ v)
  (GS : forall cf : checker_flags, @guard_sound cf gc).

Section RelOk.
Context {cf : checker_flags} {gcc : GuardCheckerCorrect} {psh : PositivityShape} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (kn : kername) (mdecl : mutual_inductive_body) (rest : global_declarations).
Context (wfr : wf (mk_global_env univs rest retro)) (hfresh : fresh_global kn rest).
Context (IH : genv_model Sp (mk_global_env univs rest retro) g).
Context (hud : on_udecl univs mdecl.(ind_universes)).
Context (hoi : on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl).
Context (hrel : rel_block kn mdecl).
Context (hma : genv_model Sp (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) (block_step g kn (arities_decl mdecl))).

Abbreviation Σr := (mk_global_env univs rest retro).
Abbreviation Σa := (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro).
Abbreviation g0 := (block_base (g) kn mdecl).
Abbreviation gT := (GM.gAr g kn mdecl Tfam).
Abbreviation L := (block_lfp (block_base (g) kn mdecl) kn mdecl).
Abbreviation nb := #|mdecl.(ind_bodies)|.

Lemma ro_sndr : (forall Γ t T, (Σr, mdecl.(ind_universes)) ⨾ Γ ⊢ t : T ->
  Pty (Σr, mdecl.(ind_universes)) (g) Γ t T).
Proof. exact (fst (gm_sound_in Sp hS (GS _) _ _ (ind_universes mdecl) _ IH wfr eq_refl)). Qed.

Lemma ro_hp : tclosed (declared_name Σr) 0 (List.rev mdecl.(ind_params)).
Proof. exact (wfl_tclosed _ _ ro_sndr _ (onParams hoi)). Qed.

Lemma ro_hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params).
Proof. exact (eq_sym (onNpars hoi)). Qed.

Lemma ro_hctor i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl ->
  ∑ (hb : on_ind_body (lift_typing typing) (Σr, mdecl.(ind_universes)) kn mdecl i idecl) cunivs,
    (nth_error (ind_cunivs hb) k = Some cunivs) ×
    on_constructor (lift_typing typing) (Σr, mdecl.(ind_universes)) kn mdecl i idecl (ind_indices idecl) cdecl cunivs.
Proof.
  intros hn hk.
  have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
  destruct (All2_nth_error_Some _ _ (onConstructors hb) hk) as [cunivs [hc oc]].
  exact (hb; (cunivs; (hc, oc))).
Qed.

(** *** Plain blocks

    The facts below read the block's syntax through [plain_positivity]: the
    fixed point's smallness [ro_hX] and the agreement [ro_agree] of the two
    interpretations on the constructors' arguments.  The lemmas after the
    section take these two facts as hypotheses, so that a block whose fields
    are not plain (a container applied to the block) supplies them otherwise
    (run 250). *)
Section Plain.
Context (hpp : plain_positivity kn mdecl).

Lemma ro_hpos i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl ->
  postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl).
Proof.
  intros hn hk. destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
  eapply postel_of_ctor; [exact (plain_tel_ctor _ _ _ _ _ _ hpp hn hk)|exact oc|].
  eapply psh_ctor; [exact hoi|exact hn|exact hk].
Qed.

Lemma ro_hplain i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl -> plain_tel kn (ctel cdecl).
Proof.
  intros hn hk. have h := plain_tel_ctor _ _ _ _ _ _ hpp hn hk.
  unfold ctel, plain_tel. apply Forall_rev. exact (proj1 (proj1 (List.Forall_app _ _ _) h)).
Qed.

(** The constructors' arguments of a relevant body are in its universe. *)
Lemma ro_hq i idecl k cdecl v (hn : nth_error (ind_bodies mdecl) i = Some idecl)
    (hk : nth_error (ind_ctors idecl) k = Some cdecl) :
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  forall s, In s (projT1 (projT2 (ro_hctor i idecl k cdecl hn hk))) ->
  forall X, X ∈ interp_sort v s -> X ∈ 𝕍 (lvl v (ind_sort idecl)).
Proof.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]]. cbn.
  intros hv hps. pose proof (ind_sorts hb) as [_ [hsm]]. revert hsm hps.
  destruct (ind_sort idecl) as [| |u']; cbn; [discriminate|discriminate|].
  intros hsm _ s hs X hX.
  have hall := proj1 (Forall_forall _ _) hsm cunivs (nth_error_In _ _ hcu).
  have hle := proj1 (Forall_forall _ _) hall s hs.
  destruct hle as [hprop|hle].
  { rw (interp_sort_prop v s hprop) in hX. apply sub_oneS_in_univ. now apply ZFinpower. }
  destruct s as [| |u]; cbn in hle; try contradiction. cbn in hX |- *.
  exact (univ_le_incl (hle v hv) X hX).
Qed.

Lemma ro_rest_agree X : genv_agree (declared_name Σr) (g) (GM.gAr g kn mdecl X).
Proof. exact (GM.gV_agree_rest' (g:=g) univs retro kn mdecl (arities_decl mdecl) rest X hfresh). Qed.

Lemma ro_rest_agree' R : genv_agree (declared_name Σr) (gV g0 kn mdecl R) (g).
Proof. exact (GM.gV_agree_rest (g:=g) univs retro kn mdecl rest R hfresh). Qed.

Lemma ro_ptel g1 g2 w :
  genv_agree (declared_name Σr) g1 (g) -> genv_agree (declared_name Σr) g2 (g) ->
  tagree g1 w g2 w (ptel mdecl).
Proof.
  intros h1 h2. apply (tagree_tclosed (declared_name Σr) _ _ w 0); [|exact ro_hp].
  exact (genv_agree_trans _ _ _ _ h1 (genv_agree_sym _ _ _ h2)).
Qed.

(** The parameters' values satisfy the parameters' context in the arities,
    read off any family. *)
Lemma ro_psat X w pv :
  satisfies w (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  tsat (GM.gAr g kn mdecl X) w (ptel mdecl) junk pv ->
  sat_ctx (GM.gAr g kn mdecl X) w (penv (GM.gAr g kn mdecl X) w mdecl pv) (ind_params mdecl).
Proof.
  intros hv hs.
  have ha := ro_ptel (GM.gAr g kn mdecl X) (g) w
               (genv_agree_sym _ _ _ (ro_rest_agree X)) (genv_agree_refl _ _).
  have hfr := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  have h := params_sat _ _ ro_sndr _ w pv (onParams hoi) hv hfr.
  apply (sat_ctx_genv _ _ _ _ _ _ (ro_rest_agree X) ro_hp) in h.
  refine (sat_ctx_ext _ _ _ _ _ _ h). intros i. apply sym. exact (penv_agree _ _ _ _ _ _ ha i).
Qed.

(** The arities read off the trivial family are sound. *)
Lemma ro_sndT :
  (forall Γ t T, (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ t : T -> Pty (Σa, mdecl.(ind_universes)) gT Γ t T) ×
  (forall Γ  t u A, (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ t ≡ u : A ->
     Pcm (Σa, mdecl.(ind_universes)) gT Γ  t u A).
Proof.
  apply (GM.arities_rec_sound Sp hS GS univs retro kn mdecl rest _ Tfam wfr hfresh IH hma Tfam_inv
    (gs_fix (GS _) (_, _) _)).
  intros u v j idecl args _ _ _ _ _. apply sub_oneS_in_univ.
  intros x hx. apply ZFincomp in hx. apply in_oneS. exact (sndS hx).
Qed.

Lemma ro_hTbot v γ ind u l x : inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅.
Proof.
  intros hk hx. cbn in hx. rw hk eqb_refl in hx. apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma ro_hbotT v γ ind u l : inductive_mind ind = kn -> inductive_ind ind < nb ->
  ∅ ∈ interp gT v γ (tInd ind u l).
Proof.
  intros hk hj. cbn. rw hk eqb_refl. apply ZFincomp. split; [|reflexivity].
  unfold bbnd. destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:e.
  - destruct Sort.is_propositional; [exact empty_in_oneS|apply empty_in_univ].
  - apply nth_error_None in e. lia.
Qed.

Lemma ro_hag R : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u w args h. now rw (fr _ h).
  - intros ind k u w args h. unfold ctor_of. now rw (fr _ h).
  - intros ind k u w pv cv h. unfold branch_of. now rw (fr _ h).
Qed.

Lemma ro_kctor c cdecl : kctor mdecl c = Some cdecl ->
  ∑ j idecl k, (nth_error mdecl.(ind_bodies) j = Some idecl) × (nth_error idecl.(ind_ctors) k = Some cdecl).
Proof.
  unfold kctor. destruct nth_error as [idecl|] eqn:hj; [|discriminate]. intros hk.
  exact (_; (idecl; (_; (hj, hk)))).
Qed.

Lemma ro_hrel c cdecl : kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl).
Proof.
  intros hc. destruct (ro_kctor c cdecl hc) as [j [idecl [k [hj hk]]]].
  destruct (rel_block_body _ _ _ _ hrel hj) as [_ h].
  eapply Forall_forall in h; [|exact (nth_error_In _ _ hk)]. destruct h as [h1 h2].
  split; [exact (rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hj hk) h2 (ro_hplain _ _ _ _ hj hk))|]. unfold ctel. now apply Forall_rev.
Qed.

Lemma ro_hrelv j idecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false.
Proof. intros hj. exact (proj1 (rel_block_body _ _ _ _ hrel hj)). Qed.

Definition ro_Gd (w : valuation) : Prop :=
  vagree w (wabs mdecl w) /\ satisfies w (global_ext_constraints (Σa, mdecl.(ind_universes))).

Lemma ro_Gd_inv w w' : vagree w w' -> ro_Gd w -> ro_Gd w'.
Proof.
  intros hw [h1 h2]. split; [|exact (satisfies_vagree _ _ _ hw h2)].
  exact (vagree_trans' _ _ _ (vagree_sym' _ _ hw) (vagree_trans' _ _ _ h1 (wabs_vagree _ _ _ hw))).
Qed.

(** ** The parameters of the recursive arguments fit *)

Lemma ro_gTok : genv_ok gT.
Proof. exact (gV_ok _ kn mdecl (block_base_ok _ kn _ ((gm_ok _ _ _ IH))) Tfam Tfam_inv). Qed.

(** What the typing of a recursive argument's conclusion says of its
    arguments and its type of the block, within the universe [n]: the
    parameters fit, read at the block's own instance, and the type's
    universe is included in [𝕍 n]. *)
Definition ro_Fit (n : nat) (v : valuation) (j : nat) (al : list ZFSet) : SProp :=
  pars_fit gT mdecl (wabs mdecl v) al ∧ (interp_sort (wabs mdecl v) (ksort mdecl j) ⊂ 𝕍 n).

Lemma ro_hleaf n Γ ind l T v γ : inductive_mind ind = kn ->
  (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ tInd ind (abstract_ind_instance mdecl) l : T ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) -> sat_ctx gT v γ Γ ->
  (∀ X ∈ interp gT v γ T, X ∈ 𝕍 n) ->
  ro_Fit n v (inductive_ind ind) (map (interp gT v γ) l).
Proof.
  intros hk ht hv hγ hTn.
  destruct (ind_tsat _ gT (fst ro_sndT) (snd ro_sndT) _ _ _ _ _ ht) as [m [idecl [hd [hlen [[hs] [hT]]]]]].
  have hcl := gm_closed _ _ _ hma _ _ _ hd.
  destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh (proj1 hd)) as [[_ e]|[hne _]];
    [|contradiction].
  injection e as e. subst m.
  set (av := map (interp gT v γ) l).
  split.
  - destruct (ind_telescope_split gT ro_gTok v _ _ idecl γ av (ic_npars _ _ _ hcl) (hs v γ hv hγ)) as [hp _].
    have hpf := params_fit (Σa, mdecl.(ind_universes)) gT _ _ γ _ (ic_params _ _ _ hcl) hp.
    split; [|exact hpf].
    have hlen' : (arities_decl mdecl).(ind_npars) <= #|av|.
    { unfold av. rw length_map hlen (ic_npars _ _ _ hcl).
      unfold ind_telescope. rw context_assumptions_rev context_assumptions_subst_instance.
      rw context_assumptions_app. lia. }
    cbn in hlen'. destruct (Nat.leb_spec mdecl.(ind_npars) #|av|); [exact ttS|lia].
  - intros X hX. apply hTn. refine (transpS (fun Y => X ∈ Y) (sym (hT v γ hv hγ)) _).
    have hj := proj2 hd. unfold arities_decl in hj. cbn [ind_bodies] in hj. rw nth_error_map in hj.
    unfold ksort in hX. destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl0|]; [|discriminate].
    injection hj as <-. cbn [ind_sort arities_body]. unfold wabs in hX.
    unfold interp_sort in hX |- *. rw subst_instance_sort_val'. exact hX.
Qed.

Lemma ro_ksort_rel j : Sort.is_propositional (ksort mdecl j) = false.
Proof.
  unfold ksort. destruct (nth_error (ind_bodies mdecl) j) eqn:hj; [exact (ro_hrelv _ _ hj)|reflexivity].
Qed.

(** The level of each type of the block. *)
Definition ro_nlv (w : valuation) (j : nat) : nat := lvl w (ksort mdecl j).

(** The typing of the constructors' arguments, in the universe of the
    constructor's type, with the fitting of the parameters of the recursive
    arguments' conclusions and the inclusion of their types' universes. *)
Lemma ro_htallf_body w pv c cdecl : ro_Gd w -> #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (ro_nlv w (kbd mdecl c)) nb (abstract_ind_instance mdecl) (kFit gT mdecl w (ro_nlv w) c))
    (ctel cdecl) (kE0 mdecl gT w pv).
Proof.
  intros [hw hv] hpv hs hc. unfold kctor in hc.
  destruct (nth_error (ind_bodies mdecl) (c / kbound mdecl)) as [idecl|] eqn:hj; [|discriminate].
  assert (el : ro_nlv w (kbd mdecl c) = lvl w (ind_sort idecl)) by (unfold ro_nlv, ksort, kbd; now rw hj).
  have hq := ro_hq _ idecl _ cdecl w hj hc hv (ro_hrelv _ _ hj).
  destruct (ro_hctor _ idecl _ cdecl hj hc) as [hb [cunivs [hcu oc]]]. cbn in hq.
  rw el.
  apply (sorts_ctx_tallD _ gT (fst ro_sndT) _ _ _ _ (on_cargs oc) w hv); [|exact (ro_psat Tfam w pv hv hs)].
  intros Γ' t s ht hs' E hE.
  have hct := fun hr => canon_typed' _ gT (fst ro_sndT) (snd ro_sndT) kn nb (lvl w (ind_sort idecl))
                          (abstract_ind_instance mdecl) (ro_Fit (lvl w (ind_sort idecl))) ro_hbotT
                          (ro_hleaf (lvl w (ind_sort idecl))) t Γ' (tSort s) hr ht.
  split; [split|].
  - destruct (fst ro_sndT _ _ _ ht) as [_ [hm]]. exact (hq s hs' _ (hm w E hv hE)).
  - intros hr. destruct (hct hr) as [hcn].
    destruct (hcn w E hv hE (fun X hX => hq s hs' X hX)) as [h1 [h2 _]]. split; [exact h1|exact h2].
  - intros hps e he. destruct (hct (pos_shape_rtype _ _ _ _ hps)) as [hcn].
    destruct (sndS (sndS (hcn w E hv hE (fun X hX => hq s hs' X hX))) hps e he) as [hf hl].
    split; [exact (pars_fit_vagree _ _ _ _ _ ro_gTok (vagree_sym' _ _ hw) hf)|].
    rw el. intros X hX. apply hl. unfold ro_nlv in hX.
    rw -(interp_sort_relevant' w _ (ro_ksort_rel _)) in hX.
    unfold interp_sort in hX |- *. rw (to_csort_agree _ _ _ hw) in hX. exact hX.
Qed.

(** The values of the block are bounded by a family indexed by the paths
    of reachable parameters, at any parameters that fit, in any universe
    [𝕍 n], for the types of the block in [𝕍 n]. *)
Lemma ro_kbound' w pv0 n : ro_Gd w -> #|pv0| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv0 ->
  exS (nat -> ZFSet -> nat -> ZFSet) (fun Sb => (forall k ρ j, Sb k ρ j ∈ 𝕍 n) ∧
    kclosed' kn mdecl gT w pv0 (ro_nlv w) n Sb).
Proof.
  intros hG hpv0 hfit0.
  exact (kbound_exists' kn mdecl gT w pv0 (ro_nlv w) n ro_hnp ro_hTbot
           (fun c cdecl hc => rec_args_ptypes _ _ _ _ (proj1 (ro_hrel c cdecl hc)))
           (fun pv c cdecl hpv hs hc => ro_htallf_body w pv c cdecl hG hpv hs hc) hpv0 hfit0).
Qed.

(** The fibres of the block's least fixed point are in their universe, where
    the typing of the constructors' arguments is known. *)
Lemma ro_hX u v j idecl args :
  consistent_instance_ext (Σa, mdecl.(ind_universes)) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
  pars_fit (GM.gAr g kn mdecl L) mdecl (subst_instance_valuation u v) args ->
  fib (bbnd mdecl (subst_instance_valuation u v)) (L (subst_instance_valuation u v)) j args ∈
    𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort)).
Proof.
  intros hu hv hj _ [hle hp].
  set (w := subst_instance_valuation u v).
  have hG : ro_Gd w.
  { split; [exact (wabs_normal mdecl u v (consistent_instance_length hu))|].
    exact (instance_valuation_satisfies Σa Σr _ _ u v wfr eq_refl hud hu hv). }
  destruct (Nat.leb_spec mdecl.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
  set (pv := firstn mdecl.(ind_npars) args) in *.
  have hnp := ro_hnp.
  have hpv : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_firstn; lia).
  have hpT := tsat_agree _ _ _ _ _ _ _ _
                (ro_ptel (GM.gAr g kn mdecl L) gT w (genv_agree_sym _ _ _ (ro_rest_agree L))
                   (genv_agree_sym _ _ _ (ro_rest_agree Tfam))) (fun _ => eqS_refl _) hp.
  set (n := lvl w idecl.(ind_sort)).
  assert (hjn : 𝕍 (ro_nlv w j) ⊂ 𝕍 n) by (unfold ro_nlv, ksort; rw hj; intros X hX; exact hX).
  destruct (ro_kbound' w pv n hG hpv hpT) as [Sb [hSs hScl]].
  assert (hroot : ∅ ∈ kPaths kn mdecl gT w pv (ro_nlv w) n 0) by (cbn; apply inSetSingl; reflexivity).
  assert (hend : kpv kn mdecl gT w pv 0 ∅ ≡ pv) by (unfold kpv; cbn [kend]; rw hnp -hpv; apply dec_enc).
  assert (hsub : fib (bbnd mdecl w) (L w) j args ⊂ Sb 0 ∅ j).
  { intros x hx. apply ZFincomp in hx. destruct hx as [_ hx].
    refine (lfp_in_closed kn mdecl g0 gT ro_nlv (block_base_ok _ kn mdecl ((gm_ok _ _ _ IH))) ro_hnp
              (fun R R' w => ro_ptel _ _ w (ro_rest_agree' R) (ro_rest_agree' R')) (ctor_mono_of_postel _ kn mdecl ro_hnp ro_hpos)
              (fun c u v => eqS_refl _) ro_hag
              (fun R w => ro_ptel _ _ w (ro_rest_agree' R) (genv_agree_sym _ _ _ (ro_rest_agree Tfam)))
              ro_hrel ro_hrelv ro_Gd ro_Gd_inv (fun w hw => proj1 hw) ro_htallf_body w j args x pv n 0 ∅ Sb
              hG hjn hpv hpT hroot hend hScl hx). }
  exact (sub_in_univ _ _ _ hsub (hSs 0 ∅ j)).
Qed.

Lemma ro_hag' R : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) (GM.gAr g kn mdecl R).
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind k u w args h. unfold ctor_of. now rw (fr _ h).
  - intros ind k u w pv cv h. unfold branch_of. now rw (fr _ h).
Qed.

(** The two interpretations read the constructors' arguments of a plain
    relevant block alike. *)
Lemma ro_agree R i idecl k cdecl v :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  tagreeA (gV g0 kn mdecl R) v (GM.gAr g kn mdecl R) v (ctel cdecl).
Proof.
  intros hn hk.
  destruct (rel_block_body _ _ _ _ hrel hn) as [_ hc].
  eapply Forall_forall in hc; [|exact (nth_error_In _ _ hk)]. destruct hc as [hl hok].
  apply (tagreeA_rec kn mdecl _ _ v []).
  - intros c u v'. reflexivity.
  - exact (ro_hag' R).
  - intros ind u v' args. reflexivity.
  - exact (rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hn hk) hok (ro_hplain _ _ _ _ hn hk)).
  - unfold ctel. now apply Forall_rev.
Qed.

End Plain.

(** *** Any relevant block whose fixed point is small and whose
    constructors' arguments are read alike (run 250) *)
Context (hX : forall u v j idecl args,
  consistent_instance_ext (Σa, mdecl.(ind_universes)) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
  pars_fit (GM.gAr g kn mdecl L) mdecl (subst_instance_valuation u v) args ->
  fib (bbnd mdecl (subst_instance_valuation u v)) (L (subst_instance_valuation u v)) j args ∈
    𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))).
Context (hagF : forall R i idecl k cdecl v,
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  tagreeA (gV g0 kn mdecl R) v (GM.gAr g kn mdecl R) v (ctel cdecl)).

(** The same for a family below the fixed point. *)
Lemma ro_hX_le R (hRl : vfam_le R L) u v j idecl args :
  consistent_instance_ext (Σa, mdecl.(ind_universes)) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
  pars_fit (GM.gAr g kn mdecl R) mdecl (subst_instance_valuation u v) args ->
  fib (bbnd mdecl (subst_instance_valuation u v)) (R (subst_instance_valuation u v)) j args ∈
    𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort)).
Proof.
  intros hu hv hj hnp0 [hle hp].
  refine (sub_in_univ _ _ _ _ (hX u v j idecl args hu hv hj hnp0 _)).
  - intros x hx. apply ZFincomp in hx. destruct hx as [hx1 hx2].
    apply ZFincomp. split; [exact hx1|exact (hRl _ _ _ _ hx2)].
  - split; [exact hle|].
    exact (tsat_agree _ _ _ _ _ _ _ _
             (ro_ptel (GM.gAr g kn mdecl R) (GM.gAr g kn mdecl L) _ (genv_agree_sym _ _ _ (ro_rest_agree R))
                (genv_agree_sym _ _ _ (ro_rest_agree L))) (fun _ => eqS_refl _) hp).
Qed.

Lemma ro_sndL :
  (forall Γ t T, (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ t : T ->
     Pty (Σa, mdecl.(ind_universes)) (GM.gAr g kn mdecl L) Γ t T) ×
  (forall Γ  t u A, (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ t ≡ u : A ->
     Pcm (Σa, mdecl.(ind_universes)) (GM.gAr g kn mdecl L) Γ  t u A).
Proof. exact (GM.arities_rec_sound Sp hS GS univs retro kn mdecl rest _ L wfr hfresh IH hma (block_lfp_inv _ kn mdecl)
  (gs_fix (GS _) (_, _) _) hX). Qed.

(** The constructors' arguments are in the block's universe, read in the
    block's own interpretation. *)
Lemma rel_small_le R (hRi : vfam_inv R) (hRl : vfam_le R L) i idecl k cdecl v pv :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl R) v (ptel mdecl) junk pv ->
  tsmall (gV g0 kn mdecl R) v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv (gV g0 kn mdecl R) v mdecl pv).
Proof.
  intros hn hk hv hps hpv hs.
  have hsR := GM.arities_rec_sound (gsh:=gsh) (gcc:=gcc) (pst:=pst) Sp hS GS univs retro kn mdecl rest _ R wfr hfresh IH hma hRi
                (gs_fix (GS _) (_, _) _) (ro_hX_le R hRl).
  have hq := ro_hq i idecl k cdecl v hn hk hv hps.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]]. cbn in hq.
  have ha := ro_ptel (gV g0 kn mdecl R) (GM.gAr g kn mdecl R) v (ro_rest_agree' R)
               (genv_agree_sym _ _ _ (ro_rest_agree R)).
  have hsA := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  pose proof (sorts_ctx_tall _ _ (fst hsR) _ _ _ _ (on_cargs oc) v hv hq _ (ro_psat R v pv hv hsA)) as ht.
  have hsm := tall_tsmall _ _ _ _ _ ht.
  exact (tsmall_agreeA _ _ _ _ _ _ _ _ (tagreeA_sym _ _ _ _ _ (hagF R i idecl k cdecl v hn hk))
           (fun i => sym (penv_agree _ _ _ _ _ _ ha i)) hsm).
Qed.

Lemma rel_small i idecl k cdecl v pv :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl L) v (ptel mdecl) junk pv ->
  tsmall (gV g0 kn mdecl L) v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv (gV g0 kn mdecl L) v mdecl pv).
Proof. exact (rel_small_le L (block_lfp_inv _ kn mdecl) (fun _ _ _ _ h => h) i idecl k cdecl v pv). Qed.

(** The constructors' arguments that are proofs hold the one proof, read in
    the block's own interpretation. *)
Lemma rel_field_prop i idecl k cdecl v pv bs :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl L) v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat (gV g0 kn mdecl L) v (ctel cdecl) (penv (gV g0 kn mdecl L) v mdecl pv) bs ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
  nth j bs ∅ ≡ ∅.
Proof.
  intros hn hk hv hpv hs hbl hbs j hj hjs.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
  have ha := ro_ptel (gV g0 kn mdecl L) (GM.gAr g kn mdecl L) v (ro_rest_agree' L)
               (genv_agree_sym _ _ _ (ro_rest_agree L)).
  have hsA := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  have hag := hagF L i idecl k cdecl v hn hk.
  have hbA := tsat_agreeA _ _ _ _ _ _ _ _ hag (fun i => penv_agree _ _ _ _ _ _ ha i) hbs.
  exact (sorts_ctx_props _ _ (fst ro_sndL) _ _ _ (on_cargs oc) v _ bs hv (ro_psat L v pv hv hsA) hbA hbl j hj hjs).
Qed.

End RelOk.

End Gen.
End GMRel.

(** The two relevant-block facts that Nested uses, at [genv_of]. *)
Lemma ro_hpos {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {psh : PositivityShape} univs retro kn mdecl rest :
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  plain_positivity kn mdecl ->
  forall i idecl k cdecl, nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl ->
  postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl).
Proof. exact (GMRel.ro_hpos univs retro kn mdecl rest). Qed.

Lemma ro_hX {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  rel_block kn mdecl ->
  env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) ->
  plain_positivity kn mdecl ->
  forall u v j idecl args,
  consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro,
    mdecl.(ind_universes)) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro,
    mdecl.(ind_universes))) ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
  pars_fit (gAr rest kn mdecl (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl)) mdecl
    (subst_instance_valuation u v) args ->
  fib (bbnd mdecl (subst_instance_valuation u v))
    (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl (subst_instance_valuation u v)) j args ∈
    𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort)).
Proof.
  intros wfr hfresh IH hud hoi hrel hma hpp.
  exact (GMRel.ro_hX (g:=genv_of rest) (fun _ _ _ => True) (fun _ _ _ _ => I) (fun _ => shape_guard_sound)
    univs retro kn mdecl rest wfr hfresh (env_gm _ IH) hud hoi hrel (env_gm _ hma) hpp).
Qed.

End ModelRelBlock.
