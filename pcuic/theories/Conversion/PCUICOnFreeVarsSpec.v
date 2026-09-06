(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICClosed PCUICSigmaCalculus PCUICCumulativitySpec PCUICTyping
  PCUICClosedTyp PCUICClosedConv PCUICGlobalEnv.

(** ** [iota_red] *)

Lemma on_free_vars_iota_red P npar p args br :
  forallb (on_free_vars P) args ->
  forallb (on_free_vars P) p.(pparams) ->
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p.(pparams)| br.(bcontext) ->
  on_free_vars (shiftnP #|br.(bcontext)| P) br.(bbody) ->
  #|args| = (npar + context_assumptions br.(bcontext))%nat ->
  on_free_vars P (iota_red npar p args br).
Proof.
  intros hargs hpars hbctx hbody hlen.
  rewrite /iota_red.
  apply on_free_vars_subst.
  { rewrite forallb_rev forallb_skipn //. }
  len.
  rewrite length_skipn hlen.
  replace (npar + context_assumptions br.(bcontext) - npar)
    with (context_assumptions br.(bcontext)) by lia.
  rewrite /expand_lets.
  assert (hass : context_assumptions (inst_case_branch_context p br)
                 = context_assumptions br.(bcontext))
    by (rewrite /inst_case_branch_context; now len).
  rewrite -hass.
  eapply on_free_vars_expand_lets_k.
  - reflexivity.
  - eapply on_free_vars_ctx_inst_case_context; trea.
  - rewrite /inst_case_branch_context. len. all: exact hbody.
Qed.

(** ** [make_projections] *)

Lemma make_projections_length ci c pparams puinst pcontext bctx ctx ctx_args :
  #|make_projections ci c pparams puinst pcontext bctx ctx ctx_args| = #|ctx_args|.
Proof.
  induction ctx_args as [|T ctx_args ih]; cbn; auto.
  now rewrite ih.
Qed.

(** [make_projections] rebuilds, for every type [T] in [ctx_args], a [tCase]
    whose *return predicate* is [lift0 #|pcontext| (subst0 proj_list T)].  That
    slot is traversed under [#|pcontext|] binders, so it is checked under
    [shiftnP #|pcontext| P]; the explicit [lift0] absorbs exactly that shift,
    since [on_free_vars (shiftnP k P) (lift0 k t)] follows from
    [on_free_vars P t].  The accumulator [proj_list] therefore only ever has to
    be [on_free_vars]-good for [P] itself, and the induction runs at a fixed
    predicate.

    (Before the [lift0] was added the substituted term sat directly in the
    predicate slot, so [proj_list] had to be good for [P] and for every
    iterated [shiftnP #|pcontext|] of it.  Since
    [on_free_vars P t -> on_free_vars (shiftnP k P) t] is not valid for an
    arbitrary [P], that forced a [down_closedP] side condition and a chain of
    weakening steps.  Both are gone.) *)

(** the [i]-th entry of [ctx_args] is substituted by an accumulator of length
    [#|ctx_args| - S i], so it must be open [that] many binders deeper than the
    ambient [P]; this is exactly what [on_free_vars_ctx P ctx] gives for
    [ctx_args = map decl_type ctx] (see [nth_error_map_decl_type_on_free_vars]
    below), which is the shape [cumul_iota_irrel] uses.

    Note which of the two contexts each hypothesis is about.  [bctx] is the one
    stored in the [bcontext] slot of the generated branches, so it is the one
    [on_free_vars] tests with [test_context_k .. #|pparams|]; that is why the
    closedness hypothesis is on [bctx] and not on [ctx].  [ctx] contributes
    only its length: the body of the [i]-th branch is [tRel (#|ctx| - S i)],
    which must be in scope for [shiftnP #|bctx| P], hence the [#|bctx| = #|ctx|]
    hypothesis, and [#|ctx_args| <= #|ctx|] keeps that index below [#|ctx|]
    uniformly along the recursion (it holds at the call site, where
    [ctx_args = map decl_type ctx]). *)
Lemma on_free_vars_make_projections P ci c pparams puinst pcontext bctx ctx ctx_args :
  forallb (on_free_vars P) pparams ->
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pparams| pcontext ->
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pparams| bctx ->
  on_free_vars P c ->
  #|bctx| = #|ctx| ->
  #|ctx_args| <= #|ctx| ->
  (forall i T, nth_error ctx_args i = Some T ->
     on_free_vars (shiftnP (#|ctx_args| - S i) P) T) ->
  forallb (on_free_vars P)
    (make_projections ci c pparams puinst pcontext bctx ctx ctx_args).
Proof.
  induction ctx_args as [|T ctx_args ih];
    intros hpars hpctx hbctx hc hlenb hlen hargs => //=.
  cbn in hlen.
  assert (hT : on_free_vars (shiftnP #|ctx_args| P) T).
  { pose proof (hargs 0 T eq_refl) as h. cbn in h.
    now replace (S #|ctx_args| - 1) with #|ctx_args| in h by lia. }
  assert (hargs' : forall i T', nth_error ctx_args i = Some T' ->
                     on_free_vars (shiftnP (#|ctx_args| - S i) P) T').
  { intros i T' hi. pose proof (hargs (S i) T' hi) as h. cbn in h.
    now replace (S #|ctx_args| - S (S i)) with (#|ctx_args| - S i) in h by lia. }
  clear hargs.
  assert (hctxpos : #|ctx| <> 0) by lia.
  assert (hrec : forallb (on_free_vars P)
                   (make_projections ci c pparams puinst pcontext bctx ctx ctx_args)).
  { apply ih => //. lia. }
  apply/andP; split; cycle 1.
  { exact hrec. }
  cbn. apply/and5P; split.
  - exact hpars.
  - (* the return predicate [lift0 #|pcontext| (subst0 (make_projections .. ctx_args) T)] *)
    cbn. eapply on_free_vars_lift0. rewrite addnP_shiftnP.
    apply on_free_vars_subst; [exact hrec|].
    now rewrite make_projections_length.
  - exact hpctx.
  - exact hc.
  - cbn. rewrite hbctx /= andb_true_r.
    rewrite /shiftnP hlenb.
    destruct (Nat.ltb_spec (#|ctx| - S #|ctx_args|) #|ctx|); [reflexivity|].
    exfalso. lia.
Qed.

(** the [ctx_args] hypothesis of [on_free_vars_make_projections], in the form
    [cumul_iota_irrel] supplies it: [ctx_args = map decl_type ctx]. *)
Lemma nth_error_map_decl_type_on_free_vars P (ctx : context) i T :
  on_free_vars_ctx P ctx ->
  nth_error (map decl_type ctx) i = Some T ->
  on_free_vars (shiftnP (#|ctx| - S i) P) T.
Proof.
  rewrite /on_free_vars_ctx => /alli_Alli hctx.
  rewrite nth_error_map.
  destruct (nth_error ctx i) as [d|] eqn:hnth => //= [=] <-.
  assert (hi : i < #|ctx|) by now apply nth_error_Some_length in hnth.
  rewrite (nth_error_rev _ _ hi) in hnth.
  pose proof (Alli_nth_error _ _ _ _ _ _ hctx hnth) as hd.
  cbn in hd. move: hd. rewrite /on_free_vars_decl /test_decl.
  now move/andP => [] _.
Qed.

(** ** the projection list of [cumul_η_record] *)

Lemma on_free_vars_mapi_proj {A} P ind nargs t (projs : list A) :
  on_free_vars P t ->
  forallb (on_free_vars P) (mapi (fun i _ => tProj (mkProjection ind nargs i) t) projs).
Proof.
  intros ht. rewrite /mapi.
  generalize 0 as k.
  induction projs as [|a projs ih]; intros k => //=.
  now rewrite ht /= ih.
Qed.

(** ** [it_mkLambda_or_LetIn] *)

Lemma on_free_vars_it_mkLambda_or_LetIn P Δ t :
  on_free_vars_ctx P Δ ->
  on_free_vars (shiftnP #|Δ| P) t ->
  on_free_vars P (it_mkLambda_or_LetIn Δ t).
Proof.
  revert P t. induction Δ using rev_ind; intros P t.
  - cbn. now rewrite shiftnP0.
  - intros hctx ht.
    assert (E : Δ ++ [x] = [x] ,,, Δ) by reflexivity.
    rewrite E on_free_vars_ctx_app in hctx.
    move/andP: hctx => [] hx hΔ.
    rewrite it_mkLambda_or_LetIn_app.
    change (it_mkLambda_or_LetIn [x] ?u) with (mkLambda_or_LetIn x u).
    assert (ht' : on_free_vars (shiftnP #|Δ| (shiftnP 1 P)) t).
    { rewrite (on_free_vars_ext _ _ _ (shiftnP_add #|Δ| 1 P)).
      revert ht. now rewrite length_app Nat.add_comm. }
    specialize (IHΔ _ _ hΔ ht').
    move: hx. rewrite on_free_vars_ctx_snoc /= /on_free_vars_decl /test_decl.
    rewrite (on_free_vars_ext _ _ _ (shiftnP0 P)).
    destruct x as [na [b|] ty]; cbn.
    + rewrite (on_free_vars_ext _ _ _ (shiftnP0 P)).
      move/andP => [] hb hty. now rewrite hb hty IHΔ.
    + move=> hty. now rewrite hty IHΔ.
Qed.

(** ** small [All3] plumbing *)

Lemma All3_length12 {A B C} {R : A -> B -> C -> Type} {l1 l2 l3} :
  All3 R l1 l2 l3 -> #|l1| = #|l2|.
Proof. induction 1; cbn; congruence. Qed.

Lemma All3_All_forallb {A B C} {R : A -> B -> C -> Type}
  (q : A -> bool) (p : B -> bool) {l1 l2 l3} :
  All3 R l1 l2 l3 ->
  (forall x y z, R x y z -> q x -> p y) ->
  forallb q l1 -> forallb p l2.
Proof.
  induction 1 => //= hpq /andP [] hq hqs.
  rewrite (hpq _ _ _ r hq) /=. now apply IHX.
Qed.

(** ** small helpers on [is_open_term] / [is_closed_context] *)

Lemma open_snoc (Γ : context) d t :
  is_open_term (Γ ,, d) t = on_free_vars (shiftnP 1 (shiftnP #|Γ| xpred0)) t.
Proof.
  symmetry. cbn -[on_free_vars].
  now rewrite (on_free_vars_ext _ _ t (shiftnP_add 1 #|Γ| xpred0)).
Qed.

Lemma All3_forallb_mid {A B C} (R : A -> B -> C -> Type) (p : B -> bool) l1 l2 l3 :
  All3 R l1 l2 l3 -> (forall x y z, R x y z -> p y) -> forallb p l2.
Proof.
  induction 1; cbn => //= h.
  rewrite (h _ _ _ r) /=. now apply IHX.
Qed.

(** [on_free_vars_fix_context] asks for [test_def], i.e. also for the openness
    of the bodies -- which, in [cumulSpec0_is_open_gen]'s [cumul_Fix] case, is
    what one is trying to establish (the bodies are typed in
    [Γ ,,, fix_context mfix]).  Since [fix_context] does not look at [dbody],
    the circularity is broken by replaying the lemma on a mfixpoint whose
    bodies are its types. *)
(** [on_free_vars P t -> on_free_vars (shiftnP k P) t] is not valid for an
    arbitrary [P] (at [i >= k], [shiftnP k P i = P (i - k)]); it holds exactly
    when [P] is downward closed.  [fix_context_closed] below needs that
    weakening, so it carries the side condition; every predicate of the form
    [shiftnP n xpred0], i.e. every [is_open_term Γ], is downward closed. *)

Definition down_closedP (P : nat -> bool) := forall i j, j <= i -> P i -> P j.

Lemma down_closedP_shiftnP k P : down_closedP P -> down_closedP (shiftnP k P).
Proof.
  intros hP i j hij hi. rewrite /shiftnP in hi |- *.
  destruct (Nat.ltb_spec j k) as [|hjk]; [reflexivity|].
  destruct (Nat.ltb_spec i k) as [hik|hik]; [lia|].
  cbn in hi |- *. eapply hP; [|exact hi]. lia.
Qed.

Lemma on_free_vars_shiftnP_down_closed P k t :
  down_closedP P -> on_free_vars P t -> on_free_vars (shiftnP k P) t.
Proof.
  intros hP. apply on_free_vars_impl. intros i hi.
  rewrite /shiftnP. destruct (Nat.ltb_spec i k) as [|hik]; [reflexivity|].
  cbn. eapply hP; [|exact hi]. lia.
Qed.

Lemma down_closedP_xpred0 : down_closedP xpred0.
Proof. now intros i j hij. Qed.

Lemma fix_context_closed P Γ (m : mfixpoint term) :
  down_closedP P ->
  on_free_vars_ctx P Γ ->
  All (fun d => on_free_vars (shiftnP #|Γ| P) d.(dtype)) m ->
  on_free_vars_ctx P (Γ ,,, fix_context m).
Proof.
  intros hP hΓ hm.
  set (m' := map (fun d => {| dname := dname d; dtype := dtype d;
                              dbody := dtype d; rarg := rarg d |}) m).
  assert (efc : fix_context m' = fix_context m).
  { rewrite /fix_context /m' mapi_map //. }
  assert (elen : #|m'| = #|m|) by apply length_map.
  rewrite on_free_vars_ctx_app hΓ /= -efc.
  apply on_free_vars_fix_context.
  subst m'. apply All_map. eapply All_impl; tea. cbn.
  intros d hd. rewrite /test_def /= hd /=.
  apply on_free_vars_shiftnP_down_closed => //.
  now apply down_closedP_shiftnP.
Qed.

(** ** openness of the pieces of a [tCase] node

    Shared by cases 13 ([cumul_Case]), 20 ([cumul_iota_rel]) and 21
    ([cumul_iota_irrel]), which all carry the full [type_Case] premise set.
    The two [test_context_k] conjuncts of [on_free_vars] on [tCase] are facts
    about the global environment ([ind_predicate_context] /
    [cstr_branch_context] are closed w.r.t. the number of parameters),
    transported along the [eq_context_upto_names]es of [conv_pctx] / [brs_ty]
    by [closedn_ctx_alpha]. *)

Lemma case_open_facts {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext)
  (Hty : forall Δ v B, is_closed_context Δ -> typing Σ Δ v B ->
           is_open_term Δ v × is_open_term Δ B)
  (Hwfl : forall Δ, All_local_env (lift_typing1 (typing Σ)) Δ -> is_closed_context Δ)
  (Hindpctx : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
                closedn_ctx (ind_npars mdecl) (ind_predicate_context ind mdecl idecl))
  (Hcstrbctx : forall ind i mdecl idecl cdecl,
                 declared_constructor Σ (ind, i) mdecl idecl cdecl ->
                 closedn_ctx (ind_npars mdecl) (cstr_branch_context ind mdecl cdecl))
  {Γ ci p ps mdecl idecl indices brs} :
  is_closed_context Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) (tSort ps) ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl
    (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p)
       p.(preturn)) brs ->
  forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pparams) ->
  [× test_context_k (fun k => on_free_vars (closedP k xpredT))
       #|p.(pparams)| p.(pcontext),
     on_free_vars (shiftnP #|p.(pcontext)| (shiftnP #|Γ| xpred0)) p.(preturn),
     All (fun br => test_context_k (fun k => on_free_vars (closedP k xpredT))
                      #|p.(pparams)| br.(bcontext) &&
                    on_free_vars (shiftnP #|br.(bcontext)| (shiftnP #|Γ| xpred0))
                      br.(bbody)) brs &
     is_open_term Γ (it_mkLambda_or_LetIn
                       (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn))].
Proof.
  intros hΓ hdecl hret hside hbrty hpars.
  destruct hside as [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim
                     elim_relevance ind_inst not_cofinite].
  destruct hbrty as [wf_brs brs_ty].
  set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  assert (hpctx : test_context_k (fun k => on_free_vars (closedP k xpredT))
                    #|p.(pparams)| p.(pcontext)).
  { rewrite test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
      (closedn_ctx_alpha conv_pctx) (wf_predicate_length_pars wf_pred).
    now apply Hindpctx. }
  assert (hΓpred : is_closed_context (Γ ,,, predctx)) by exact (Hwfl _ wf_pctx).
  assert (hpredlen : #|predctx| = #|p.(pcontext)|)
    by exact (case_predicate_context_length wf_pred).
  assert (hpreturn : on_free_vars (shiftnP #|p.(pcontext)| (shiftnP #|Γ| xpred0))
                       p.(preturn)).
  { rewrite (on_free_vars_ext _ _ _ (shiftnP_add #|p.(pcontext)| #|Γ| xpred0)).
    pose proof (fst (Hty _ _ _ hΓpred hret)) as h.
    revert h. now rewrite app_context_length hpredlen. }
  assert (hpredctx : on_free_vars_ctx (shiftnP #|Γ| xpred0) predctx).
  { move: hΓpred. rewrite on_free_vars_ctx_app. now move/andP => []. }
  split => //.
  - (* the branches *)
    assert (hctors : All (fun cdecl => closedn_ctx (ind_npars mdecl)
              (cstr_branch_context ci.(ci_ind) mdecl cdecl)) idecl.(ind_ctors)).
    { apply forall_nth_error_All. intros i cdecl hnth.
      apply (Hcstrbctx ci.(ci_ind) i mdecl idecl cdecl). split; [exact hdecl|exact hnth]. }
    apply Forall2_All2 in wf_brs.
    eapply All2i_All2_mix_left in brs_ty; tea.
    eapply All2i_All_mix_left in brs_ty; tea.
    eapply All2i_All_right; tea.
    intros i cdecl br [hcl [hwfbr [halpha [wfbr [hbody _]]]]].
    apply/andP; split.
    + rewrite test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
        (closedn_ctx_alpha halpha) (wf_predicate_length_pars wf_pred).
      exact hcl.
    + rewrite (on_free_vars_ext _ _ _ (shiftnP_add #|br.(bcontext)| #|Γ| xpred0)).
      pose proof (fst (Hty _ _ _ (Hwfl _ wfbr) hbody)) as h.
      revert h. rewrite app_context_length case_branch_type_fst
        (case_branch_context_length hwfbr). trivial.
  - (* the return predicate, packaged as [ptm] *)
    apply on_free_vars_it_mkLambda_or_LetIn => //.
    rewrite hpredlen. exact hpreturn.
Qed.

(** ** the openness theorem *)

(** The generic workhorse.  [cumulSpec0] is parameterised by [typing]; the
    only metatheory this proof needs about it is packaged as the explicit
    premises below, all of which are instances of lemmas about the real
    [typing] found in [PCUICClosedTyp] / [PCUICClosed]:

    - [Hty]        : [subject_is_open_term] + [type_is_open_term]
                     (themselves [subject_closed] / [type_closed]);
    - [Hcstty]     : [declared_constant_closed_type];
    - [Hcstbody]   : [declared_constant_closed_body];
    - [Hprojty]    : [declared_projection_closed_type];
    - [Hwfl]       : [wf_local_closed_context];
    - [Hindpctx]   : [closed_ind_predicate_context] (+ [declared_minductive_closed]
                     and [declared_minductive_ind_npars] to phrase it at
                     [ind_npars] rather than [context_assumptions ind_params]);
    - [Hcstrbctx]  : [closed_cstr_branch_context_npars].

    Stating them as premises (rather than [Axiom]s) keeps every case that does
    NOT depend on them genuinely checked; they are all discharged, with no
    extra assumption, in [cumulSpec0_is_open] below. *)

Lemma cumulSpec0_is_open_gen {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext)
  (Hty : forall Δ v B, is_closed_context Δ -> typing Σ Δ v B ->
           is_open_term Δ v × is_open_term Δ B)
  (Hcstty : forall c decl, declared_constant Σ c decl -> closed decl.(cst_type))
  (Hcstbody : forall c decl body, declared_constant Σ c decl ->
                decl.(cst_body) = Some body -> closed body)
  (Hprojty : forall p mdecl idecl cdecl pdecl,
               declared_projection Σ p mdecl idecl cdecl pdecl ->
               closedn (S (ind_npars mdecl)) pdecl.(proj_type))
  (Hwfl : forall Δ, All_local_env (lift_typing1 (typing Σ)) Δ -> is_closed_context Δ)
  (Hindpctx : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
                closedn_ctx (ind_npars mdecl) (ind_predicate_context ind mdecl idecl))
  (Hcstrbctx : forall ind i mdecl idecl cdecl,
                 declared_constructor Σ (ind, i) mdecl idecl cdecl ->
                 closedn_ctx (ind_npars mdecl) (cstr_branch_context ind mdecl cdecl))
  Γ pb t u A :
  @cumulSpec0 cf typing Σ Γ pb t u A ->
  is_closed_context Γ ->
  is_open_term Γ t × is_open_term Γ u × is_open_term Γ A.
Proof.
  revert Γ pb t u A.
  apply (cumulSpec0_ind_all typing Σ
    (fun Γ pb t u A => is_closed_context Γ ->
       is_open_term Γ t × is_open_term Γ u × is_open_term Γ A)).

  (* --- 1. cumul_Trans ------------------------------------------ proved -- *)
  - intros Γ pb t u v A _ _ ih1 _ ih2 hΓ.
    destruct (ih1 hΓ) as [ht [_ hA]]. destruct (ih2 hΓ) as [_ [hv _]].
    repeat split => //.

  (* --- 2. cumul_Sym -------------------------------------------- proved -- *)
  - intros Γ pb t u A _ ih hΓ.
    destruct (ih hΓ) as [ht [hu hA]]. repeat split => //.

  (* --- 3. cumul_Refl ------------------------------------------- proved -- *)
  - intros Γ pb t A hty hΓ.
    destruct (Hty _ _ _ hΓ hty) as [ht hA]. repeat split => //.

  (* --- 4. cumul_Cumul ------------------------------------------ proved -- *)
  - intros Γ pb t u A B s _ ih1 _ _ ih2 hΓ.
    destruct (ih1 hΓ) as [ht [hu _]]. destruct (ih2 hΓ) as [_ [hB _]].
    repeat split => //.

  (* --- 5. cumul_Ind -------------------------------------------- proved -- *)
  - intros Γ pb i ui ui' A args args' typs mdecl idecl _ _ _ _ _ hargs hty hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hA].
    repeat split => //.
    rewrite on_free_vars_mkApps /=.
    eapply All3_forallb_mid; tea. now intros x y z [_ h]; apply h.

  (* --- 6. cumul_Construct -------------------------------------- proved -- *)
  - intros Γ pb i k ui ui' A args args' typs mdecl idecl cdecl _ _ _ _ _ hargs hty hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hA].
    repeat split => //.
    rewrite on_free_vars_mkApps /=.
    eapply All3_forallb_mid; tea. now intros x y z [_ h]; apply h.

  (* --- 7. cumul_Sort ------------------------------------------- proved -- *)
  - intros Γ pb s s' _ _ _ _ hΓ. now repeat split.

  (* --- 8. cumul_Const ------------------------------------------ proved -- *)
  - intros Γ pb c decl ui ui' _ hdecl _ _ _ hΓ.
    repeat split => //=.
    rewrite on_free_vars_subst_instance.
    apply closed_on_free_vars. exact (Hcstty _ _ hdecl).

  (* --- 9. cumul_App -------------------------------------------- proved -- *)
  - intros Γ pb t t' u u' na A B s _ _ ih1 _ ih2 hΓ.
    destruct (ih1 hΓ) as [ht [ht' hprod]].
    destruct (ih2 hΓ) as [hu [hu' _]].
    move: hprod => /= /andP [] hA hB.
    repeat split => //=.
    + now rewrite ht hu.
    + now rewrite ht' hu'.
    + now apply on_free_vars_subst1.

  (* --- 10. cumul_Lambda ---------------------------------------- proved -- *)
  - intros Γ pb na na' ty ty' codom s t t' _ _ _ ih1 _ ih2 hΓ.
    destruct (ih1 hΓ) as [hty [hty' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na ty))
      by now apply on_free_vars_ctx_snoc_ass.
    destruct (ih2 hΓ') as [ht [ht' hcodom]].
    rewrite open_snoc in ht. rewrite open_snoc in ht'.
    rewrite open_snoc in hcodom.
    repeat split => //=.
    + now rewrite hty ht.
    + now rewrite hty' ht'.
    + now rewrite hty hcodom.

  (* --- 11. cumul_Prod ------------------------------------------ proved -- *)
  - intros Γ pb na na' a a' b b' s1 s2 _ _ _ ih1 _ ih2 hΓ.
    destruct (ih1 hΓ) as [ha [ha' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na a))
      by now apply on_free_vars_ctx_snoc_ass.
    destruct (ih2 hΓ') as [hb [hb' _]].
    rewrite open_snoc in hb. rewrite open_snoc in hb'.
    repeat split => //=.
    + now rewrite ha hb.
    + now rewrite ha' hb'.

  (* --- 12. cumul_LetIn ----------------------------------------- proved -- *)
  - intros Γ pb na na' t t' ty ty' codom s u u' _ _ _ ih1 _ ih2 _ ih3 hΓ.
    destruct (ih1 hΓ) as [ht [ht' hty]].
    destruct (ih2 hΓ) as [_ [hty' _]].
    assert (hΓ' : is_closed_context (Γ ,, vdef na t ty))
      by now apply on_free_vars_ctx_snoc_def.
    destruct (ih3 hΓ') as [hu [hu' hcodom]].
    rewrite open_snoc in hu. rewrite open_snoc in hu'.
    rewrite open_snoc in hcodom.
    repeat split => //=.
    + now rewrite ht hty hu.
    + now rewrite ht' hty' hu'.
    + now rewrite ht hty hcodom.

  (* --- 13. cumul_Case ------------------------------------------ proved -- *)
  - intros Γ pb ci p p' pty ps c c' brs brs' typs indices mdecl idecl predctx ptm
      hdecl hret hside hbrty hp hcc ihc hbrs hΓ.
    destruct (ihc hΓ) as [hco [hco' hind]].
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { move: hind. rewrite on_free_vars_mkApps /=. trivial. }
    rewrite forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts typing Σ Hty Hwfl Hindpctx Hcstrbctx hΓ hdecl hret
                hside hbrty hpars) as [hpctx hpreturn hbrsf hptm].
    destruct hp as [hpars3 [huniv [hpctxeq hpret']]].
    assert (hparlen : #|p.(pparams)| = #|p'.(pparams)|) by exact (All3_length12 hpars3).
    assert (hpctxlen : #|p.(pcontext)| = #|p'.(pcontext)|) by exact (All2_length hpctxeq).
    (* the parameters of [p'] *)
    assert (hpars' : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p'.(pparams)).
    { refine (All3_All_forallb _ _ hpars3 _ hpars).
      intros x y z [_ ih] _. exact (fst (snd (ih hΓ))). }
    (* the return predicate of [p'] *)
    assert (hΓip : is_closed_context (Γ ,,, inst_case_predicate_context p)).
    { exact (on_free_vars_ctx_inst_case_context_weak xpred0 Γ p.(pparams)
               p.(puinst) p.(pcontext) hpars hpctx hΓ). }
    assert (hpreturn' : on_free_vars (shiftnP #|p'.(pcontext)| (shiftnP #|Γ| xpred0))
                          p'.(preturn)).
    { rewrite (on_free_vars_ext _ _ _ (shiftnP_add #|p'.(pcontext)| #|Γ| xpred0)).
      pose proof (fst (snd (snd hpret' hΓip))) as h.
      revert h. rewrite app_context_length inst_case_predicate_context_length.
      now rewrite -hpctxlen. }
    (* the context of [p'] is closed w.r.t. its parameters *)
    assert (hpctx' : test_context_k (fun k => on_free_vars (closedP k xpredT))
                       #|p'.(pparams)| p'.(pcontext)).
    { rewrite test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
        -hparlen -(closedn_ctx_alpha hpctxeq).
      move: hpctx. now rewrite test_context_k_closed_on_free_vars_ctx
        -closedn_ctx_on_free_vars. }
    (* the branches [brs'] *)
    assert (hbrsf' : forallb (fun br =>
              test_context_k (fun k => on_free_vars (closedP k xpredT))
                #|p'.(pparams)| br.(bcontext) &&
              on_free_vars (shiftnP #|br.(bcontext)| (shiftnP #|Γ| xpred0)) br.(bbody))
              brs').
    { refine (All3_All_forallb _ _ hbrs _ (All_forallb _ _ hbrsf)).
      move=> br br' ty [hctxeq ih] /andP [] hbctx hbbody.
      assert (hbrlen : #|br.(bcontext)| = #|br'.(bcontext)|) by exact (All2_length hctxeq).
      apply/andP; split.
      - rewrite test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
          -hparlen -(closedn_ctx_alpha hctxeq).
        move: hbctx. now rewrite test_context_k_closed_on_free_vars_ctx
          -closedn_ctx_on_free_vars.
      - assert (hΓib : is_closed_context (Γ ,,, inst_case_branch_context p br)).
        { exact (on_free_vars_ctx_inst_case_context_weak xpred0 Γ p.(pparams)
                   p.(puinst) br.(bcontext) hpars hbctx hΓ). }
        rewrite -hbrlen (on_free_vars_ext _ _ _
          (shiftnP_add #|br.(bcontext)| #|Γ| xpred0)).
        pose proof (fst (snd (snd ih hΓib))) as h.
        revert h. now rewrite app_context_length inst_case_branch_context_length. }
    repeat split.
    + cbn. apply/and5P; split => //. now apply All_forallb.
    + cbn. apply/and5P; split => //.
    + rewrite on_free_vars_mkApps. apply/andP; split; [exact hptm|].
      rewrite forallb_app hindices /=. now rewrite hco.

  (* --- 14. cumul_Proj ------------------------------------------ proved -- *)
  - intros Γ pb pr c c' ui mdecl idecl cdecl pdecl args hdecl hlen _ ih hΓ.
    destruct (ih hΓ) as [hc [hc' hind]].
    rewrite on_free_vars_mkApps in hind. move/andP: hind => [] _ hind.
    repeat split => //=.
    apply on_free_vars_subst.
    + cbn. rewrite hc /=. now rewrite forallb_rev.
    + cbn; len. rewrite hlen on_free_vars_subst_instance.
      apply closedn_on_free_vars. exact (Hprojty _ _ _ _ _ hdecl).

  (* --- 15. cumul_Fix ------------------------------------------ proved -- *)
  - intros Γ pb mfix mfix' idx decl hnth _ _ _ hty1 hbod1 hty2 hbod2 _ _ _ hΓ.
    assert (hdtype : forall m, All (on_def_type (lift_typing1 (typing Σ)) Γ) m ->
              All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) m).
    { intros m hm. eapply All_impl; tea.
      intros d [_ (s & hs & _)]. exact (fst (Hty _ _ _ hΓ hs)). }
    assert (hopen : forall m, All (on_def_type (lift_typing1 (typing Σ)) Γ) m ->
              All (on_def_body (lift_typing1 (typing Σ)) (fix_context m) Γ) m ->
              is_open_term Γ (tFix m idx)).
    { intros m hm1 hm2. specialize (hdtype _ hm1).
      assert (hfc : is_closed_context (Γ ,,, fix_context m)).
      { apply (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype). }
      cbn. apply All_forallb.
      eapply All_prod in hm2; [|exact hdtype].
      eapply All_impl; tea. cbn. intros d [hd [hbod _]].
      rewrite /test_def hd /=. cbn in hbod.
      pose proof (fst (Hty _ _ _ hfc hbod)) as h.
      rewrite (on_free_vars_ext _ _ _ (shiftnP_add #|m| #|Γ| xpred0)).
      revert h. len. all: trivial. }
    repeat split.
    + exact (hopen _ hty1 hbod1).
    + exact (hopen _ hty2 hbod2).
    + exact (nth_error_all hnth (hdtype _ hty1)).

  (* --- 16. cumul_CoFix ----------------------------------------- proved -- *)
  - intros Γ pb mfix mfix' idx decl hnth _ _ _ hty1 hbod1 hty2 hbod2 _ _ _ hΓ.
    assert (hdtype : forall m, All (on_def_type (lift_typing1 (typing Σ)) Γ) m ->
              All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) m).
    { intros m hm. eapply All_impl; tea.
      intros d [_ (s & hs & _)]. exact (fst (Hty _ _ _ hΓ hs)). }
    assert (hopen : forall m, All (on_def_type (lift_typing1 (typing Σ)) Γ) m ->
              All (on_def_body (lift_typing1 (typing Σ)) (fix_context m) Γ) m ->
              is_open_term Γ (tCoFix m idx)).
    { intros m hm1 hm2. specialize (hdtype _ hm1).
      assert (hfc : is_closed_context (Γ ,,, fix_context m)).
      { apply (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype). }
      cbn. apply All_forallb.
      eapply All_prod in hm2; [|exact hdtype].
      eapply All_impl; tea. cbn. intros d [hd [hbod _]].
      rewrite /test_def hd /=. cbn in hbod.
      pose proof (fst (Hty _ _ _ hfc hbod)) as h.
      rewrite (on_free_vars_ext _ _ _ (shiftnP_add #|m| #|Γ| xpred0)).
      revert h. len. all: trivial. }
    repeat split.
    + exact (hopen _ hty1 hbod1).
    + exact (hopen _ hty2 hbod2).
    + exact (nth_error_all hnth (hdtype _ hty1)).

  (* --- 17. cumul_beta ------------------------------------------ proved -- *)
  - intros Γ pb na A t a B hj hty hta hΓ.
    destruct hj as [_ (s & hAs & _)].
    destruct (Hty _ _ _ hΓ hAs) as [hA _].
    assert (hΓ' : is_closed_context (Γ ,, vass na A))
      by now apply on_free_vars_ctx_snoc_ass.
    destruct (Hty _ _ _ hΓ' hty) as [ht hB].
    destruct (Hty _ _ _ hΓ hta) as [ha _].
    rewrite open_snoc in ht. rewrite open_snoc in hB.
    repeat split => //=.
    + now rewrite hA ht ha.
    + now apply on_free_vars_subst1.
    + now apply on_free_vars_subst1.

  (* --- 18. cumul_zeta ------------------------------------------ proved -- *)
  - intros Γ pb na A t a B hj hty hΓ.
    destruct hj as [ha (s & hAs & _)]. cbn in ha.
    destruct (Hty _ _ _ hΓ hAs) as [hA _].
    destruct (Hty _ _ _ hΓ ha) as [hao _].
    assert (hΓ' : is_closed_context (Γ ,, vdef na a A))
      by now apply on_free_vars_ctx_snoc_def.
    destruct (Hty _ _ _ hΓ' hty) as [ht hB].
    rewrite open_snoc in ht. rewrite open_snoc in hB.
    repeat split => //=.
    + now rewrite hao hA ht.
    + now apply on_free_vars_subst1.
    + now apply on_free_vars_subst1.

  (* --- 19. cumul_rel ------------------------------------------- proved -- *)
  - intros Γ pb i body decl _ hnth hbody hΓ.
    assert (hd : test_decl (on_free_vars (addnP (0 + S i) (shiftnP #|Γ| xpred0))) decl).
    { eapply nth_error_on_free_vars_ctx; tea.
      - rewrite addnP0. now rewrite on_free_vars_ctx_on_ctx_free_vars.
      - cbn. rewrite /shiftnP. apply/orP; left. apply/Nat.ltb_lt.
        now apply nth_error_Some_length in hnth. }
    move: hd. rewrite /test_decl hbody /=.
    move=> /andP [] hty hbdy.
    repeat split => //=.
    + rewrite /shiftnP. apply/orP; left. apply/Nat.ltb_lt.
      now apply nth_error_Some_length in hnth.
    + now apply on_free_vars_lift0.
    + now apply on_free_vars_lift0.

  (* --- 20. cumul_iota_rel -------------------------------------- proved -- *)
  - intros Γ pb ci mdecl idecl c u args p ps brs br indices predctx ptm
      hdecl ht hrel hret hside hbrty hnth hlen hΓ.
    destruct (Hty _ _ _ hΓ ht) as [hctor hind].
    assert (hargs : forallb (on_free_vars (shiftnP #|Γ| xpred0)) args).
    { move: hctor. rewrite on_free_vars_mkApps /=. trivial. }
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { move: hind. rewrite on_free_vars_mkApps /=. trivial. }
    rewrite forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts typing Σ Hty Hwfl Hindpctx Hcstrbctx hΓ hdecl hret
                hside hbrty hpars) as [hpctx hpreturn hbrsf hptm].
    pose proof (nth_error_all hnth hbrsf) as hbr.
    move/andP: hbr => [] hbctx hbbody.
    repeat split.
    + cbn. apply/and5P; split => //. now apply All_forallb.
    + eapply on_free_vars_iota_red; tea.
    + rewrite on_free_vars_mkApps. apply/andP; split; [exact hptm|].
      rewrite forallb_app hindices /=. now rewrite hctor.

  (* --- 21. cumul_iota_irrel ------------------------------------ proved -- *)
  (* The two obligations that used to be admitted here are exactly the two the
     repair of [cumul_iota_irrel] supplies.  The generated branches now store
     the *uninstantiated* [cstr_branch_context ci mdecl cdecl], whose
     [test_context_k .. #|pparams|] closedness is [Hcstrbctx]
     ([closed_cstr_branch_context_npars]); and the rule now carries the
     let-free premise [context_assumptions br.(bcontext) = #|br.(bcontext)|],
     which together with [iota_red 0] makes the two arities agree. *)
  - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
      hdecl ht hirr hret hside hbrty hnthc hnthbr cbty hconv ihconv hlet ci_br
      get_proj hΓ.
    destruct (Hty _ _ _ hΓ ht) as [hc hind].
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { move: hind. rewrite on_free_vars_mkApps /=. trivial. }
    rewrite forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts typing Σ Hty Hwfl Hindpctx Hcstrbctx hΓ hdecl hret
                hside hbrty hpars) as [hpctx hpreturn hbrsf hptm].
    pose proof (nth_error_all hnthbr hbrsf) as hbr.
    move/andP: hbr => [] hbctx hbbody.
    assert (hnpars : #|p.(pparams)| = ind_npars mdecl).
    { destruct hside as [? wf_pred ? ? ? ? ? ? ?].
      exact (wf_predicate_length_pars wf_pred). }
    (* the context the generated branches store: uninstantiated, hence closed
       under the parameters, which is what [on_free_vars] asks of a
       [bcontext]. *)
    assert (hcbctx : test_context_k (fun k => on_free_vars (closedP k xpredT))
                       #|p.(pparams)| (cstr_branch_context ci.(ci_ind) mdecl cdecl)).
    { rewrite test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
        hnpars.
      apply (Hcstrbctx ci.(ci_ind) 0 mdecl idecl cdecl).
      split; [exact hdecl | exact hnthc]. }
    (* the 0-th branch context, the instantiated branch context [cbty.1] and
       [cstr_branch_context] all have the same length. *)
    destruct hbrty as [wf_brs brs_ty].
    apply Forall2_All2 in wf_brs.
    eapply All2i_All2_mix_left in brs_ty; tea.
    pose proof (All2i_nth_error brs_ty hnthc hnthbr) as [hwfbr [halpha _]].
    assert (hcbtylen : #|cbty.1| = #|br.(bcontext)|).
    { rewrite /cbty case_branch_type_fst.
      exact (case_branch_context_length hwfbr). }
    assert (hcbctxlen : #|cstr_branch_context ci.(ci_ind) mdecl cdecl| = #|cbty.1|).
    { rewrite hcbtylen. symmetry. exact (All2_length halpha). }
    repeat split.
    + cbn. apply/and5P; split => //. now apply All_forallb.
    + (* [wf_local_closed_context] on the branch context of the 0-th branch,
         which is what [on_free_vars_make_projections] needs for the entries of
         [ctx_args = map decl_type cbty.1]. *)
      assert (hbrctx : on_free_vars_ctx (shiftnP #|Γ| xpred0) cbty.1).
      { pose proof (All2i_nth_error brs_ty hnthc hnthbr) as [_ [_ [wfbr _]]].
        pose proof (Hwfl _ wfbr) as h.
        move: h. rewrite on_free_vars_ctx_app. now move/andP => []. }
      eapply on_free_vars_iota_red; [| exact hpars | exact hbctx | exact hbbody |].
      * apply on_free_vars_make_projections;
          [exact hpars | exact hpctx
           | exact hcbctx | exact hc | exact hcbctxlen
           | rewrite length_map; lia | ].
        intros i T hi. rewrite length_map.
        eapply nth_error_map_decl_type_on_free_vars; tea.
      * (* [#|get_proj c| = 0 + context_assumptions br.(bcontext)]: the
           projection list has one entry per declaration of [cbty.1], and
           [iota_red 0] consumes [context_assumptions br.(bcontext)] of them,
           which the let-free premise [hlet] equates with [#|br.(bcontext)|]. *)
        rewrite /get_proj make_projections_length length_map hcbtylen /=.
        now rewrite hlet.
    + rewrite on_free_vars_mkApps. apply/andP; split; [exact hptm|].
      rewrite forallb_app hindices /=. now rewrite hc.

  (* --- 22. cumul_fix ------------------------------------------- proved -- *)
  - intros Γ pb mfix idx args narg fn T hty _ hunf _ hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hT].
    assert (hl' := hl). rewrite on_free_vars_mkApps in hl'.
    move/andP: hl' => [] hfix hargs.
    repeat split => //.
    rewrite on_free_vars_mkApps hargs andb_true_r.
    now eapply on_free_vars_unfold_fix.

  (* --- 23. cumul_cofix_case ------------------------------------ proved -- *)
  - intros Γ pb ip p mfix idx args narg fn brs T hty hunf hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hT].
    repeat split => //.
    move: hl => /= /and5P [] h1 h2 h3 h4 h5.
    rewrite on_free_vars_mkApps in h4. move/andP: h4 => [] hcofix hargs.
    apply/and5P; split => //.
    rewrite on_free_vars_mkApps hargs andb_true_r.
    now eapply on_free_vars_unfold_cofix.

  (* --- 24. cumul_cofix_proj ------------------------------------ proved -- *)
  - intros Γ pb pr mfix idx args narg fn T hty hunf hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hT].
    assert (hl' := hl). cbn in hl'. rewrite on_free_vars_mkApps in hl'.
    move/andP: hl' => [] hcofix hargs.
    repeat split => //.
    cbn. rewrite on_free_vars_mkApps hargs andb_true_r.
    now eapply on_free_vars_unfold_cofix.

  (* --- 25. cumul_delta ----------------------------------------- proved -- *)
  - intros Γ pb c decl body hdecl ui hty hbody hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hA].
    repeat split => //.
    rewrite on_free_vars_subst_instance.
    apply closed_on_free_vars. exact (Hcstbody _ _ _ hdecl hbody).

  (* --- 26. cumul_proj ------------------------------------------ proved -- *)
  - intros Γ pb pr args ui arg T hty hnth hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hT].
    assert (hl' := hl). cbn in hl'. rewrite on_free_vars_mkApps in hl'.
    move/andP: hl' => [] _ hargs.
    repeat split => //.
    move/forallb_All: hargs => hargs.
    exact (nth_error_all hnth hargs).

  (* --- 27. cumul_PI -------------------------------------------- proved -- *)
  - intros Γ pb t u A ht hu _ hΓ.
    destruct (Hty _ _ _ hΓ ht) as [ht' hA].
    destruct (Hty _ _ _ hΓ hu) as [hu' _].
    repeat split => //.

  (* --- 28. cumul_eta_fun --------------------------------------- proved -- *)
  - intros Γ pb na t u A B _ ht hu _ _ hΓ.
    destruct (Hty _ _ _ hΓ ht) as [ht' hprod].
    destruct (Hty _ _ _ hΓ hu) as [hu' _].
    repeat split => //.

  (* --- 29. cumul_eta_record ------------------------------------ proved -- *)
  - intros Γ pb t u pr mdecl idecl cdecl pdecl ui args _ ind ht hu
      nargs build_record get_proj _ _ hΓ.
    destruct (Hty _ _ _ hΓ ht) as [ht' hind].
    destruct (Hty _ _ _ hΓ hu) as [hu' _].
    repeat split => //.
Qed.

(* [cumulSpec0] is parameterised by the [typing] relation and the notation of
   PCUICCumulativitySpec.v leaves that parameter open; pin it here. *)
Local Notation " Σ ;;; Γ ⊢ t ≤s[ pb ] u : A " :=
  (@cumulSpec0 _ typing Σ Γ pb t u A) (only parsing) : type_scope.

Lemma cumulSpec0_is_open {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {Γ pb t u A} :
  is_closed_context Γ ->
  Σ ;;; Γ ⊢ t ≤s[pb] u : A ->
  is_open_term Γ t × is_open_term Γ u × is_open_term Γ A.
Proof.
  intros hΓ h.
  unshelve eapply (cumulSpec0_is_open_gen typing Σ _ _ _ _ _ _ _ Γ pb t u A h hΓ).
  - intros Δ v B _ hv.
    exact (subject_is_open_term hv, type_is_open_term hv).
  - intros c decl hd. exact (declared_constant_closed_type hd).
  - intros c decl body hd hb.
    exact (declared_constant_closed_body Σ c decl body wfΣ hd hb).
  - intros p mdecl idecl cdecl pdecl hd.
    exact (declared_projection_closed_type hd).
  - intros Δ hΔ. exact (wf_local_closed_context hΔ).
  - intros ind mdecl idecl hd.
    rewrite (declared_minductive_ind_npars (proj1 hd)).
    eapply closed_ind_predicate_context; tea.
    eapply (declared_minductive_closed (Σ := Σ.1)). exact (proj1 hd).
  - intros ind i mdecl idecl cdecl hd.
    exact (closed_cstr_branch_context_npars hd).
Qed.
