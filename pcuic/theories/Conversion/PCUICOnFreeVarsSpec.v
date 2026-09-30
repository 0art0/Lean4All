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
  rw /iota_red.
  apply on_free_vars_subst.
  { rw forallb_rev forallb_skipn //. }
  len.
  rw length_skipn hlen.
  replace (npar + context_assumptions br.(bcontext) - npar)
    with (context_assumptions br.(bcontext)) by lia.
  rw /expand_lets.
  assert (hass : context_assumptions (inst_case_branch_context p br)
                 = context_assumptions br.(bcontext))
    by (rw /inst_case_branch_context; now len).
  rw -hass.
  eapply on_free_vars_expand_lets_k.
  - reflexivity.
  - eapply on_free_vars_ctx_inst_case_context; trea.
  - rw /inst_case_branch_context. len. all: exact hbody.
Qed.

(** The lift in each projection's motive absorbs the predicate-context
   binders, so the projection accumulator stays open at a fixed predicate.
   First recover typings for the entries of [ctx_inst]. Longer notes:
   [proof-commentary.md#pcuiconfreevarsspec]. *)
Lemma ctx_inst_typed_ofv {typ : global_env_ext -> context -> term -> term -> Type}
  {Σ : global_env_ext} {Γ inst Δ} :
  ctx_inst (typ Σ) Γ inst Δ -> All (fun a => ∑ T, typ Σ Γ a T) inst.
Proof.
  induction 1.
  - constructor.
  - constructor; [now exists t|assumption].
  - assumption.
Qed.

(** Closedness is required of the stored [bctx]; [ctx] supplies the
   branch-body indices. Their equal lengths keep those indices in scope.
   Expanding lets aligns field types with the projection substitution. *)
Lemma on_free_vars_make_projections P ci c pparams pindices puinst pcontext bctx ctx ctx_args :
  forallb (on_free_vars P) pparams ->
  forallb (on_free_vars P) pindices ->
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pparams| pcontext ->
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pparams| bctx ->
  on_free_vars P c ->
  #|bctx| = #|ctx| ->
  #|ctx_args| <= #|ctx| ->
  on_free_vars_ctx P ctx_args ->
  forallb (on_free_vars P)
    (make_projections ci c pparams pindices puinst pcontext bctx ctx ctx_args).
Proof.
  induction ctx_args as [|d ctx_args ih];
    intros hpars hinds hpctx hbctx hc hlenb hlen hargs => //=.
  cbn in hlen.
  move: (on_free_vars_ctx_snoc_impl hargs) => [] hctx hd.
  assert (hrec : forallb (on_free_vars P)
                   (make_projections ci c pparams pindices puinst pcontext bctx ctx ctx_args)).
  { apply ih => //. lia. }
  destruct d as [na [b|] ty] => //=.
  move: hd. rw /on_free_vars_decl /test_decl /= => hT.
  apply/andP; split; cycle 1.
  { exact hrec. }
  cbn. apply/and5P; split.
  - by rw hpars hinds.
  - (* the return predicate
       [lift0 #|pcontext| (subst0 proj_list (expand_lets ctx_args ty))] *)
    cbn. eapply on_free_vars_lift0. rw addnP_shiftnP.
    apply on_free_vars_subst; [exact hrec|].
    rw make_projections_length /expand_lets.
    eapply on_free_vars_expand_lets_k => //.
  - exact hpctx.
  - exact hc.
  - cbn. rw hbctx /= andb_true_r.
    rw /shiftnP hlenb.
    destruct (Nat.ltb_spec (#|ctx| - S #|ctx_args|) #|ctx|); [reflexivity|].
    exfalso. lia.
Qed.

(** ** the projection list of [cumul_η_record] *)

(** A projection node now records the instance, the parameters of the
    scrutinee's type and the sort of the field's type, so the free variables of
    the eta expansion's projection list are those of the parameters and of the
    record value; the instance and the sort carry none. *)
Lemma on_free_vars_record_projections P ind mdecl idecl u params x :
  forallb (on_free_vars P) params ->
  on_free_vars P x ->
  forallb (on_free_vars P) (record_projections ind mdecl idecl u params x).
Proof.
  intros hparams hx. rw /record_projections /mapi.
  generalize 0 as k.
  induction idecl.(ind_projs) as [|a projs ih]; intros k => //=.
  now rw hparams hx /= ih.
Qed.

(** ** [it_mkLambda_or_LetIn] *)

(** An annotated [tLambda] records its codomain, so [mkLambda_or_LetIn] threads
    the body's TYPE along with the body, and both sit under the binder.  The
    sort the node records carries no variable. *)
Lemma on_free_vars_mkLambda_or_LetIn P (d : context_decl) T s t :
  on_free_vars P (mkLambda_or_LetIn d T s t) =
  [&& on_free_vars_decl P d, on_free_vars (shiftnP 1 P) T
    & on_free_vars (shiftnP 1 P) t].
Proof.
  destruct d as [na [b|] ty ds]; rw /mkLambda_or_LetIn /on_free_vars_decl
    /test_decl /foroptb /=; try bool_congr.
  (* A let records the body before the body's type, a lambda the other way
     round. *)
  now rw [X in _ && X]andbC.
Qed.

(** The type the fold threads is built from the declaration and the previous
    type alone, so it is open one binder lower. *)
Lemma on_free_vars_type_of_lambda_or_LetIn P (d : context_decl) T s :
  on_free_vars_decl P d ->
  on_free_vars (shiftnP 1 P) T ->
  on_free_vars P (type_of_lambda_or_LetIn d (T, s)).1.
Proof.
  destruct d as [na [b|] ty ds]; rw /type_of_lambda_or_LetIn /on_free_vars_decl
    /test_decl /foroptb /=.
  - move/andP => [] hb hty hT.
    apply on_free_vars_subst => /=; [now rw hb|exact hT].
  - move=> hty hT. now rw hty hT.
Qed.

Lemma on_free_vars_it_mkLambda_or_LetIn P Δ T s t :
  on_free_vars_ctx P Δ ->
  on_free_vars (shiftnP #|Δ| P) T ->
  on_free_vars (shiftnP #|Δ| P) t ->
  on_free_vars P (it_mkLambda_or_LetIn Δ T s t).
Proof.
  revert P T s t. induction Δ as [|d Δ ih]; intros P T s t.
  - cbn. rw !shiftnP0. now move=> _ _ ht.
  - rw on_free_vars_ctx_snoc. move/andP => [] hΔ hd hT ht.
    change (d :: Δ) with ([d] ++ Δ).
    rw it_mkLambda_or_LetIn_app /=.
    assert (hshift : forall u, on_free_vars (shiftnP #|d :: Δ| P) u ->
                               on_free_vars (shiftnP 1 (shiftnP #|Δ| P)) u).
    { intros u hu. rw (on_free_vars_ext _ _ _ (shiftnP_add 1 #|Δ| P)).
      exact hu. }
    apply ih.
    + exact hΔ.
    + apply on_free_vars_type_of_lambda_or_LetIn; [exact hd|now apply hshift].
    + rw on_free_vars_mkLambda_or_LetIn hd /=.
      now rw (hshift _ hT) (hshift _ ht).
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
  rw (hpq _ _ _ r hq) /=. now apply IHX.
Qed.

Lemma All2_All_forallb {A B} {R : A -> B -> Type}
  (q : A -> bool) (p : B -> bool) {l1 l2} :
  All2 R l1 l2 ->
  (forall x y, R x y -> q x -> p y) ->
  forallb q l1 -> forallb p l2.
Proof.
  induction 1 => //= hpq /andP [] hq hqs.
  rw (hpq _ _ r hq) /=. now apply IHX.
Qed.

(** ** small helpers on [is_open_term] / [is_closed_context] *)

Lemma open_snoc (Γ : context) d t :
  is_open_term (Γ ,, d) t = on_free_vars (shiftnP 1 (shiftnP #|Γ| xpred0)) t.
Proof.
  symmetry. cbn -[on_free_vars].
  now rw (on_free_vars_ext _ _ t (shiftnP_add 1 #|Γ| xpred0)).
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
  intros hP i j hij hi. rw /shiftnP in hi |- *.
  destruct (Nat.ltb_spec j k) as [|hjk]; [reflexivity|].
  destruct (Nat.ltb_spec i k) as [hik|hik]; [lia|].
  cbn in hi |- *. eapply hP; [|exact hi]. lia.
Qed.

Lemma on_free_vars_shiftnP_down_closed P k t :
  down_closedP P -> on_free_vars P t -> on_free_vars (shiftnP k P) t.
Proof.
  intros hP. apply on_free_vars_impl. intros i hi.
  rw /shiftnP. destruct (Nat.ltb_spec i k) as [|hik]; [reflexivity|].
  cbn. eapply hP; [|exact hi]. lia.
Qed.

Lemma down_closedP_xpred0 : down_closedP xpred0.
Proof. now intros i j hij. Qed.

(** ** [closedn] and openness at [shiftnP n xpred0]

   They are the same test, which is what lets the closedness lemmas about the
   COMPUTED spines of the annotated syntax ([closedn_app_spine],
   [closedn_it_mkLambda_or_LetIn]) serve the openness statements below. *)

Lemma closedn_eq_open n t : closedn n t = on_free_vars (shiftnP n xpred0) t.
Proof.
  rw closedP_on_free_vars. exact (on_free_vars_ext _ _ _ (closedP_shiftnP n)).
Qed.

Lemma forallb_closedn_eq_open n l :
  forallb (closedn n) l = forallb (on_free_vars (shiftnP n xpred0)) l.
Proof. induction l => //=. now rw closedn_eq_open IHl. Qed.

Lemma closedn_ctx_eq_open n ctx :
  closedn_ctx n ctx = on_free_vars_ctx (shiftnP n xpred0) ctx.
Proof. rw closedn_ctx_on_free_vars. now rw (closedP_shiftnP n). Qed.

(** A walk relating two instantiations of the same telescope consumes one
    argument per assumption, exactly as [ctx_inst] does.  This belongs beside
    [cumul_ctx_inst_All2] in PCUICCumulativitySpec.v; it is stated here so that
    the ported prefix does not have to be rebuilt for it. *)
Lemma cumul_ctx_inst_length {cumul Γ inst inst' Δ} :
  cumul_ctx_inst cumul Γ inst inst' Δ -> #|inst| = context_assumptions Δ.
Proof.
  induction 1 as [|na s t i i' inst inst' Δ r c ih|na s b t inst inst' Δ c ih];
    cbn => //.
  - rw ih /subst_telescope. now len.
  - rw ih /subst_telescope. now len.
Qed.

Lemma closedn_of_open_snoc (Γ : context) n t :
  on_free_vars (shiftnP n (shiftnP #|Γ| xpred0)) t -> closedn (#|Γ| + n) t.
Proof.
  intro h. rw closedn_eq_open (Nat.add_comm #|Γ| n).
  rw -(on_free_vars_ext _ _ _ (shiftnP_add n #|Γ| xpred0)). exact h.
Qed.

(** The type of a match is the motive APPLIED to the indices and the scrutinee,
    and the spine of that application is COMPUTED from the predicate context:
    its annotations are open exactly when the context, the type the walk ends
    at and the arguments are.  That is [closedn_app_spine], read through the
    bridge above. *)
Lemma open_case_type (Γ predctx : context) (p : predicate term)
    (indices : list term) (c : term) :
  on_free_vars_ctx (shiftnP #|Γ| xpred0) predctx ->
  on_free_vars (shiftnP #|p.(pcontext)| (shiftnP #|Γ| xpred0)) p.(preturn) ->
  #|predctx| = #|p.(pcontext)| ->
  forallb (on_free_vars (shiftnP #|Γ| xpred0)) indices ->
  is_open_term Γ c ->
  is_open_term Γ (case_type predctx p indices c).
Proof.
  intros hpredctx hpreturn hpredlen hindices hc.
  rw -closedn_eq_open /case_type closedn_mkApps.
  apply/andP; split.
  - rw /case_motive. apply closedn_it_mkLambda_or_LetIn.
    + now rw closedn_ctx_eq_open.
    + reflexivity.
    + apply closedn_of_open_snoc. rw hpredlen. exact hpreturn.
  - apply closedn_app_spine.
    + now rw closedn_ctx_eq_open.
    + reflexivity.
    + rw forallb_closedn_eq_open forallb_app /=. now rw hindices hc.
Qed.

Lemma fix_context_closed P Γ (m : mfixpoint) :
  down_closedP P ->
  on_free_vars_ctx P Γ ->
  All (fun d => on_free_vars (shiftnP #|Γ| P) d.(dtype)) m ->
  on_free_vars_ctx P (Γ ,,, fix_context m).
Proof.
  intros hP hΓ hm.
  (* A definition of a mutual block records the sort of its type, which this
     copy keeps. *)
  set (m' := map (fun d => {| dname := dname d; dtype := dtype d;
                              dbody := dtype d; rarg := rarg d;
                              dsort := dsort d |}) m).
  assert (efc : fix_context m' = fix_context m).
  { rw /fix_context /m' mapi_map //. }
  assert (elen : #|m'| = #|m|) by apply length_map.
  rw on_free_vars_ctx_app hΓ /= -efc.
  apply on_free_vars_fix_context.
  subst m'. apply All_map. eapply All_impl; tea. cbn.
  intros d hd. rw /test_def /= hd /=.
  apply on_free_vars_shiftnP_down_closed => //.
  now apply down_closedP_shiftnP.
Qed.

(** Track free variables in each part of a case term. *)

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
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) brs ->
  forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pparams) ->
  [× test_context_k (fun k => on_free_vars (closedP k xpredT))
       #|p.(pparams)| p.(pcontext),
     on_free_vars (shiftnP #|p.(pcontext)| (shiftnP #|Γ| xpred0)) p.(preturn),
     All (fun br => test_context_k (fun k => on_free_vars (closedP k xpredT))
                      #|p.(pparams)| br.(bcontext) &&
                    on_free_vars (shiftnP #|br.(bcontext)| (shiftnP #|Γ| xpred0))
                      br.(bbody)) brs,
     (* The predicate context's openness and its length: what
        [open_case_type] needs of the COMPUTED spine of a match's type, in
        place of the motive's openness that used to be enough. *)
     on_free_vars_ctx (shiftnP #|Γ| xpred0)
       (case_predicate_context ci.(ci_ind) mdecl idecl p) &
     #|case_predicate_context ci.(ci_ind) mdecl idecl p| = #|p.(pcontext)|].
Proof.
  intros hΓ hdecl hret hside hbrty hpars.
  destruct hside as [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim
                     elim_relevance ind_inst not_cofinite].
  destruct hbrty as [wf_brs brs_ty].
  set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  assert (hpctx : test_context_k (fun k => on_free_vars (closedP k xpredT))
                    #|p.(pparams)| p.(pcontext)).
  { rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
      (closedn_ctx_alpha conv_pctx) (wf_predicate_length_pars wf_pred).
    now apply Hindpctx. }
  assert (hΓpred : is_closed_context (Γ ,,, predctx)) by exact (Hwfl _ wf_pctx).
  assert (hpredlen : #|predctx| = #|p.(pcontext)|)
    by exact (case_predicate_context_length wf_pred).
  assert (hpreturn : on_free_vars (shiftnP #|p.(pcontext)| (shiftnP #|Γ| xpred0))
                       p.(preturn)).
  { rw (on_free_vars_ext _ _ _ (shiftnP_add #|p.(pcontext)| #|Γ| xpred0)).
    pose proof (fst (Hty _ _ _ hΓpred hret)) as h.
    revert h. now rw app_context_length hpredlen. }
  assert (hpredctx : on_free_vars_ctx (shiftnP #|Γ| xpred0) predctx).
  { move: hΓpred. rw on_free_vars_ctx_app. now move/andP => []. }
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
    + rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
        (closedn_ctx_alpha halpha) (wf_predicate_length_pars wf_pred).
      exact hcl.
    + rw (on_free_vars_ext _ _ _ (shiftnP_add #|br.(bcontext)| #|Γ| xpred0)).
      pose proof (fst (Hty _ _ _ (Hwfl _ wfbr) hbody)) as h.
      revert h. rw app_context_length case_branch_type_fst
        (case_branch_context_length hwfbr). trivial.
Qed.

(** Prove openness generically in the typing relation, assuming openness of
   typed terms, contexts, and declaration data. [cumulSpec0_is_open] below
   instantiates these premises with the typing lemmas. *)

Lemma cumulSpec0_is_open_gen {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext)
  (Hty : forall Δ v B, is_closed_context Δ -> typing Σ Δ v B ->
           is_open_term Δ v × is_open_term Δ B)
  (Hcstty : forall c decl, declared_constant Σ c decl -> closed decl.(cst_type))
  (Hindty : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
              closed idecl.(ind_type))
  (Hctorty : forall c mdecl idecl cdecl u,
               declared_constructor Σ c mdecl idecl cdecl ->
               closed (type_of_constructor mdecl cdecl c u))
  (* A constructor node's TYPE is no longer a declared type at an instance: its
     indices are the declared ones under the substitution its arguments make,
     so what has to be known of the declaration is that its constructors are
     closed. *)
  (Hinddecl : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
                closed_inductive_decl mdecl)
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
  (* Both sides are SATURATED nodes, so what has to be open is their arguments,
     which the [cumul_ctx_inst] premise relates pairwise; the node's type is a
     sort, and no declared arity comes into it. *)
  - intros Γ pb i ui ui' args args' mdecl idecl _ hdecl _ _ _ hargs hΓ.
    pose proof (hall := cumul_ctx_inst_All2 hargs).
    repeat split => //=.
    + apply All_forallb. eapply (All2_All_left hall).
      intros x y [A [_ ih]]. exact (fst (ih hΓ)).
    + apply All_forallb. eapply (All2_All_right hall).
      intros x y [A [_ ih]]. exact (fst (snd (ih hΓ))).

  (* --- 6. cumul_Construct -------------------------------------- proved -- *)
  (* The arguments as at [cumul_Ind].  The type is the node's own: its
     parameters are among those arguments and its indices are the declared ones
     under the substitution the arguments make, which is closed under as many
     variables as the arguments are. *)
  - intros Γ pb i k ui ui' args args' mdecl idecl cdecl _ hdecl _ _ _ hargs hΓ.
    pose proof (hall := cumul_ctx_inst_All2 hargs).
    assert (hargso : forallb (on_free_vars (shiftnP #|Γ| xpred0)) args).
    { apply All_forallb. eapply (All2_All_left hall).
      intros x y [A [_ ih]]. exact (fst (ih hΓ)). }
    assert (hargso' : forallb (on_free_vars (shiftnP #|Γ| xpred0)) args').
    { apply All_forallb. eapply (All2_All_right hall).
      intros x y [A [_ ih]]. exact (fst (snd (ih hΓ))). }
    assert (hlen : #|args| = context_assumptions (cstr_telescope i mdecl cdecl ui)).
    { erewrite cumul_ctx_inst_length; [|exact hargs]. now rw context_assumptions_rev. }
    destruct hdecl as [hidecl hcdecl].
    assert (hcb : closed_constructor_body mdecl cdecl).
    { pose proof (hmd := Hinddecl _ _ _ hidecl).
      pose proof (hall' := closed_ind_closed_cstrs hmd hidecl).
      exact (nth_error_all hcdecl hall'). }
    split; [exact hargso|]. split; [exact hargso'|].
    rw /cstr_node_type /= forallb_app. apply/andP; split.
    + move/forallb_All: hargso => hallo. apply All_forallb. now apply All_firstn.
    + rw -forallb_closedn_eq_open.
      eapply closedn_cstr_node_indices; [exact (Hinddecl _ _ _ hidecl)|exact hcb| |exact hlen].
      now rw forallb_closedn_eq_open.

  (* --- 7. cumul_Sort ------------------------------------------- proved -- *)
  - intros Γ pb s s' _ _ _ _ hΓ. now repeat split.

  (* --- 8. cumul_Const ------------------------------------------ proved -- *)
  - intros Γ pb c decl ui ui' _ hdecl _ _ _ hΓ.
    repeat split => //=.
    rw on_free_vars_subst_instance.
    apply closed_on_free_vars. exact (Hcstty _ _ hdecl).

  (* --- 9. cumul_App -------------------------------------------- proved -- *)
  (* An application records its domain and its codomain, and the codomain sits
     under the binder, which is what the extended context is for. *)
  - intros Γ pb na na' t t' u u' A A' B B' sA sA' sB sB' _ _ _ _ _ _ _ ihA _ ihB
      _ iht _ ihu hΓ.
    destruct (ihA hΓ) as [hA [hA' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na sA A))
      by now apply on_free_vars_ctx_snoc_ass.
    destruct (ihB hΓ') as [hB [hB' _]].
    rw open_snoc in hB. rw open_snoc in hB'.
    destruct (iht hΓ) as [ht [ht' _]].
    destruct (ihu hΓ) as [hu [hu' _]].
    repeat split => //=.
    + now rw hA hB ht hu.
    + now rw hA' hB' ht' hu'.
    + now apply on_free_vars_subst1.

  (* --- 10. cumul_Lambda ---------------------------------------- proved -- *)
  - intros Γ pb na na' ty ty' codom codom' s s' s2 s2' t t' _ _ _ _ _ _ _ ihty
      _ ihcod _ iht hΓ.
    destruct (ihty hΓ) as [hty [hty' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na s ty))
      by now apply on_free_vars_ctx_snoc_ass.
    destruct (ihcod hΓ') as [hcod [hcod' _]].
    destruct (iht hΓ') as [ht [ht' _]].
    rw open_snoc in hcod. rw open_snoc in hcod'.
    rw open_snoc in ht. rw open_snoc in ht'.
    repeat split => //=.
    + now rw hty hcod ht.
    + now rw hty' hcod' ht'.
    + now rw hty hcod.

  (* --- 11. cumul_Prod ------------------------------------------ proved -- *)
  - intros Γ pb na na' a a' b b' s1 s1' s2 s2' _ _ _ _ _ _ _ iha _ ihb hΓ.
    destruct (iha hΓ) as [ha [ha' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na s1 a))
      by now apply on_free_vars_ctx_snoc_ass.
    destruct (ihb hΓ') as [hb [hb' _]].
    rw open_snoc in hb. rw open_snoc in hb'.
    repeat split => //=.
    + now rw ha hb.
    + now rw ha' hb'.

  (* --- 12. cumul_LetIn ----------------------------------------- proved -- *)
  (* A let records the type of its bound term AND the type of its body, and the
     latter sits under the binder. *)
  - intros Γ pb na na' t t' ty ty' codom codom' s s' s2 u u' _ _ _ _ _ iht _ ihty
      _ ihcod _ ihu hΓ.
    destruct (iht hΓ) as [ht [ht' _]].
    destruct (ihty hΓ) as [hty [hty' _]].
    assert (hΓ' : is_closed_context (Γ ,, vdef na s t ty))
      by now apply on_free_vars_ctx_snoc_def.
    destruct (ihcod hΓ') as [hcod [hcod' _]].
    destruct (ihu hΓ') as [hu [hu' _]].
    rw open_snoc in hcod. rw open_snoc in hcod'.
    rw open_snoc in hu. rw open_snoc in hu'.
    repeat split => //=.
    + now rw ht hty hu hcod.
    + now rw ht' hty' hu' hcod'.
    + now apply on_free_vars_subst1.

  (* --- 13. cumul_Case ------------------------------------------ proved -- *)
  - intros Γ pb ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm'
      hdecl hsort hret hside hbrty _ _ hside' _ hp hcc ihc hbrs _ hΓ.
    destruct (ihc hΓ) as [hco [hco' hind]].
    (* the scrutinee's type is the saturated NODE, so its openness IS that of
       the parameters and indices it carries *)
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices))
      by exact hind.
    rw forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    assert (hpinds : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pindices)).
    { destruct hside as [_ _ _ _ _ _ _ _ _ _ heqi]. now rw heqi. }
    destruct (case_open_facts typing Σ Hty Hwfl Hindpctx Hcstrbctx hΓ hdecl hret
                hside hbrty hpars) as [hpctx hpreturn hbrsf hpredctx hpredlen].
    destruct hp as [hpars3 [huniv [hpctxeq hpret']]].
    assert (hparlen : #|p.(pparams)| = #|p'.(pparams)|).
    { destruct hside as [_ [hl _] _ _ _ _ _ _ _ _ _].
      destruct hside' as [_ [hr _] _ _ _ _ _ _ _ _ _]. congruence. }
    pose proof (hpars2 := cumul_ctx_inst_All2 hpars3).
    destruct (All2_app_inv_l _ _ _ _ _ _ hpars2) as (r1 & r2 & er & hpars3' & _).
    assert (er1 : r1 = p'.(pparams)).
    { pose proof (h := All2_length hpars3'). revert er.
      rw -{1}(firstn_skipn #|p'.(pparams)| (p'.(pparams) ++ p'.(pindices))).
      rw firstn_app Nat.sub_diag firstn_O app_nil_r firstn_all2; [lia|].
      intro e.
      exact (proj1 (app_inj_length_l _ _ _ _ (eq_sym e) ltac:(lia))). }
    rw er1 in hpars3'.
    clear hpars3 hpars2. rename hpars3' into hpars3.
    assert (hpctxlen : #|p.(pcontext)| = #|p'.(pcontext)|) by exact (All2_length hpctxeq).
    (* the parameters of [p'] *)
    assert (hpars' : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p'.(pparams)).
    { refine (All2_All_forallb _ _ hpars3 _ hpars).
      intros x y [A [_ ih]] _. exact (fst (snd (ih hΓ))). }
    (* the return predicate of [p'] *)
    assert (hΓip : is_closed_context (Γ ,,, inst_case_predicate_context p)).
    { exact (on_free_vars_ctx_inst_case_context_weak xpred0 Γ p.(pparams)
               p.(puinst) p.(pcontext) hpars hpctx hΓ). }
    assert (hpreturn' : on_free_vars (shiftnP #|p'.(pcontext)| (shiftnP #|Γ| xpred0))
                          p'.(preturn)).
    { rw (on_free_vars_ext _ _ _ (shiftnP_add #|p'.(pcontext)| #|Γ| xpred0)).
      pose proof (fst (snd (snd hpret' hΓip))) as h.
      revert h. rw app_context_length inst_case_predicate_context_length.
      now rw -hpctxlen. }
    (* the context of [p'] is closed w.r.t. its parameters *)
    assert (hpctx' : test_context_k (fun k => on_free_vars (closedP k xpredT))
                       #|p'.(pparams)| p'.(pcontext)).
    { rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
        -hparlen -(closedn_ctx_alpha hpctxeq).
      move: hpctx. now rw test_context_k_closed_on_free_vars_ctx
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
      - rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
          -hparlen -(closedn_ctx_alpha hctxeq).
        move: hbctx. now rw test_context_k_closed_on_free_vars_ctx
          -closedn_ctx_on_free_vars.
      - assert (hΓib : is_closed_context (Γ ,,, inst_case_branch_context p br)).
        { exact (on_free_vars_ctx_inst_case_context_weak xpred0 Γ p.(pparams)
                   p.(puinst) br.(bcontext) hpars hbctx hΓ). }
        rw -hbrlen (on_free_vars_ext _ _ _
          (shiftnP_add #|br.(bcontext)| #|Γ| xpred0)).
        pose proof (fst (snd (snd ih hΓib))) as h.
        revert h. now rw app_context_length inst_case_branch_context_length. }
    repeat split.
    + cbn. apply/and5P; split => //; try (by rw hpars hpinds). now apply All_forallb.
    + assert (hpinds' : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p'.(pindices)).
      { destruct hside' as [_ _ _ _ _ _ _ inst' _ _ heqi'].
        rw heqi'.
        pose proof (snd (All_app (ctx_inst_typed_ofv inst'))) as hall.
        eapply All_forallb, All_impl; [exact hall|].
        intros x [T hT]. exact (fst (Hty _ _ _ hΓ hT)). }
      cbn. apply/and5P; split => //; try (by rw hpars' hpinds').
    + exact (open_case_type Γ predctx p indices c hpredctx hpreturn hpredlen
               hindices hco).

  (* --- 14. cumul_Proj ------------------------------------------ proved -- *)
  (* The node records the parameters of the scrutinee's type, which the
     [cumul_ctx_inst] premise relates pairwise; the scrutinee's type being the
     saturated node is what gives them on the left. *)
  - intros Γ pb pr c c' ui ui' mdecl idecl cdecl pdecl args args' s s' hdecl _ _
      _ _ _ hlen _ hargs _ ih _ hΓ.
    destruct (ih hΓ) as [hc [hc' hind]].
    assert (hargso : forallb (on_free_vars (shiftnP #|Γ| xpred0)) args) by exact hind.
    assert (hargso' : forallb (on_free_vars (shiftnP #|Γ| xpred0)) args').
    { pose proof (hall := cumul_ctx_inst_All2 hargs).
      apply All_forallb. eapply (All2_All_right hall).
      intros x y [A [_ ihx]]. exact (fst (snd (ihx hΓ))). }
    repeat split => //=.
    + now rw hargso hc.
    + now rw hargso' hc'.
    + apply on_free_vars_subst.
      * cbn. rw hc /=. now rw forallb_rev.
      * cbn; len. rw hlen on_free_vars_subst_instance.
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
      rw /test_def hd /=. cbn in hbod.
      pose proof (fst (Hty _ _ _ hfc hbod)) as h.
      rw (on_free_vars_ext _ _ _ (shiftnP_add #|m| #|Γ| xpred0)).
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
      rw /test_def hd /=. cbn in hbod.
      pose proof (fst (Hty _ _ _ hfc hbod)) as h.
      rw (on_free_vars_ext _ _ _ (shiftnP_add #|m| #|Γ| xpred0)).
      revert h. len. all: trivial. }
    repeat split.
    + exact (hopen _ hty1 hbod1).
    + exact (hopen _ hty2 hbod2).
    + exact (nth_error_all hnth (hdtype _ hty1)).

  (* --- 17. cumul_beta ------------------------------------------ proved -- *)
  (* The redex is an application whose function is a lambda, and the two nodes
     record the same domain and codomain. *)
  - intros Γ pb na A t a B sA sB hj hBs hty hta hΓ.
    destruct hj as [_ (s & hAs & _)].
    destruct (Hty _ _ _ hΓ hAs) as [hA _].
    assert (hΓ' : is_closed_context (Γ ,, vass na sA A))
      by now apply on_free_vars_ctx_snoc_ass.
    destruct (Hty _ _ _ hΓ' hty) as [ht hB].
    destruct (Hty _ _ _ hΓ hta) as [ha _].
    rw open_snoc in ht. rw open_snoc in hB.
    repeat split => //=.
    + now rw hA hB ht ha.
    + now apply on_free_vars_subst1.
    + now apply on_free_vars_subst1.

  (* --- 18. cumul_zeta ------------------------------------------ proved -- *)
  - intros Γ pb na A t a B sA sB hj hty hBs hΓ.
    destruct hj as [ha (s & hAs & _)]. cbn in ha.
    destruct (Hty _ _ _ hΓ hAs) as [hA _].
    destruct (Hty _ _ _ hΓ ha) as [hao _].
    assert (hΓ' : is_closed_context (Γ ,, vdef na sA a A))
      by now apply on_free_vars_ctx_snoc_def.
    destruct (Hty _ _ _ hΓ' hty) as [ht hB].
    rw open_snoc in ht. rw open_snoc in hB.
    repeat split => //=.
    + now rw hao hA ht hB.
    + now apply on_free_vars_subst1.
    + now apply on_free_vars_subst1.

  (* --- 19. cumul_rel ------------------------------------------- proved -- *)
  - intros Γ pb i body decl _ hnth hbody hΓ.
    assert (hd : test_decl (on_free_vars (addnP (0 + S i) (shiftnP #|Γ| xpred0))) decl).
    { eapply nth_error_on_free_vars_ctx; tea.
      - rw addnP0. now rw on_free_vars_ctx_on_ctx_free_vars.
      - cbn. rw /shiftnP. apply/orP; left. apply/Nat.ltb_lt.
        now apply nth_error_Some_length in hnth. }
    move: hd. rw /test_decl hbody /=.
    move=> /andP [] hty hbdy.
    repeat split => //=.
    + rw /shiftnP. apply/orP; left. apply/Nat.ltb_lt.
      now apply nth_error_Some_length in hnth.
    + now apply on_free_vars_lift0.
    + now apply on_free_vars_lift0.

  (* --- 20. cumul_iota_rel -------------------------------------- proved -- *)
  (* The rule now names the constructor's declaration, walks its telescope and
     states what the node's type is, since the scrutinee is a saturated node. *)
  - intros Γ pb ci mdecl idecl cdecl c u args p ps brs br indices predctx ptm
      hdecl hui hindrel ht hrel hnthc hci hnode hret hside hbrty hres hnth hlen hΓ.
    destruct (Hty _ _ _ hΓ ht) as [hctor hind].
    (* both the scrutinee and its type are saturated NODES *)
    assert (hargs : forallb (on_free_vars (shiftnP #|Γ| xpred0)) args) by exact hctor.
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices))
      by exact hind.
    rw forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    assert (hpinds : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pindices)).
    { destruct hside as [_ _ _ _ _ _ _ _ _ _ heqi]. now rw heqi. }
    destruct (case_open_facts typing Σ Hty Hwfl Hindpctx Hcstrbctx hΓ hdecl hret
                hside hbrty hpars) as [hpctx hpreturn hbrsf hpredctx hpredlen].
    pose proof (nth_error_all hnth hbrsf) as hbr.
    move/andP: hbr => [] hbctx hbbody.
    repeat split.
    + cbn. apply/and5P; split => //; try (by rw hpars hpinds). now apply All_forallb.
    + eapply on_free_vars_iota_red; tea.
    + exact (open_case_type Γ predctx p indices _ hpredctx hpreturn hpredlen
               hindices hctor).

  (* --- 21. cumul_iota_irrel ------------------------------------ proved -- *)
  (* The generated branches store the *uninstantiated*
     [cstr_branch_context ci mdecl cdecl], whose [test_context_k .. #|pparams|]
     closedness is [Hcstrbctx] ([closed_cstr_branch_context_npars]); and the
     projection list has one entry per assumption of [cbty.1], which is exactly
     the number of terms [iota_red 0] consumes
     ([make_projections_case_branch_length]), with no let-free restriction. *)
  - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
      hdecl hindrel helim ht hirr hret hside hbrty hres hnthc hnthbr cbty hconv ihconv ci_br
      get_proj hΓ.
    destruct (Hty _ _ _ hΓ ht) as [hc hind].
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices))
      by exact hind.
    rw forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    assert (hpinds : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pindices)).
    { destruct hside as [_ _ _ _ _ _ _ _ _ _ heqi]. now rw heqi. }
    destruct (case_open_facts typing Σ Hty Hwfl Hindpctx Hcstrbctx hΓ hdecl hret
                hside hbrty hpars) as [hpctx hpreturn hbrsf hpredctx hpredlen].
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
    { rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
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
    { rw /cbty case_branch_type_fst.
      exact (case_branch_context_length hwfbr). }
    assert (hcbctxlen : #|cstr_branch_context ci.(ci_ind) mdecl cdecl| = #|cbty.1|).
    { rw hcbtylen. symmetry. exact (All2_length halpha). }
    repeat split.
    + cbn. apply/and5P; split => //; try (by rw hpars hpinds). now apply All_forallb.
    + (* [wf_local_closed_context] on the branch context of the 0-th branch,
         which is the [on_free_vars_ctx] hypothesis
         [on_free_vars_make_projections] asks of [ctx_args = cbty.1]. *)
      assert (hbrctx : on_free_vars_ctx (shiftnP #|Γ| xpred0) cbty.1).
      { pose proof (All2i_nth_error brs_ty hnthc hnthbr) as [_ [_ [wfbr _]]].
        pose proof (Hwfl _ wfbr) as h.
        move: h. rw on_free_vars_ctx_app. now move/andP => []. }
      eapply on_free_vars_iota_red; [| exact hpars | exact hbctx | exact hbbody |].
      * rw /get_proj forallb_rev.
        apply on_free_vars_make_projections;
          [exact hpars | exact hpinds | exact hpctx
           | exact hcbctx | exact hc | exact hcbctxlen
           | lia | exact hbrctx].
      * (* [#|get_proj c| = 0 + context_assumptions br.(bcontext)]: the
           projection list has one entry per assumption of [cbty.1], and
           [iota_red 0] consumes [context_assumptions br.(bcontext)] of
           them. *)
        rw /get_proj /=.
        now apply (make_projections_case_branch_length _ mdecl idecl cdecl p br
                     ptm ci_br c).
    + exact (open_case_type Γ predctx p indices c hpredctx hpreturn hpredlen
               hindices hc).

  (* --- 22. cumul_fix ------------------------------------------- proved -- *)
  - intros Γ pb mfix idx args narg fn arg Targ T hty hunf _ _ _ _ hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hT].
    assert (hl' := hl). rw on_free_vars_mkApps in hl'.
    move/andP: hl' => [] hfix hargs.
    repeat split => //.
    rw on_free_vars_mkApps hargs andb_true_r.
    now eapply on_free_vars_unfold_fix.

  (* --- 23. cumul_cofix_case ------------------------------------ proved -- *)
  - intros Γ pb ip mdecl idecl p mfix idx args narg fn brs T _ _ hty hred hunf hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hT].
    repeat split => //.
    move: hl => /= /and5P [] h1 h2 h3 h4 h5.
    rw on_free_vars_mkApps in h4. move/andP: h4 => [] hcofix hargs.
    apply/and5P; split => //.
    rw on_free_vars_mkApps hargs andb_true_r.
    now eapply on_free_vars_unfold_cofix.

  (* --- 24. cumul_cofix_proj ------------------------------------ proved -- *)
  (* A projection node carries the parameters of the scrutinee's type, which the
     reduction leaves alone. *)
  - intros Γ pb pr ui pars sp mfix idx args narg fn T hty _ hunf hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hT].
    assert (hl' := hl). cbn in hl'.
    move/andP: hl' => [] hpars hl''.
    rw on_free_vars_mkApps in hl''. move/andP: hl'' => [] hcofix hargs.
    repeat split => //.
    cbn. rw hpars /= on_free_vars_mkApps hargs andb_true_r.
    now eapply on_free_vars_unfold_cofix.

  (* --- 25. cumul_delta ----------------------------------------- proved -- *)
  - intros Γ pb c decl body hdecl ui hty hbody hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hA].
    repeat split => //.
    rw on_free_vars_subst_instance.
    apply closed_on_free_vars. exact (Hcstbody _ _ _ hdecl hbody).

  (* --- 26. cumul_proj ------------------------------------------ proved -- *)
  (* The scrutinee is a saturated constructor node, so the projected field is
     one of the arguments its openness hands over. *)
  - intros Γ pb pr ui pars sp mdecl idecl cdecl pdecl args ui' arg T
      hty _ hnth _ _ _ hΓ.
    destruct (Hty _ _ _ hΓ hty) as [hl hT].
    assert (hl' := hl). cbn in hl'.
    move/andP: hl' => [] _ hargs.
    repeat split => //.
    move/forallb_All: hargs => hargs'.
    exact (nth_error_all hnth hargs').

  (* --- 27. cumul_PI -------------------------------------------- proved -- *)
  - intros Γ pb t u A ht hu _ hΓ.
    destruct (Hty _ _ _ hΓ ht) as [ht' hA].
    destruct (Hty _ _ _ hΓ hu) as [hu' _].
    repeat split => //.

  (* --- 28. cumul_eta_fun --------------------------------------- proved -- *)
  - intros Γ pb na t u A B sA sB _ _ ht hu _ _ hΓ.
    destruct (Hty _ _ _ hΓ ht) as [ht' hprod].
    destruct (Hty _ _ _ hΓ hu) as [hu' _].
    repeat split => //.

  (* --- 29. cumul_eta_record ------------------------------------ proved -- *)
  (* The expansion is a constructor node applied to the parameters and the
     projections, and nothing of it is needed here: both endpoints are typed. *)
  - intros Γ pb t u ind mdecl idecl cdecl ui args _ _ ht hu _ _ hΓ.
    destruct (Hty _ _ _ hΓ ht) as [ht' hind].
    destruct (Hty _ _ _ hΓ hu) as [hu' _].
    repeat split => //.
  - intros Γ pb t u A ht hu _ hΓ.
    destruct (Hty _ _ _ hΓ ht) as [ht' hA].
    destruct (Hty _ _ _ hΓ hu) as [hu' _].
    repeat split => //.

Qed.

(* [cumulSpec0] is parameterised by the [typing] relation and the notation of
   PCUICCumulativitySpec.v leaves that parameter open; pin it here. *)
#[warning="-notation-overridden"] Local Notation " Σ ;;; Γ ⊢ t ≤s[ pb ] u : A " :=
  (@cumulSpec0 _ typing Σ Γ pb t u A) (only parsing) : type_scope.

Lemma cumulSpec0_is_open {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {Γ pb t u A} :
  is_closed_context Γ ->
  Σ ;;; Γ ⊢ t ≤s[pb] u : A ->
  is_open_term Γ t × is_open_term Γ u × is_open_term Γ A.
Proof.
  intros hΓ h.
  unshelve eapply (cumulSpec0_is_open_gen typing Σ _ _ _ _ _ _ _ _ _ _ Γ pb t u A h hΓ).
  - intros Δ v B _ hv.
    exact (subject_is_open_term hv, type_is_open_term hv).
  - intros c decl hd. exact (declared_constant_closed_type hd).
  - intros ind mdecl idecl hd.
    exact (declared_inductive_closed_type _ _ _ _ wfΣ hd).
  - intros c mdecl idecl cdecl ui hd.
    exact (declared_constructor_closed_type hd).
  - intros ind mdecl idecl hd.
    eapply (declared_minductive_closed (Σ := Σ.1)). exact (proj1 hd).
  - intros c decl body hd hb.
    exact (declared_constant_closed_body Σ c decl body wfΣ hd hb).
  - intros p mdecl idecl cdecl pdecl hd.
    exact (declared_projection_closed_type hd).
  - intros Δ hΔ. exact (wf_local_closed_context hΔ).
  - intros ind mdecl idecl hd.
    rw (declared_minductive_ind_npars (proj1 hd)).
    eapply closed_ind_predicate_context; tea.
    eapply (declared_minductive_closed (Σ := Σ.1)). exact (proj1 hd).
  - intros ind i mdecl idecl cdecl hd.
    exact (closed_cstr_branch_context_npars hd).
Qed.
