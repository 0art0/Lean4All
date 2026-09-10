(* Distributed under the terms of the MIT license. *)
(** * Renaming, and hence weakening, for the algorithmic conversion.

    Weakening is a corollary of renaming here, exactly as it is for typing on
    this branch (Typing/PCUICWeakeningTyp.v derives [weakening_typing] from
    [typing_rename_P] of Typing/PCUICRenameTyp.v).  Doing it that way is not
    only economical: the renaming statement is the one that survives the
    passage under a binder, which every rule of [cd_Prod], [cd_eta_fun],
    [cn_Case] and [cn_Fix] takes.

    ** Why renaming works where substitution does not

    Conversion/PCUICAlgoConvSubst.v records that the algorithmic relation is
    NOT closed under substitution by any structural argument, because weak
    head normal forms are not: substituting a lambda for the head variable of
    a neutral application turns it into a beta redex.  A renaming cannot do
    that.  It sends a variable to a variable, so it preserves the head former
    of every term, and the only context sensitive parts of [whnf], [whne] and
    [whred1] are [whne_tRel] and [wh_rel], which look at the BODY stored at a
    variable.  Requiring the renaming to preserve that is enough, and it is
    what [ren_bodies_eq] below says.

    [urenaming] alone does not say it.  Its condition on bodies is one-sided:
    a defined variable must go to a defined variable, but an ASSUMPTION may
    legitimately go to a variable that has a body (the comment at
    Syntax/PCUICRenameDef.v says so in as many words: "renaming allows
    instantiating an assumption with a well-typed body").  Under such a
    renaming [whne_tRel] is destroyed and [wh_rel] is created, so the extra
    condition is genuinely needed.  It costs the client nothing: the
    weakening renaming, and the shift of any renaming under a context
    extension, both satisfy it.

    ** What is assumed

    NOTHING.  This file used to park one case of [whred1_rename], the
    [wh_iota_irrel] step, whose reduct is a projection list built by
    [make_projections]; the four SHAPE equations that case needs do not
    follow from the rule's own premises, and the natural strengthening of the
    rule is refutable (section 84 of TO_REVIEW.md).  The repair is in
    [whred1_rename] itself, which now carries a TYPING of its subject rather
    than the bare closedness: [PCUICAlgoConvRenameIota.typing_tCase_shape]
    reads all four equations off [type_Case], and
    [whred1_rename_iota_irrel_prem] closes the case outright.

    So everything here is proved over [wf Σ], and in particular the four
    judgement induction uses no open statement of PCUICAlgoConv.v.  That
    matters for the intended client, symmetry (O5): (O5) is one of the
    ingredients of (O8), so a weakening lemma resting on (O8) would be
    circular there. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars PCUICInduction
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICGuardCondition
     PCUICSigmaCalculus PCUICClosed PCUICClosedTyp PCUICOnFreeVarsConv
     PCUICRenameDef PCUICRenameConv PCUICInstDef PCUICWeakeningConv
     PCUICRenameTyp PCUICWeakeningTyp PCUICContextConversionTyp
     PCUICGlobalEnv PCUICNormal PCUICAlgoConvRenameIota PCUICAlgoConv.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * Renamings that preserve the body structure of the context               *)
(* ========================================================================== *)

(** Whether the [i]th declaration exists and whether it has a body.  Only this
    much of the context is what [whne_tRel], [whne_tRel_free] and [wh_rel]
    read, so only this much has to be preserved. *)
Definition body_shape (Γ : context) (i : nat) : option bool :=
  option_map (fun d => match d.(decl_body) with Some _ => true | None => false end)
             (nth_error Γ i).

Definition ren_bodies_eq (Γ Δ : context) (f : nat -> nat) : Prop :=
  forall i, body_shape Δ (f i) = body_shape Γ i.

Lemma ren_bodies_eq_id {Γ} : ren_bodies_eq Γ Γ id.
Proof. intro i; reflexivity. Qed.

(** The body shape of a renamed context is that of the context: [rename_decl]
    is a [map_decl], and [option_map] preserves [Some]ness. *)
Lemma body_shape_rename_context {f Ξ i} :
  body_shape (rename_context f Ξ) i = body_shape Ξ i.
Proof.
  unfold body_shape.
  destruct (nth_error Ξ i) as [d|] eqn:e.
  - rewrite (rename_context_nth_error _ _ _ _ e) /=.
    now destruct d as [? [] ?].
  - rewrite nth_error_None in e.
    rewrite (proj2 (nth_error_None _ _)); [|reflexivity].
    now rewrite rename_context_length.
Qed.

(** The shift of a body preserving renaming under a context extension is one
    again; the extension on the target is the renamed extension, which is what
    every use site has. *)
Lemma ren_bodies_eq_shiftn {Γ Δ f Ξ} :
  ren_bodies_eq Γ Δ f ->
  ren_bodies_eq (Γ ,,, Ξ) (Δ ,,, rename_context f Ξ) (shiftn #|Ξ| f).
Proof.
  intros h i. unfold shiftn.
  set (n := #|Ξ|).
  assert (hlen : #|rename_context f Ξ| = n) by apply rename_context_length.
  destruct (Nat.ltb_spec i n) as [hi|hi].
  - (* inside the extension, on both sides *)
    unfold body_shape.
    rewrite nth_error_app_lt; [lia|].
    rewrite nth_error_app_lt; [exact hi|].
    exact (body_shape_rename_context (f := f) (Ξ := Ξ) (i := i)).
  - (* past the extension: the shift lands past the renamed one *)
    unfold body_shape.
    rewrite nth_error_app_ge; [lia|].
    rewrite nth_error_app_ge; [exact hi|].
    rewrite hlen.
    replace (n + f (i - n) - n) with (f (i - n)) by lia.
    exact (h (i - n)).
Qed.

(** The two facts the normal form proofs read off. *)
Lemma ren_bodies_assumption {Γ Δ f i} :
  ren_bodies_eq Γ Δ f ->
  option_map decl_body (nth_error Γ i) = Some None ->
  option_map decl_body (nth_error Δ (f i)) = Some None.
Proof.
  intros h e. specialize (h i). unfold body_shape in h.
  destruct (nth_error Γ i) as [d|]; [|discriminate].
  cbn in e, h. destruct d as [? [] ?]; [discriminate|].
  cbn in h. destruct (nth_error Δ (f i)) as [d'|]; [|discriminate].
  cbn in h |- *. now destruct d' as [? [] ?].
Qed.

Lemma ren_bodies_free {Γ Δ f i} :
  ren_bodies_eq Γ Δ f ->
  nth_error Γ i = None -> nth_error Δ (f i) = None.
Proof.
  intros h e. specialize (h i). unfold body_shape in h.
  rewrite e /= in h.
  now destruct (nth_error Δ (f i)).
Qed.

(* ========================================================================== *)
(** * Head formers, and the two syntactic guards, under a renaming            *)
(* ========================================================================== *)

Lemma head_rename f t : head (rename f t) = rename f (head t).
Proof.
  unfold head.
  destruct (decompose_app t) as [hd args] eqn:e.
  now rewrite (decompose_app_rename (r := f) e).
Qed.

Lemma isFixApp_rename f t : isFixApp (rename f t) = isFixApp t.
Proof.
  unfold isFixApp. rewrite head_rename.
  now destruct (head t).
Qed.

Lemma isConstruct_app_rename f t : isConstruct_app (rename f t) = isConstruct_app t.
Proof.
  unfold isConstruct_app.
  change (fst (decompose_app ?x)) with (head x).
  rewrite head_rename. now destruct (head t).
Qed.

(* ========================================================================== *)
(** * The case [whred1_rename] used to park, kept as a record                 *)
(* ========================================================================== *)

(** NOTHING BELOW IS ASSUMED ANY MORE.  [whred1_rename] proves the
    [wh_iota_irrel] case outright, because it carries a TYPING of its subject;
    the two definitions and the lemma in this section are what the file
    assumed while it carried only closedness, and they are kept because they
    record, in statements rather than in prose, exactly what the closedness
    premise was short of.  Nothing refers to them.

    [wh_iota_irrel] is the strategy's restriction of
    [PCUICReduction.red_iota_irrel]; see the header of
    Conversion/PCUICNormal.v for why the strategy has to contain it.  Pushing
    a renaming through it means pushing one through the PROJECTION LIST its
    reduct is applied to, and that is done once already, for the conversion
    rule this step shadows, as
    [Typing/PCUICRenameTyp.cumul_iota_irrel_rename].  What stops that proof
    from being reused verbatim is that it reads its openness facts off
    [type_Case]'s side conditions, through [case_open_facts_typing], and
    [wh_iota_irrel] carries [PCUICReduction.red_iota_irrel]'s premises only.
    So discharging it means either giving the rule [case_side_conditions] and
    [case_branch_typing] as premises, which is the whole of [type_Case] on a
    reduction rule, or recovering them from a typing of the subject.  The
    second is what [whred1_rename] now does, through
    [PCUICAlgoConvRenameIota.typing_tCase_shape].

    Conversion/PCUICAlgoConvRenameIota.v had settled the first horn of that
    alternative, and more cheaply than it sounds: what
    [cumul_iota_irrel_rename] reads off the side conditions is used only
    through FOUR LENGTHS, the parameter count, the predicate context length,
    the branch context length and the number of assumptions of the branch
    context, so the commutation lemmas are restated over those alone.  What
    stayed open, until the typing arrived, was the four lengths themselves.

    Stated as exactly the case it stands for, the step itself being a
    hypothesis, and with the two components of [ren_change] spelled out so
    that the statement can be written before that record is: it is a
    sub-statement of the OLD [whred1_rename], the one that carried
    [closedn #|Γ| t], hence neither false nor vacuous. *)
Definition whred1_rename_iota_irrel {cf : checker_flags}
  (Σ : global_env_ext) : Type :=
  forall Γ Δ f ci mdecl idecl cdecl ind k u args p brs br,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                        p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                        cbty.1 cbty.1) in
    renaming (shiftnP #|Γ| xpredT) Σ Γ Δ f -> ren_bodies_eq Γ Δ f ->
    Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs
           ⇝w iota_red 0 p (get_proj (mkApps (tConstruct ind k u) args)) br ->
    closedn #|Γ| (tCase ci p (mkApps (tConstruct ind k u) args) brs) ->
    Σ ;;; Δ |- rename f (tCase ci p (mkApps (tConstruct ind k u) args) brs)
           ⇝w rename f (iota_red 0 p (get_proj (mkApps (tConstruct ind k u) args)) br).

(** ** Why closedness was not enough

    The four shape equations of [PCUICAlgoConvRenameIota.case_shape] are the
    only thing the case needs beyond the rule's own premises, and
    [PCUICAlgoConvRenameIota.whred1_rename_iota_irrel_prem] proves it from
    them.  They do NOT follow from the premises: over an inductive in [SProp]
    with no parameter, no index and one nullary constructor, a predicate whose
    [pcontext] is empty satisfies the [declared_inductive], the typing of the
    constructor spine, the [is_irrelevant], the two [nth_error]s, the
    [wf_local] and the conversion, while [#|pcontext p| = S #|ind_indices
    idecl|] fails; so an assumption saying that the shape follows from the
    premises alone is refutable, and none was ever made.  A TYPING of the
    subject does pin them, which is why [whred1_rename] carries one.

    What was assumed in the meantime is the COMPLEMENTARY CASE of the
    statement itself: [whred1_rename_iota_irrel_illshaped] is
    [whred1_rename_iota_irrel] with the extra premise that the shape
    equations do NOT hold.  Being a restriction of the statement it wants, it
    is neither false nor vacuous, and it is tied to exactly the same data.
    [whred1_rename_iota_irrel_of_illshaped] below turns it back into
    [whred1_rename_iota_irrel].  Both are now unused. *)
Definition whred1_rename_iota_irrel_illshaped {cf : checker_flags}
  (Σ : global_env_ext) : Type :=
  forall Γ Δ f ci mdecl idecl cdecl ind k u args p brs br,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                        p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                        cbty.1 cbty.1) in
    ~ case_shape ci.(ci_ind) mdecl idecl cdecl p br ->
    renaming (shiftnP #|Γ| xpredT) Σ Γ Δ f -> ren_bodies_eq Γ Δ f ->
    Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs
           ⇝w iota_red 0 p (get_proj (mkApps (tConstruct ind k u) args)) br ->
    closedn #|Γ| (tCase ci p (mkApps (tConstruct ind k u) args) brs) ->
    Σ ;;; Δ |- rename f (tCase ci p (mkApps (tConstruct ind k u) args) brs)
           ⇝w rename f (iota_red 0 p (get_proj (mkApps (tConstruct ind k u) args)) br).

Lemma whred1_rename_iota_irrel_of_illshaped {cf : checker_flags}
  {Σ : global_env_ext} {wfΣ : wf Σ} :
  whred1_rename_iota_irrel_illshaped Σ -> whred1_rename_iota_irrel Σ.
Proof.
  intros hill Γ Δ f ci mdecl idecl cdecl ind k u args p brs br
    predctx ptm cbty ci_br get_proj hren hbod hstep hcl.
  remember (iota_red 0 p (get_proj (mkApps (tConstruct ind k u) args)) br) as v
    eqn:hv.
  clear hv.
  depelim hstep.

  - (* wh_iota: the same reduct, reached by the RELEVANT rule.  Nothing about
       the projections is needed, so this is the [wh_iota] case of
       [whred1_rename] verbatim. *)
    match goal with H : mkApps _ _ = mkApps _ _ |- _ =>
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl] end.
    noconf hhd. subst args.
    cbn in hcl. rtoProp.
    match goal with hn : nth_error _ _ = Some _,
                    hb : is_true (test_branches_k _ _ _ _) |- _ =>
      pose proof (hbr := nth_error_forallb hn hb) end.
    unfold test_branch_k in hbr. move/andP: hbr => [] hbctx _.
    match goal with hl : #|_| = (_ + _)%nat |- _ =>
      assert (hskip : #|skipn ci.(ci_npar) args0| = context_assumptions (bcontext br0))
        by (rewrite length_skipn hl; lia) end.
    rewrite (rename_iota_red f p ci.(ci_npar) args0 br0 hskip hbctx).
    cbn [rename]. rewrite rename_mkApps. cbn [rename].
    eapply wh_iota.
    + match goal with ht : Σ ;;; Γ |- _ : _ |- _ =>
        pose proof (ht' := typing_rename_P hren ht) end.
      rewrite ?rename_mkApps ?map_app /= in ht'. cbn. exact ht'.
    + match goal with hr : is_relevant _ _ Γ _ |- _ =>
        destruct hr as (s' & hs & hsr) end.
      pose proof (hs' := typing_rename_P hren hs).
      rewrite ?rename_mkApps ?map_app /= in hs'.
      exists s'. split; [cbn; exact hs'|exact hsr].
    + match goal with hn : nth_error _ _ = Some _ |- _ =>
        rewrite nth_error_map hn // end.
    + cbn. len.

  - (* wh_iota_irrel, the case itself *)
    match goal with H : mkApps _ _ = mkApps _ _ |- _ =>
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl] end.
    noconf hhd. subst args.
    pose proof (hcl' := hcl). cbn in hcl'. rtoProp.
    match goal with hn : nth_error brs 0 = Some _,
                    hb : is_true (test_branches_k _ _ _ _) |- _ =>
      pose proof (hbr := nth_error_forallb hn hb) end.
    unfold test_branch_k in hbr. move/andP: hbr => [] hbctx _.
    match goal with
    | d : declared_inductive _ _ ?md ?id, hnc : nth_error (ind_ctors ?id) 0 = Some ?cd,
      hnb : nth_error brs 0 = Some ?b |- _ =>
      destruct (case_shape_dec ci.(ci_ind) md id cd p b) as [hshape|hshape]
    end.
    + eapply whred1_rename_iota_irrel_prem; tea.
    + eapply hill; tea.
      eapply wh_iota_irrel; tea.

  - (* wh_cofix_case: the scrutinee cannot have both head formers *)
    exfalso.
    match goal with H : mkApps _ _ = mkApps _ _ |- _ =>
      pose proof (e' := f_equal head H) end.
    rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
    rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.

  - (* wh_case: a constructor spine does not step *)
    exfalso. eapply whred1_tConstruct; eassumption.
Qed.

(* ========================================================================== *)
(** * Normal forms and the strategy under a renaming                          *)
(* ========================================================================== *)

Section AlgoRename.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The two hypotheses always travel together, and always extend together, so
    they are bundled exactly as [ctx_change] bundles the three hypotheses of
    (O12) in Conversion/PCUICAlgoConvCtx.v.  The predicate is [xpredT]: no use
    site here needs to restrict which variables the renaming is asked about,
    since the algorithmic judgements never carry an [on_free_vars] side
    condition. *)
Record ren_change (Γ Δ : context) (f : nat -> nat) : Type := mk_ren_change {
  rch_ren : renaming (shiftnP #|Γ| xpredT) Σ Γ Δ f;
  rch_bodies : ren_bodies_eq Γ Δ f }.

Arguments rch_ren {Γ Δ f}.
Arguments rch_bodies {Γ Δ f}.

Lemma rch_wf {Γ Δ f} : ren_change Γ Δ f -> wf_local Σ Δ.
Proof using Type. intro h. exact h.(rch_ren).1. Qed.

(** Extending by a context: the target extension is the renamed one, and its
    well formedness has to be supplied, exactly as [wfl_ren] supplies it at
    each site in Typing/PCUICRenameTyp.v. *)
Lemma ren_change_app {Γ Δ f Ξ} :
  ren_change Γ Δ f ->
  wf_local Σ (Δ ,,, rename_context f Ξ) ->
  ren_change (Γ ,,, Ξ) (Δ ,,, rename_context f Ξ) (shiftn #|Ξ| f).
Proof using Type.
  intros h w. split; [|exact (ren_bodies_eq_shiftn h.(rch_bodies))].
  split; [exact w|].
  eapply urenaming_ext.
  { now rewrite length_app -shiftnP_add. }
  { reflexivity. }
  apply urenaming_context. exact h.(rch_ren).2.
Qed.

(** The one declaration case, which [cd_Prod], [cd_eta_fun] and [cd_Ind]'s
    binder all take.  Spelled out rather than read off [ren_change_app]
    because [rename_context f [vass na A]] carries a [shiftn 0 f] that has to
    be normalised away. *)
Lemma rename_context_vass {f na A} :
  rename_context f [vass na A] = [vass na (rename f A)].
Proof using Type.
  rewrite rename_context_snoc0 /=.
  unfold rename_decl, map_decl, vass; cbn.
  now rewrite (rename_ext _ _ (shiftn0 f) A).
Qed.

Lemma ren_change_vass {Γ Δ f na A} :
  ren_change Γ Δ f ->
  wf_local Σ (Δ ,, vass na (rename f A)) ->
  ren_change (Γ ,, vass na A) (Δ ,, vass na (rename f A)) (shiftn 1 f).
Proof using Type.
  intros h w.
  assert (w' : wf_local Σ (Δ ,,, rename_context f [vass na A]))
    by (rewrite rename_context_vass; exact w).
  pose proof (X := ren_change_app (Ξ := [vass na A]) h w').
  rewrite rename_context_vass in X. exact X.
Qed.

(** Typing and its two derived judgements, transported. *)
Lemma ty_ren {Γ Δ f t T} :
  ren_change Γ Δ f -> Σ ;;; Γ |- t : T -> Σ ;;; Δ |- rename f t : rename f T.
Proof using wfΣ. intros h ht. exact (typing_rename_P h.(rch_ren) ht). Qed.

Lemma lt_ren {Γ Δ f j} :
  ren_change Γ Δ f ->
  lift_typing0 (typing Σ Γ) j ->
  lift_typing0 (typing Σ Δ) (judgment_map (rename f) j).
Proof using wfΣ.
  intros h X.
  apply (lift_typing_map (P := typing Σ Δ) (rename f) j); [|reflexivity].
  eapply lift_typing_impl; [exact X|]. intros t T ht. exact (ty_ren h ht).
Qed.

Lemma is_rel_ren {Γ Δ f A} :
  ren_change Γ Δ f -> is_relevant typing Σ Γ A -> is_relevant typing Σ Δ (rename f A).
Proof using wfΣ.
  intros h (s & hs & hr). exists s. split; [exact (ty_ren h hs)|exact hr].
Qed.

Lemma is_irrel_ren {Γ Δ f A} :
  ren_change Γ Δ f -> is_irrelevant typing Σ Γ A -> is_irrelevant typing Σ Δ (rename f A).
Proof using wfΣ.
  intros h (s & hs & hr). exists s. split; [exact (ty_ren h hs)|exact hr].
Qed.

(** ** Weak head normal forms

    The two go together because [whne_tFix_irrel] carries a [whnf] premise,
    and that case is also the only one that carries typing derivations. *)
Lemma whne_whnf_rename {Γ Δ f} :
  ren_change Γ Δ f ->
  (forall t, whne Σ Γ t -> whne Σ Δ (rename f t)) ×
  (forall t, whnf Σ Γ t -> whnf Σ Δ (rename f t)).
Proof using wfΣ.
  intro h.
  apply (whne_whnf_mutrect Σ Γ
    (fun t _ => whne Σ Δ (rename f t)) (fun t _ => whnf Σ Δ (rename f t))); cbn.
  - intros i e. apply whne_tRel. exact (ren_bodies_assumption h.(rch_bodies) e).
  - intros i e. apply whne_tRel_free. exact (ren_bodies_free h.(rch_bodies) e).
  - intros id. apply whne_tVar.
  - intros n l. apply whne_tEvar.
  - intros c u decl d e. now eapply whne_tConst.
  - intros c u nf. now apply whne_tConst_free.
  - intros f0 a _ IH e. apply whne_tApp; [exact IH|].
    now rewrite isFixApp_rename.
  - intros mfix idx args hu. rewrite rename_mkApps /=.
    eapply whne_tFix_undef.
    unfold unfold_fix in *. rewrite nth_error_map.
    now destruct (nth_error mfix idx).
  - intros mfix idx args narg fn hu hn. rewrite rename_mkApps /=.
    eapply whne_tFix_short; [exact (rename_unfold_fix _ _ _ _ f hu)|].
    rewrite nth_error_map. now rewrite hn.
  - intros mfix idx args narg fn a hu hn _ IH. rewrite rename_mkApps /=.
    eapply whne_tFix_stuck; [exact (rename_unfold_fix _ _ _ _ f hu)| |exact IH].
    rewrite nth_error_map hn //.
  - intros mfix idx args narg fn a Targ hu hn _ IH ht hirr.
    rewrite rename_mkApps /=.
    eapply whne_tFix_irrel; [exact (rename_unfold_fix _ _ _ _ f hu)| |exact IH| |].
    + rewrite nth_error_map hn //.
    + exact (ty_ren h ht).
    + exact (is_irrel_ren h hirr).
  - intros ci p c brs _ IH. now apply whne_tCase.
  - intros p c _ IH. now apply whne_tProj.
  - intros t _ IH. now apply whnf_ne.
  - intros s. apply whnf_tSort.
  - intros na A B. apply whnf_tProd.
  - intros na A t. apply whnf_tLambda.
  - intros i u args. rewrite rename_mkApps /=. apply whnf_tInd.
  - intros i k u args. rewrite rename_mkApps /=. apply whnf_tConstruct.
  - intros mfix idx args. rewrite rename_mkApps /=. apply whnf_tCoFix.
  - intros p. apply whnf_tPrim.
Qed.

Lemma whne_rename {Γ Δ f t} :
  ren_change Γ Δ f -> whne Σ Γ t -> whne Σ Δ (rename f t).
Proof using wfΣ. intro h. exact (fst (whne_whnf_rename h) t). Qed.

Lemma whnf_rename {Γ Δ f t} :
  ren_change Γ Δ f -> whnf Σ Γ t -> whnf Σ Δ (rename f t).
Proof using wfΣ. intro h. exact (snd (whne_whnf_rename h) t). Qed.


(** ** The strategy

    A TYPING of the subject is carried, not merely its closedness.  Closedness
    is what most of the proof wants: [wh_iota] rebuilds the branch, and
    [rename_iota_red] only commutes when the branch context is closed with
    respect to the parameters, which is not decoration, since [rename_branch]
    leaves [bcontext] alone (it is a cache, reconstructible from the global
    environment) and a renaming that had to reach inside it would be wrong.
    That much comes from [subject_closed] and nothing else changes.

    What the typing buys is the [wh_iota_irrel] case.  That rule carries
    [red_iota_irrel]'s premises only, and they do NOT pin the four numbers
    Conversion/PCUICAlgoConvRenameIota.v's [case_shape] asks for; section 84
    of TO_REVIEW.md records the counterexample and why adding them to the
    RULE would be the wrong trade.  [typing_tCase_shape] reads all four off
    [type_Case] instead, so the case closes outright and nothing is parked.

    The typing is carried as [∑ T, Σ ;;; Γ |- t : T] through the induction,
    because the congruence rules step in a SUBTERM whose type is not the
    subject's; [typing_tApp_inv], [typing_tCase_scrut] and
    [typing_tProj_scrut] supply the subterm's typing at each of them. *)
Lemma whred1_rename {Γ Δ f t v T} :
  ren_change Γ Δ f ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Δ |- rename f t ⇝w rename f v.
Proof using wfΣ.
  intros h r hty0.
  assert (hwt : ∑ T', Σ ;;; Γ |- t : T') by (exists T; exact hty0).
  clear hty0. revert hwt.
  induction r as
    [na A b a | na b B t
    | i body e
    | cst decl body u hdecl hbody
    | ci cnum u args p brs br iargs hty hrel hnth hlen
    | ci mdecl idecl cdecl indices ind k u args p brs br s predctx ptm
      hdi hty' hirr hnc hnb cbty hwfl hconv ci_br gproj
    | ci p mfix idx args narg fn brs hu
    | pr mfix idx args narg fn hu
    | pr args u arg hnth
    | mfix idx args a narg fn Targ hu hlen hcon hty hrel
    | mfix idx args a a' narg fn hu hlen rstep ih
    | g g' a rstep ih
    | ci p c c' brs rstep ih
    | pr c c' rstep ih ]; intros [T' hT].

  (* --- wh_beta ------------------------------------------------------- *)
  - rewrite rename_subst10. cbn. apply wh_beta.

  (* --- wh_zeta ------------------------------------------------------- *)
  - rewrite rename_subst10. cbn. apply wh_zeta.

  (* --- wh_rel: the body stored at the target variable is the renamed
         body, which is the last conjunct of [urenaming] ----------------- *)
  - assert (hP : shiftnP #|Γ| xpredT i)
      by (unfold shiftnP; now destruct (Nat.ltb i #|Γ|)).
    destruct (nth_error Γ i) as [decl|] eqn:enth; [|discriminate].
    destruct (h.(rch_ren).2 i decl hP enth) as (decl' & e' & _ & _ & hb).
    cbn in e. injection e as ebody.
    rewrite ebody in hb. cbn in hb.
    destruct (decl_body decl') as [body'|] eqn:eb; cbn in hb; [|discriminate].
    injection hb as hb.
    assert (eq : rename f (lift0 (S i) body) = lift0 (S (f i)) body').
    { rewrite !lift_rename !rename_compose. exact hb. }
    cbn. rewrite eq. eapply wh_rel.
    rewrite e' /= eb //.

  (* --- wh_delta: the constant's body is closed ------------------------ *)
  - cbn. rewrite rename_subst_instance.
    rewrite (rename_closed f _ (declared_constant_closed_body _ _ _ _ wfΣ hdecl hbody)).
    now eapply wh_delta.

  (* --- wh_iota: [rename_iota_red] needs the branch context closed with
         respect to the parameters, which is what the subject's closedness,
         itself read off the typing by [subject_closed], supplies -------- *)
  - pose proof (hcl := subject_closed hT). cbn in hcl. rtoProp.
    match goal with hb : is_true (test_branches_k _ _ _ _) |- _ =>
      pose proof (hbr := nth_error_forallb hnth hb) end.
    unfold test_branch_k in hbr. move/andP: hbr => [] hbctx _.
    assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext)).
    { rewrite length_skipn hlen. lia. }
    rewrite (rename_iota_red f p ci.(ci_npar) args br hskip hbctx).
    cbn [rename]. rewrite rename_mkApps. cbn [rename].
    eapply wh_iota.
    (* [wh_iota] now pins its two premises to the predicate's inductive
       application, so both have to be pushed through the renaming rather than
       taken as they come; [rename_predicate] leaves [puinst] alone and maps
       [pparams], which is what [cbn] exposes. *)
    + pose proof (hty' := ty_ren h hty).
      rewrite ?rename_mkApps ?map_app /= in hty'. cbn. exact hty'.
    + pose proof (hrel' := is_rel_ren h hrel).
      rewrite ?rename_mkApps ?map_app /= in hrel'. cbn. exact hrel'.
    + rewrite nth_error_map hnth //.
    + cbn. rewrite length_map hlen //.

  (* --- wh_iota_irrel: the four shape equations the rule does NOT carry
         are read off the typing by [typing_tCase_shape], and
         [whred1_rename_iota_irrel_prem] then closes the case ------------ *)
  - pose proof (hcl := subject_closed hT). cbn in hcl. rtoProp.
    match goal with hb : is_true (test_branches_k _ _ _ _) |- _ =>
      pose proof (hbr := nth_error_forallb hnb hb) end.
    unfold test_branch_k in hbr. move/andP: hbr => [] hbctx _.
    destruct (typing_tCase_shape hT _ _ _ _ eq_refl)
      as (mdecl' & idecl' & hdi' & hpars & hpctx & hbrs).
    pose proof (hdig := declared_inductive_to_gen (wfΣ := wfΣ) hdi).
    pose proof (hdig' := declared_inductive_to_gen (wfΣ := wfΣ) hdi').
    destruct (declared_inductive_inj hdig hdig') as [-> ->].
    pose proof (hbr0 := All2i_nth_error hbrs hnc hnb).
    cbn in hbr0. destruct hbr0 as [hblen hbass].
    assert (hshape : case_shape ci.(ci_ind) mdecl idecl cdecl p br)
      by (repeat split; assumption).
    refine (whred1_rename_iota_irrel_prem Γ Δ f ci mdecl idecl cdecl indices
              ind k u args p brs br s h.(rch_ren) hshape hbctx hdi hty' hirr
              hnc hnb hwfl hconv).

  (* --- the two cofix unfoldings -------------------------------------- *)
  - cbn. rewrite !rename_mkApps /=.
    eapply wh_cofix_case. exact (rename_unfold_cofix _ _ _ _ f hu).
  - cbn. rewrite !rename_mkApps /=.
    eapply wh_cofix_proj. exact (rename_unfold_cofix _ _ _ _ f hu).

  (* --- wh_proj ------------------------------------------------------- *)
  - cbn. rewrite rename_mkApps /=. eapply wh_proj.
    rewrite nth_error_map hnth //.

  (* --- wh_fix -------------------------------------------------------- *)
  - cbn. rewrite !rename_mkApps map_app /=.
    eapply wh_fix.
    + exact (rename_unfold_fix _ _ _ _ f hu).
    + rewrite length_map //.
    + now rewrite isConstruct_app_rename.
    + exact (ty_ren h hty).
    + exact (is_rel_ren h hrel).

  (* --- the congruences: the induction hypothesis wants a typing of the
         SUBTERM the rule steps in, which the three inversions of
         Conversion/PCUICAlgoConvRenameIota.v supply --------------------- *)
  - cbn. rewrite !rename_mkApps /=.
    eapply wh_fix_arg; [exact (rename_unfold_fix _ _ _ _ f hu)| |].
    + rewrite length_map //.
    + apply ih. exact (typing_tApp_inv hT _ _ eq_refl).2.
  - cbn. apply wh_app. apply ih. exact (typing_tApp_inv hT _ _ eq_refl).1.
  - cbn. apply wh_case. apply ih.
    exact (typing_tCase_scrut hT _ _ _ _ eq_refl).
  - cbn. apply wh_proj_c. apply ih.
    exact (typing_tProj_scrut hT _ _ eq_refl).
Qed.

(** A typed reduction sequence, renamed.  Each step's typing premise comes
    from the derivation the sequence itself carries, so no side condition is
    needed here. *)
Lemma red_typed_rename {Γ Δ f A t u} :
  ren_change Γ Δ f ->
  red_typed typing Σ Γ A t u ->
  red_typed typing Σ Δ (rename f A) (rename f t) (rename f u).
Proof using wfΣ.
  intro h. induction 1 as [t ht|t w u ht r _ ih].
  - apply red_typed_refl. exact (ty_ren h ht).
  - eapply red_typed_step; [exact (ty_ren h ht)| |exact ih].
    eapply whred1_rename; [exact h|exact r|exact ht].
Qed.



(* ========================================================================== *)
(** * Plumbing for the nested premises                                        *)
(* ========================================================================== *)

(** [conv_mutrect] hands a nested [All3], [All2] or [Alli] premise back as the
    parametricity lifting [Scheme All] generates for it, and the goal needs the
    same structure over the RENAMED lists.  [PCUICAlgoConv]'s [All3_all_impl]
    and friends do not map, so these are their mapping versions. *)
Lemma All3_all_map {R : term -> term -> term -> Type}
  {PR : forall a b c, R a b c -> Type} {Q : term -> term -> term -> Type}
  {g : term -> term} {l l' l''} {a : All3 R l l' l''} :
  All3_all _ _ _ R PR l l' l'' a ->
  (forall x y z r, PR x y z r -> Q (g x) (g y) (g z)) ->
  All3 Q (map g l) (map g l') (map g l'').
Proof using Type. intros h H. induction h; cbn; constructor; eauto. Qed.

(** The same for the spine premise of [cd_Ind] and [cd_Construct].  Renaming
    commutes with the one substitution [cs_cons] performs, by
    [rename_subst10], and [conv_spine] never enters a binder, so the SAME [f]
    serves the whole spine. *)
Lemma conv_spine_all_rename {R Q : context -> term -> term -> term -> Type}
  {PR : forall Δ0 t u A, R Δ0 t u A -> Type}
  {PS : forall Δ0 t u, typing Σ Δ0 t u -> Type}
  {Γ Δ f T args args' T'} {h : conv_spine R (typing Σ) Γ T args args' T'} :
  conv_spine_all R PR (typing Σ) PS Γ T args args' T' h ->
  (forall t u A (r : R Γ t u A), PR Γ t u A r ->
     Q Δ (rename f t) (rename f u) (rename f A)) ->
  (forall t u, Σ ;;; Γ |- t : u -> Σ ;;; Δ |- rename f t : rename f u) ->
  conv_spine Q (typing Σ) Δ (rename f T)
    (map (rename f) args) (map (rename f) args') (rename f T').
Proof using Type.
  intros hall hR hS. induction hall as [T|na A B a a' args args' T s hs _ r pr c _ ih].
  - cbn. constructor.
  - cbn [map]. cbn [rename].
    refine (cs_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    + pose proof (X := hS _ _ hs). cbn [rename] in X. exact X.
    + exact (hR _ _ _ r pr).
    + rewrite <- rename_subst10. exact ih.
Qed.

(** Typing premises come to the four judgements bare, with no induction
    hypothesis attached, since [typing] is a PARAMETER of the four inductives.
    Typing/PCUICRenameTyp.v's [csc_rename] and [cbt_rename] want them paired
    with their renaming, which is exactly what [typing_rename_P] provides. *)
Definition ren_conj := Prop_local_conj (typing Σ) (@rename_typing_pred cf Σ).

Lemma to_ren_conj {Γ t T} : Σ ;;; Γ |- t : T -> ren_conj Γ t T.
Proof using wfΣ.
  intro ht. split; [exact ht|]. intros P Δ f hf. exact (typing_rename_P hf ht).
Qed.

Lemma wfl_to_ren_conj {Γ} :
  wf_local Σ Γ -> All_local_env (lift_typing1 ren_conj) Γ.
Proof using wfΣ.
  intro w. eapply All_local_env_impl; [exact w|].
  intros Γ' j hj. eapply lift_typing_impl; [exact hj|].
  intros t T ht. exact (to_ren_conj ht).
Qed.

Lemma csc_to_ren_conj {Γ ci p ps mdecl idecl indices predctx} :
  case_side_conditions (fun Σ' Γ' => All_local_env (lift_typing1 (typing Σ')) Γ')
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_side_conditions (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices predctx.
Proof using wfΣ.
  intros [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  econstructor; tea.
  - now apply wfl_to_ren_conj.
  - eapply ctx_inst_impl; [exact ind_inst|].
    intros t T ht. exact (to_ren_conj ht).
Qed.

Lemma cbt_to_ren_conj {Γ ci p ps mdecl idecl ptm brs} :
  case_branch_typing (fun Σ' Γ' => All_local_env (lift_typing1 (typing Σ')) Γ')
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  case_branch_typing (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl ptm brs.
Proof using wfΣ.
  intros [wfbrs Hbrs]. econstructor; [exact wfbrs|].
  eapply All2i_impl; [exact Hbrs|].
  intros i cdecl br (eqbctx & wfbrctx & hbod & hbty).
  split; [exact eqbctx|]. split; [now apply wfl_to_ren_conj|].
  split; [exact (to_ren_conj hbod)|exact (to_ren_conj hbty)].
Qed.

(** Renaming a whole context extension, from its well formedness alone. *)
Lemma wfl_rename {Γ Ξ Δ f} :
  wf_local Σ (Γ ,,, Ξ) -> ren_change Γ Δ f ->
  wf_local Σ (Δ ,,, rename_context f Ξ).
Proof using wfΣ.
  intros w h. exact (wfl_ren (wfl_to_ren_conj w) h.(rch_ren)).
Qed.

(** The type a [conv_ne_whnf] derivation infers is a type.  Read straight off
    [cnw_red], whose reduction sequence carries a typing derivation at its
    endpoint; this is what supplies the openness of the [tCase] parameters
    that [case_open_facts_typing] asks for. *)
Lemma conv_ne_whnf_type_typed {Γ pb t u B} :
  Σ ;;; Γ ⊢ t ~W[pb] u ▹ B -> ∑ s, Σ ;;; Γ |- B : tSort s.
Proof using Type.
  intro h. depelim h. eexists. exact (red_typed_target _ _ _ _ _ _ r).
Qed.

(* ========================================================================== *)
(** * The four judgements under a renaming                                    *)
(*                                                                            *)
(*  One mutual induction over [conv_mutrect].  Unlike substitution, the        *)
(*  neutral layers keep their own statement: a renaming does not disturb       *)
(*  neutrality.                                                                *)
(* ========================================================================== *)

Lemma conv_rename_all Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
     forall Δ f, ren_change Γ Δ f ->
       Σ ;;; Δ ⊢ rename f t ≤A[pb] rename f u : rename f A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A ->
     forall Δ f, ren_change Γ Δ f ->
       Σ ;;; Δ ⊢ rename f t ≤D[pb] rename f u : rename f A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A ->
     forall Δ f, ren_change Γ Δ f ->
       Σ ;;; Δ ⊢ rename f t ~N[pb] rename f u ▹ rename f A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A ->
     forall Δ f, ren_change Γ Δ f ->
       Σ ;;; Δ ⊢ rename f t ~W[pb] rename f u ▹ rename f A).
Proof using wfΣ.
  revert Γ pb.
  apply (conv_mutrect cf typing Σ
    (fun Γ pb t u A _ => forall Δ f, ren_change Γ Δ f ->
        Σ ;;; Δ ⊢ rename f t ≤A[pb] rename f u : rename f A)
    (fun Γ pb t u A _ => forall Δ f, ren_change Γ Δ f ->
        Σ ;;; Δ ⊢ rename f t ≤D[pb] rename f u : rename f A)
    (fun Γ pb t u A _ => forall Δ f, ren_change Γ Δ f ->
        Σ ;;; Δ ⊢ rename f t ~N[pb] rename f u ▹ rename f A)
    (fun Γ pb t u A _ => forall Δ f, ren_change Γ Δ f ->
        Σ ;;; Δ ⊢ rename f t ~W[pb] rename f u ▹ rename f A)).

  (* --- cc_red --------------------------------------------------------- *)
  - intros Γ pb t u A B t' u' s hA rA wB rt wt ru wu hd IH Δ f h.
    eapply cc_red.
    + exact (ty_ren h hA).
    + exact (red_typed_rename h rA).
    + exact (whnf_rename h wB).
    + exact (red_typed_rename h rt).
    + exact (whnf_rename h wt).
    + exact (red_typed_rename h ru).
    + exact (whnf_rename h wu).
    + exact (IH _ _ h).

  (* --- cd_ne ---------------------------------------------------------- *)
  - intros Γ pb t u A M ht hu hneA hnt hnu c IH Δ f h.
    eapply cd_ne;
      [exact (ty_ren h ht)|exact (ty_ren h hu)|exact (whne_rename h hneA)
      |exact (whne_rename h hnt)|exact (whne_rename h hnu)|exact (IH _ _ h)].

  (* --- cd_ne_type ----------------------------------------------------- *)
  - intros Γ pb t u s M ht hu hnt hnu c IH Δ f h.
    cbn [rename]. eapply cd_ne_type;
      [exact (ty_ren h ht)|exact (ty_ren h hu)
      |exact (whne_rename h hnt)|exact (whne_rename h hnu)|exact (IH _ _ h)].

  (* --- cd_ne_ind ------------------------------------------------------ *)
  - intros Γ pb t u i univ args M ht hu hnt hnu c IH Δ f h.
    rewrite rename_mkApps. cbn [rename]. eapply cd_ne_ind.
    + pose proof (X := ty_ren h ht). rewrite rename_mkApps in X. exact X.
    + pose proof (X := ty_ren h hu). rewrite rename_mkApps in X. exact X.
    + exact (whne_rename h hnt).
    + exact (whne_rename h hnu).
    + exact (IH _ _ h).

  (* --- cd_PI ---------------------------------------------------------- *)
  - intros Γ pb t u A ht hu hi Δ f h.
    eapply cd_PI;
      [exact (ty_ren h ht)|exact (ty_ren h hu)|exact (is_irrel_ren h hi)].

  (* --- cd_eta_fun ----------------------------------------------------- *)
  - intros Γ pb na t u A B hj ht hu wt wu c IH Δ f h.
    assert (hjr : lift_typing typing Σ Δ (j_vass na (rename f A)))
      by exact (lt_ren h hj).
    assert (wext : wf_local Σ (Δ ,, vass na (rename f A)))
      by (apply All_local_env_snoc; [exact (rch_wf h)|exact hjr]).
    cbn [rename]. eapply cd_eta_fun.
    + exact hjr.
    + pose proof (X := ty_ren h ht). cbn [rename] in X. exact X.
    + pose proof (X := ty_ren h hu). cbn [rename] in X. exact X.
    + exact (whnf_rename h wt).
    + exact (whnf_rename h wu).
    + pose proof (X := IH _ _ (ren_change_vass h wext)).
      cbn [rename] in X.
      rewrite !(rename_shiftnk f 1 0) in X.
      rewrite (rename_ext _ _ (shiftn0 f) t) (rename_ext _ _ (shiftn0 f) u) in X.
      replace (shiftn 1 f 0) with 0 in X by reflexivity.
      exact X.

  (* --- cd_eta_record -------------------------------------------------- *)
  - intros Γ pb t u p mdecl idecl cdecl pdecl univ args hd ind nargs hlen
      ht hu wt wu a IHa Δ f h.
    destruct hd as [hdc [hdn hdnp]].
    rewrite rename_mkApps. cbn [rename]. eapply cd_eta_record.
    + split; [exact hdc|split; [exact hdn|exact hdnp]].
    + cbn. rewrite length_map. exact hlen.
    + pose proof (X := ty_ren h ht). rewrite rename_mkApps in X. exact X.
    + pose proof (X := ty_ren h hu). rewrite rename_mkApps in X. exact X.
    + exact (whnf_rename h wt).
    + exact (whnf_rename h wu).
    + apply forall_nth_error_Alli. intros i pd hnth. cbn.
      pose proof (IH := Alli_all_impl IHa (fun i x r X => X)).
      pose proof (IHi := Alli_nth_error _ _ _ _ _ _ IH hnth).
      cbn in IHi. specialize (IHi Δ f h).
      assert (hdp : declared_projection Σ (mkProjection ind nargs i) mdecl idecl cdecl pd).
      { split; [exact hdc|split; [exact hnth|reflexivity]]. }
      assert (e : rename f (subst0 (t :: List.rev args) (proj_type pd)@[univ])
                = subst0 (rename f t :: List.rev (map (rename f) args))
                    (proj_type pd)@[univ]).
      { rewrite rename_subst0. cbn. rewrite map_rev. f_equal.
        rewrite rename_subst_instance. f_equal.
        rewrite rename_closedn;
          [rewrite List.length_rev hlen; exact (declared_projection_closed_type hdp)
          |reflexivity]. }
      rewrite -e. cbn [rename] in IHi. exact IHi.

  (* --- cd_Sort -------------------------------------------------------- *)
  - intros Γ pb s s' S wfΓ ws ws' wS cs cS Δ f h.
    cbn [rename]. eapply cd_Sort; try eassumption. exact (rch_wf h).

  (* --- cd_Prod -------------------------------------------------------- *)
  - intros Γ pb na na' a a' b b' s1 s2 S hna hj hj' wP wS cS ca IHa cb IHb Δ f h.
    assert (hjr : lift_typing typing Σ Δ (j_vass_s na (rename f a) s1))
      by exact (lt_ren h hj).
    assert (wext : wf_local Σ (Δ ,, vass na (rename f a)))
      by (apply All_local_env_snoc;
          [exact (rch_wf h)|exact (lift_sorting_forget_univ hjr)]).
    cbn [rename]. eapply cd_Prod.
    + exact hna.
    + exact hjr.
    + exact (lt_ren h hj').
    + exact wP.
    + exact wS.
    + exact cS.
    + pose proof (X := IHa _ _ h). cbn [rename] in X. exact X.
    + pose proof (X := IHb _ _ (ren_change_vass h wext)).
      cbn [rename] in X. exact X.

  (* --- cd_Ind.  The spine moves by [conv_spine_all_rename]; the declared
         arity it is read against is CLOSED, so renaming leaves it fixed. --- *)
  - intros Γ pb i u u' s S args args' mdecl idecl wfΓ hdecl hc hc' hu sp IHsp
      ws wS cS ht ht' Δ f h.
    assert (e : rename f (ind_type idecl)@[u] = (ind_type idecl)@[u]).
    { rewrite rename_subst_instance. f_equal. apply rename_closed.
      eapply declared_inductive_closed_type; eassumption. }
    rewrite !rename_mkApps. cbn [rename].
    eapply cd_Ind with (s := s) (S := S).
    + exact (rch_wf h).
    + exact hdecl.
    + exact hc.
    + exact hc'.
    + exact hu.
    + pose proof (X := conv_spine_all_rename (f := f) (Δ := Δ)
                         (Q := fun Δ0 t v A => Σ ;;; Δ0 ⊢ t ≤A[Conv] v : A) IHsp
                         (fun x y z r X => X _ _ h) (fun t u => ty_ren h)).
      cbn [rename] in X. now rewrite e in X.
    + exact ws.
    + exact wS.
    + exact cS.
    + pose proof (X := ty_ren h ht). rewrite rename_mkApps in X. exact X.
    + pose proof (X := ty_ren h ht'). rewrite rename_mkApps in X. exact X.

  (* --- cd_Construct --------------------------------------------------- *)
  - intros Γ pb i k u u' A T s args args' mdecl idecl cdecl wfΓ hdecl hc hc' hu
      sp IHsp hA hre IHre ht ht' Δ f h.
    assert (e : rename f (type_of_constructor mdecl cdecl (i, k) u)
                = type_of_constructor mdecl cdecl (i, k) u).
    { apply rename_closed.
      eapply declared_constructor_closed_type; eassumption. }
    rewrite !rename_mkApps. cbn [rename].
    eapply cd_Construct with (T := rename f T) (s := s).
    + exact (rch_wf h).
    + exact hdecl.
    + exact hc.
    + exact hc'.
    + exact hu.
    + pose proof (X := conv_spine_all_rename (f := f) (Δ := Δ)
                         (Q := fun Δ0 t v A0 => Σ ;;; Δ0 ⊢ t ≤A[Conv] v : A0) IHsp
                         (fun x y z r X => X _ _ h) (fun t u => ty_ren h)).
      now rewrite e in X.
    + pose proof (X := ty_ren h hA). cbn [rename] in X. exact X.
    + pose proof (X := IHre _ _ h). cbn [rename] in X. exact X.
    + pose proof (X := ty_ren h ht). rewrite rename_mkApps in X. exact X.
    + pose proof (X := ty_ren h ht'). rewrite rename_mkApps in X. exact X.

  (* --- cd_CoFix ------------------------------------------------------- *)
  (* The same transports as [cn_CoFix] below, plus the two premises that carry
     the re-indexing: the typing of the conclusion type and the comparison of
     [dtype decl] with it, both moved by their own induction hypothesis. *)
  - intros Γ pb mfix mfix' idx decl A s hnth wfΓ hg hg' hty hbod hty' hbod'
      wf wf' hcm IHcm hAs hre IHre Δ f h.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hcm)).
    assert (wfx : wf_local Σ (Γ ,,, fix_context mfix)).
    { pose proof (hdd := nth_error_all hnth hbod).
      unfold on_def_body in hdd. destruct hdd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix')).
    { destruct (All2_nth_error_Some _ _ hcm hnth) as (d' & hnth' & _).
      pose proof (hdd := nth_error_all hnth' hbod').
      unfold on_def_body in hdd. destruct hdd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    pose proof (hren := ren_change_app h (wfl_rename wfx h)).
    pose proof (hren' := ren_change_app h (wfl_rename wfx' h)).
    rewrite fix_context_length in hren.
    rewrite fix_context_length in hren'.
    cbn [rename].
    eapply cd_CoFix.
    + rewrite nth_error_map hnth //.
    + exact (rch_wf h).
    + eapply cofix_guard_rename; [exact h.(rch_ren).2|exact hg].
    + eapply cofix_guard_rename; [exact h.(rch_ren).2|exact hg'].
    + apply All_map. eapply All_impl; [exact hty|].
      intros d hd. unfold on_def_type in *. exact (lt_ren h hd).
    + apply All_map. eapply All_impl; [exact hbod|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_ren _ Hx).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
          f_equal. exact (rename_ext _ _ (shiftn0 f) _). }
      rewrite rename_fix_context. exact hren.
    + apply All_map. eapply All_impl; [exact hty'|].
      intros d hd. unfold on_def_type in *. exact (lt_ren h hd).
    + apply All_map. eapply All_impl; [exact hbod'|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_ren _ Hx).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix'|) rename_shiftnk.
          f_equal. exact (rename_ext _ _ (shiftn0 f) _). }
      rewrite rename_fix_context. exact hren'.
    + now eapply rename_wf_cofixpoint.
    + now eapply rename_wf_cofixpoint.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All2_all_impl; [exact IHcm|].
      cbn. intros d d' r X. destruct X as [sx _ praw plift].
      destruct plift as [hdty IHdty hrest IHrest].
      destruct IHrest as [hdbod IHdbod hr _].
      exists sx. split.
      * pose proof (Y := IHdty _ _ h). cbn [rename] in Y. exact Y.
      * split; [|exact hr].
        pose proof (Y := IHdbod _ _ hren).
        rewrite fix_context_length in Y.
        rewrite rename_fix_context hlen.
        relativize (lift0 _ _); [exact Y|].
        len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
        f_equal. exact (rename_ext _ _ (shiftn0 f) _).
    + pose proof (X := ty_ren h hAs). cbn [rename] in X. exact X.
    + pose proof (Y := IHre _ _ h). cbn [rename] in Y. exact Y.

  (* --- cn_Rel --------------------------------------------------------- *)
  - intros Γ pb n A ht Δ f h. cbn [rename]. eapply cn_Rel.
    pose proof (X := ty_ren h ht). cbn [rename] in X. exact X.

  (* --- cn_Const ------------------------------------------------------- *)
  - intros Γ pb c decl u u' wfΓ hdecl hcu hcu' hcmp Δ f h.
    assert (e : rename f (cst_type decl)@[u] = (cst_type decl)@[u]).
    { rewrite rename_subst_instance. f_equal. apply rename_closed.
      eapply declared_constant_closed_type; eassumption. }
    rewrite e. cbn [rename]. eapply cn_Const; tea. exact (rch_wf h).

  (* --- cn_App --------------------------------------------------------- *)
  - intros Γ pb t t' a a' na A B s hprod ht IHt ha IHa hne hne' Δ f h.
    rewrite rename_subst10. cbn [rename]. eapply cn_App.
    + pose proof (X := ty_ren h hprod). cbn [rename] in X. exact X.
    + pose proof (X := IHt _ _ h). cbn [rename] in X. exact X.
    + exact (IHa _ _ h).
    + pose proof (X := whne_rename h hne). cbn [rename] in X. exact X.
    + pose proof (X := whne_rename h hne'). cbn [rename] in X. exact X.

  (* --- cn_Case -------------------------------------------------------- *)
  - intros Γ pb ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm'
      hdecl hret hside hbrty hret' hside' hbrty' hp IHp hc IHc hc2 IHc2
      hbrs IHbrs Δ f h.
    unfold ptm, ptm', predctx, predctx' in *.
    clear ptm ptm' predctx predctx'.
    (* the fields of the two records that are used more than once *)
    assert (wpctx : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p))
      by (destruct hside as [_ _ _ w _ _ _ _ _]; exact w).
    assert (wpctx' : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p'))
      by (destruct hside' as [_ _ _ w _ _ _ _ _]; exact w).
    assert (wfp : wf_predicate mdecl idecl p)
      by (destruct hside as [_ w _ _ _ _ _ _ _]; exact w).
    assert (wfp' : wf_predicate mdecl idecl p')
      by (destruct hside' as [_ w _ _ _ _ _ _ _]; exact w).
    assert (cvp : eq_context_upto_names p.(pcontext)
                    (ind_predicate_context ci.(ci_ind) mdecl idecl))
      by (destruct hside as [_ _ _ _ w _ _ _ _]; exact w).
    assert (wfΓ : wf_local Σ Γ)
      by (now apply All_local_env_app_inv in wpctx as [w _]).
    assert (hclΓ : is_closed_context Γ)
      by exact (wf_local_closed_context (Σ := Σ) wfΓ).
    (* openness of the parameters, read off the type the scrutinee's
       comparison infers *)
    assert (hpars : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pparams)).
    { destruct (conv_ne_whnf_type_typed hc) as [s hs].
      pose proof (ho := subject_is_open_term hs).
      rewrite on_free_vars_mkApps /= forallb_app in ho.
      now move/andP: ho => [] ho _. }
    destruct (case_open_facts_typing hclΓ hdecl hret hside hbrty hpars)
      as [hpctx hpreturn hbrsf hptm].
    assert (hpctxof : on_free_vars_ctx (closedP #|p.(pparams)| xpredT) p.(pcontext))
      by (now rewrite test_context_k_closed_on_free_vars_ctx in hpctx).
    assert (epctx : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
      by exact (rename_case_predicate_context (Σ := Σ) hdecl wfp).
    assert (epctx' : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p')
                   = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p'))
      by exact (rename_case_predicate_context (Σ := Σ) hdecl wfp').
    assert (hpeq : case_predicate_context ci.(ci_ind) mdecl idecl p
                 = inst_case_predicate_context p)
      by exact (case_predicate_context_eq cvp).
    (* the two renamed predicate contexts, as [ren_change]s *)
    pose proof (hrenp := ren_change_app h (wfl_rename wpctx h)).
    pose proof (hrenp' := ren_change_app h (wfl_rename wpctx' h)).
    (* The branch premise, proved BEFORE [eapply cn_Case] and with its list of
       branch types written out.  Left as a goal it would be stated at an
       evar, and the induction below cannot generalise the branch list under
       one: the evar would be forced to the UNRENAMED types. *)
    assert (Allbr : All (fun br =>
              (wf_local Σ (Γ ,,, inst_case_branch_context p br)
               × on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext))%type)
              brs).
    { eapply All_prod.
      - destruct hbrty as [_ Hbrs].
        eapply All2i_All_right; [exact Hbrs|].
        intros i cdecl br (eqbctx & wfbrctx & _ & _).
        rewrite case_branch_type_fst in wfbrctx.
        rewrite -(case_branch_context_eq (p := p) eqbctx). exact wfbrctx.
      - eapply All_impl; [exact hbrsf|].
        intros br hb. move/andP: hb => [] h1 _.
        now rewrite test_context_k_closed_on_free_vars_ctx in h1. }
    assert (Hbr : cumul_branches (fun Γ' t u A => Σ ;;; Γ' ⊢ t ≤A[Conv] u : A) Δ
                    (rename_predicate f p)
                    (map (rename_branch f) brs) (map (rename_branch f) brs')
                    (map2 (fun br ty => rename (shiftn #|br.(bcontext)| f) ty)
                          brs typs)).
    { unfold cumul_branches, cumul_branch in *.
      (* everything else that mentions [brs] has to go, or [induction] reverts
         it and the induction hypothesis acquires premises for it *)
      clear hbrty hbrty' hbrsf.
      revert Allbr.
      induction IHbrs as [|br br' ty l l' l'' rr prr aa rec ih];
        intro Allbr; [constructor|].
      depelim Allbr.
      destruct prr as [eqb _ hbod IHbod].
      cbn. constructor.
      - match goal with
          H : (wf_local Σ (Γ ,,, inst_case_branch_context p br) × _)%type |- _ =>
          destruct H as [wfb hofb] end.
        split; [exact eqb|].
        assert (hlb : #|br.(bcontext)| = #|br'.(bcontext)|)
          by exact (All2_length eqb).
        pose proof (X := IHbod _ _ (ren_change_app h (wfl_rename wfb h))).
        rewrite inst_case_branch_context_length in X.
        assert (Y : Σ ;;; Δ ,,, rename_context f (inst_case_branch_context p br)
                      ⊢ rename (shiftn #|br.(bcontext)| f) br.(bbody)
                      ≤A[Conv] rename (shiftn #|br'.(bcontext)| f) br'.(bbody)
                      : rename (shiftn #|br.(bcontext)| f) ty)
          by (rewrite -hlb; exact X).
        rewrite (inst_case_branch_context_rename f p br hofb). exact Y.
      - apply ih. assumption. }
    (* the goal, brought into the shape [cn_Case] concludes at *)
    cbn [rename]. rewrite rename_mkApps map_app /=.
    rewrite rename_it_mkLambda_or_LetIn.
    relativize #|case_predicate_context ci.(ci_ind) mdecl idecl p|.
    2: rewrite (case_predicate_context_length (ci := ci) wfp) //.
    rewrite epctx.
    eapply cn_Case.
    + exact hdecl.
    + rewrite -epctx.
      pose proof (X := ty_ren hrenp hret).
      rewrite (case_predicate_context_length (ci := ci) wfp) in X. exact X.
    + exact (csc_rename hdecl (csc_to_ren_conj hside) h.(rch_ren)).
    + exact (cbt_rename hdecl wfp (cbt_to_ren_conj hbrty) h.(rch_ren)).
    + rewrite -epctx'.
      pose proof (X := ty_ren hrenp' hret').
      rewrite (case_predicate_context_length (ci := ci) wfp') in X. exact X.
    + exact (csc_rename hdecl (csc_to_ren_conj hside') h.(rch_ren)).
    + exact (cbt_rename hdecl wfp' (cbt_to_ren_conj hbrty') h.(rch_ren)).
    + (* cumul_predicate *)
      destruct IHp as [hpars3 IHpars3 hrest IHrest].
      destruct IHrest as [huniv _ hrest2 IHrest2].
      destruct IHrest2 as [hpctxeq _ hret2 IHret2].
      assert (hlenp : #|p.(pcontext)| = #|p'.(pcontext)|)
        by exact (All2_length hpctxeq).
      refine (_, (huniv, (hpctxeq, _))).
      * exact (All3_all_map (g := rename f) IHpars3 (fun x y z r X => X _ _ h)).
      * assert (wicp : wf_local Σ (Γ ,,, inst_case_predicate_context p))
          by (rewrite -hpeq; exact wpctx).
        pose proof (X := IHret2 _ _ (ren_change_app h (wfl_rename wicp h))).
        rewrite inst_case_predicate_context_length in X.
        cbn [rename] in X.
        (* the two predicates' contexts have the same length, which is what
           lets the right-hand return type be renamed by its own shift *)
        assert (Y : Σ ;;; Δ ,,, rename_context f (inst_case_predicate_context p)
                      ⊢ rename (shiftn #|p.(pcontext)| f) p.(preturn)
                      ≤A[Conv] rename (shiftn #|p'.(pcontext)| f) p'.(preturn)
                      : tSort ps)
          by (rewrite -hlenp; exact X).
        rewrite (inst_case_predicate_context_rename f p hpctxof). exact Y.
    + pose proof (X := IHc _ _ h).
      rewrite rename_mkApps map_app in X. cbn [rename] in X. exact X.
    + (* the scrutinee mirror premise, renamed the same way *)
      pose proof (X := IHc2 _ _ h).
      rewrite rename_mkApps map_app in X. cbn [rename] in X. exact X.
    + exact Hbr.

  (* --- cn_Proj -------------------------------------------------------- *)
  - intros Γ pb pr c c' u mdecl idecl cdecl pdecl args hdecl hlen hcc IHc Δ f h.
    assert (e : rename f (subst0 (c :: List.rev args) (proj_type pdecl)@[u])
              = subst0 (rename f c :: List.rev (map (rename f) args))
                  (proj_type pdecl)@[u]).
    { rewrite rename_subst0. cbn. rewrite map_rev. f_equal.
      rewrite rename_subst_instance. f_equal.
      rewrite rename_closedn;
        [rewrite List.length_rev hlen; exact (declared_projection_closed_type hdecl)
        |reflexivity]. }
    rewrite e. cbn [rename]. eapply cn_Proj.
    + exact hdecl.
    + rewrite length_map. exact hlen.
    + pose proof (X := IHc _ _ h). rewrite rename_mkApps in X.
      cbn [rename] in X. exact X.

  (* --- cn_Fix --------------------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' wf wf'
      hcm IHcm Δ f h.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hcm)).
    assert (wfx : wf_local Σ (Γ ,,, fix_context mfix)).
    { pose proof (hdd := nth_error_all hnth hbod).
      unfold on_def_body in hdd. destruct hdd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix')).
    { destruct (All2_nth_error_Some _ _ hcm hnth) as (d' & hnth' & _).
      pose proof (hdd := nth_error_all hnth' hbod').
      unfold on_def_body in hdd. destruct hdd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    pose proof (hren := ren_change_app h (wfl_rename wfx h)).
    pose proof (hren' := ren_change_app h (wfl_rename wfx' h)).
    rewrite fix_context_length in hren.
    rewrite fix_context_length in hren'.
    cbn [rename].
    change (rename f (dtype decl))
      with (dtype (map_def (rename f) (rename (shiftn #|mfix| f)) decl)).
    eapply cn_Fix.
    + rewrite nth_error_map hnth //.
    + exact (rch_wf h).
    + eapply fix_guard_rename; [exact h.(rch_ren).2|exact hg].
    + eapply fix_guard_rename; [exact h.(rch_ren).2|exact hg'].
    + apply All_map. eapply All_impl; [exact hty|].
      intros d hd. unfold on_def_type in *. exact (lt_ren h hd).
    + apply All_map. eapply All_impl; [exact hbod|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_ren _ Hx).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
          f_equal. exact (rename_ext _ _ (shiftn0 f) _). }
      rewrite rename_fix_context. exact hren.
    + apply All_map. eapply All_impl; [exact hty'|].
      intros d hd. unfold on_def_type in *. exact (lt_ren h hd).
    + apply All_map. eapply All_impl; [exact hbod'|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_ren _ Hx).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix'|) rename_shiftnk.
          f_equal. exact (rename_ext _ _ (shiftn0 f) _). }
      rewrite rename_fix_context. exact hren'.
    + now eapply rename_wf_fixpoint.
    + now eapply rename_wf_fixpoint.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All2_all_impl; [exact IHcm|].
      cbn. intros d d' r X. destruct X as [sx _ praw plift].
      destruct plift as [hdty IHdty hrest IHrest].
      destruct IHrest as [hdbod IHdbod hr _].
      exists sx. split.
      * pose proof (Y := IHdty _ _ h). cbn [rename] in Y. exact Y.
      * split; [|exact hr].
        pose proof (Y := IHdbod _ _ hren).
        rewrite fix_context_length in Y.
        (* the two mfixpoints have the same length, so the right-hand body is
           renamed by the same shift as the left-hand one *)
        rewrite rename_fix_context hlen.
        relativize (lift0 _ _); [exact Y|].
        len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
        f_equal. exact (rename_ext _ _ (shiftn0 f) _).

  (* --- cn_CoFix ------------------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' wf wf'
      hcm IHcm Δ f h.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hcm)).
    assert (wfx : wf_local Σ (Γ ,,, fix_context mfix)).
    { pose proof (hdd := nth_error_all hnth hbod).
      unfold on_def_body in hdd. destruct hdd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix')).
    { destruct (All2_nth_error_Some _ _ hcm hnth) as (d' & hnth' & _).
      pose proof (hdd := nth_error_all hnth' hbod').
      unfold on_def_body in hdd. destruct hdd as [_ (sx & hs & _)].
      exact (typing_wf_local hs). }
    pose proof (hren := ren_change_app h (wfl_rename wfx h)).
    pose proof (hren' := ren_change_app h (wfl_rename wfx' h)).
    rewrite fix_context_length in hren.
    rewrite fix_context_length in hren'.
    cbn [rename].
    change (rename f (dtype decl))
      with (dtype (map_def (rename f) (rename (shiftn #|mfix| f)) decl)).
    eapply cn_CoFix.
    + rewrite nth_error_map hnth //.
    + exact (rch_wf h).
    + eapply cofix_guard_rename; [exact h.(rch_ren).2|exact hg].
    + eapply cofix_guard_rename; [exact h.(rch_ren).2|exact hg'].
    + apply All_map. eapply All_impl; [exact hty|].
      intros d hd. unfold on_def_type in *. exact (lt_ren h hd).
    + apply All_map. eapply All_impl; [exact hbod|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_ren _ Hx).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
          f_equal. exact (rename_ext _ _ (shiftn0 f) _). }
      rewrite rename_fix_context. exact hren.
    + apply All_map. eapply All_impl; [exact hty'|].
      intros d hd. unfold on_def_type in *. exact (lt_ren h hd).
    + apply All_map. eapply All_impl; [exact hbod'|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_ren _ Hx).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix'|) rename_shiftnk.
          f_equal. exact (rename_ext _ _ (shiftn0 f) _). }
      rewrite rename_fix_context. exact hren'.
    + now eapply rename_wf_cofixpoint.
    + now eapply rename_wf_cofixpoint.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All2_all_impl; [exact IHcm|].
      cbn. intros d d' r X. destruct X as [sx _ praw plift].
      destruct plift as [hdty IHdty hrest IHrest].
      destruct IHrest as [hdbod IHdbod hr _].
      exists sx. split.
      * pose proof (Y := IHdty _ _ h). cbn [rename] in Y. exact Y.
      * split; [|exact hr].
        pose proof (Y := IHdbod _ _ hren).
        rewrite fix_context_length in Y.
        (* the two mfixpoints have the same length, so the right-hand body is
           renamed by the same shift as the left-hand one *)
        rewrite rename_fix_context hlen.
        relativize (lift0 _ _); [exact Y|].
        len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
        f_equal. exact (rename_ext _ _ (shiftn0 f) _).

  (* --- cnw_red -------------------------------------------------------- *)
  - intros Γ pb t u A B s c IH hA rA wB Δ f h.
    eapply cnw_red.
    + exact (IH _ _ h).
    + exact (ty_ren h hA).
    + exact (red_typed_rename h rA).
    + exact (whnf_rename h wB).
  Unshelve. all: exact wfΣ.
Qed.

End AlgoRename.

(* ========================================================================== *)
(** * Weakening                                                               *)
(*                                                                            *)
(*  A corollary of the renaming lemma and of the single syntactic fact         *)
(*  [weakening_renaming_P], exactly as Typing/PCUICWeakeningTyp.v derives      *)
(*  [weakening_typing] from [typing_rename_P].                                 *)
(* ========================================================================== *)

Section Weakening.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** [renaming] carries [wf_local] of its TARGET, so weakening a derivation
    living in [Γ ,,, Δ] needs [wf_local Σ (Γ ,,, Δ)], which the statement does
    not assume.  It does not have to: every rule of the four judgements carries
    something in the context of its conclusion that already implies it, which
    is the observation Typing/PCUICWeakeningTyp.v's [cumulSpec0_wf_local]
    makes for the declarative relation. *)
Lemma conv_wf_local_all Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A -> wf_local Σ Γ) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A -> wf_local Σ Γ) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A -> wf_local Σ Γ) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A -> wf_local Σ Γ).
Proof using Type.
  revert Γ pb.
  apply (conv_mutrect cf typing Σ
    (fun Γ pb t u A _ => wf_local Σ Γ)
    (fun Γ pb t u A _ => wf_local Σ Γ)
    (fun Γ pb t u A _ => wf_local Σ Γ)
    (fun Γ pb t u A _ => wf_local Σ Γ)).
  all: intros;
    first [ assumption
          | now eapply typing_wf_local; eassumption
          | now eapply lift_typing_wf_local; eassumption ].
Qed.

Lemma conv_check_wf_local {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> wf_local Σ Γ.
Proof using Type. exact ((conv_wf_local_all Γ pb).1 t u A). Qed.

Lemma conv_whnf_wf_local {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤D[pb] u : A -> wf_local Σ Γ.
Proof using Type. exact ((conv_wf_local_all Γ pb).2.1 t u A). Qed.

Lemma conv_ne_wf_local {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ~N[pb] u ▹ A -> wf_local Σ Γ.
Proof using Type. exact ((conv_wf_local_all Γ pb).2.2.1 t u A). Qed.

Lemma conv_ne_whnf_wf_local {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ~W[pb] u ▹ A -> wf_local Σ Γ.
Proof using Type. exact ((conv_wf_local_all Γ pb).2.2.2 t u A). Qed.

(** The weakening renaming preserves the body structure: it inserts a block of
    declarations and lifts the ones above it, so nothing gains or loses a
    body.  [lift_context] is a [rename_context], which is what makes the inner
    part immediate. *)
Lemma ren_bodies_eq_weakening {Γ Γ' Δ} :
  ren_bodies_eq (Γ ,,, Δ) (Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Δ)
    (lift_renaming #|Γ'| #|Δ|).
Proof using Type.
  intro i. unfold lift_renaming.
  assert (hl : #|lift_context #|Γ'| 0 Δ| = #|Δ|) by apply lift_context_length.
  destruct (Nat.leb_spec #|Δ| i) as [hi|hi].
  - (* above the inner block: the index moves up by [#|Γ'|] *)
    unfold body_shape.
    rewrite nth_error_app_ge; [lia|].
    rewrite hl.
    rewrite nth_error_app_ge; [lia|].
    rewrite nth_error_app_ge; [exact hi|].
    now replace (#|Γ'| + i - #|Δ| - #|Γ'|) with (i - #|Δ|) by lia.
  - (* inside the inner block, which is only lifted *)
    unfold body_shape.
    rewrite nth_error_app_lt; [lia|].
    rewrite nth_error_app_lt; [exact hi|].
    rewrite -rename_context_lift_context.
    exact (body_shape_rename_context (f := lift_renaming #|Γ'| 0) (Ξ := Δ) (i := i)).
Qed.

Lemma weakening_ren_change {Γ Γ' Δ} :
  wf_local Σ (Γ ,,, Δ) ->
  wf_local Σ (Γ ,,, Γ') ->
  ren_change (Σ := Σ) (Γ ,,, Δ) (Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Δ)
    (lift_renaming #|Γ'| #|Δ|).
Proof using wfΣ.
  intros w wext. split; [|exact ren_bodies_eq_weakening].
  split.
  - eapply weakening_wf_local; [exact w|exact wext].
  - apply weakening_renaming_P.
Qed.

(** ** Weakening, at the four judgements *)

Lemma weakening_conv_check {Γ Γ' Δ pb M N A} :
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ,,, Δ ⊢ M ≤A[pb] N : A ->
  Σ ;;; Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Δ
    ⊢ lift #|Γ'| #|Δ| M ≤A[pb] lift #|Γ'| #|Δ| N : lift #|Γ'| #|Δ| A.
Proof using wfΣ.
  intros wext h. rewrite !lift_rename.
  exact ((conv_rename_all _ _).1 _ _ _ h _ _
           (weakening_ren_change (conv_check_wf_local h) wext)).
Qed.

Lemma weakening_conv_whnf {Γ Γ' Δ pb M N A} :
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ,,, Δ ⊢ M ≤D[pb] N : A ->
  Σ ;;; Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Δ
    ⊢ lift #|Γ'| #|Δ| M ≤D[pb] lift #|Γ'| #|Δ| N : lift #|Γ'| #|Δ| A.
Proof using wfΣ.
  intros wext h. rewrite !lift_rename.
  exact ((conv_rename_all _ _).2.1 _ _ _ h _ _
           (weakening_ren_change (conv_whnf_wf_local h) wext)).
Qed.

Lemma weakening_conv_ne {Γ Γ' Δ pb M N A} :
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ,,, Δ ⊢ M ~N[pb] N ▹ A ->
  Σ ;;; Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Δ
    ⊢ lift #|Γ'| #|Δ| M ~N[pb] lift #|Γ'| #|Δ| N ▹ lift #|Γ'| #|Δ| A.
Proof using wfΣ.
  intros wext h. rewrite !lift_rename.
  exact ((conv_rename_all _ _).2.2.1 _ _ _ h _ _
           (weakening_ren_change (conv_ne_wf_local h) wext)).
Qed.

Lemma weakening_conv_ne_whnf {Γ Γ' Δ pb M N A} :
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ,,, Δ ⊢ M ~W[pb] N ▹ A ->
  Σ ;;; Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Δ
    ⊢ lift #|Γ'| #|Δ| M ~W[pb] lift #|Γ'| #|Δ| N ▹ lift #|Γ'| #|Δ| A.
Proof using wfΣ.
  intros wext h. rewrite !lift_rename.
  exact ((conv_rename_all _ _).2.2.2 _ _ _ h _ _
           (weakening_ren_change (conv_ne_whnf_wf_local h) wext)).
Qed.

(** ** The [lift0] corollaries

    The form the clients meet: [cumul_mfixpoint] compares the bodies at
    [lift0 #|fix_context mfix| d.(dtype)], so moving a comparison of the two
    [dtype]s into the fixpoint context is exactly this. *)

Corollary weakening_conv_check_0 {Γ Γ' pb M N A} :
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ⊢ M ≤A[pb] N : A ->
  Σ ;;; Γ ,,, Γ' ⊢ lift0 #|Γ'| M ≤A[pb] lift0 #|Γ'| N : lift0 #|Γ'| A.
Proof using wfΣ.
  intros wext h. exact (weakening_conv_check (Δ := []) wext h).
Qed.

Corollary weakening_conv_whnf_0 {Γ Γ' pb M N A} :
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ⊢ M ≤D[pb] N : A ->
  Σ ;;; Γ ,,, Γ' ⊢ lift0 #|Γ'| M ≤D[pb] lift0 #|Γ'| N : lift0 #|Γ'| A.
Proof using wfΣ.
  intros wext h. exact (weakening_conv_whnf (Δ := []) wext h).
Qed.

Corollary weakening_conv_ne_0 {Γ Γ' pb M N A} :
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ⊢ M ~N[pb] N ▹ A ->
  Σ ;;; Γ ,,, Γ' ⊢ lift0 #|Γ'| M ~N[pb] lift0 #|Γ'| N ▹ lift0 #|Γ'| A.
Proof using wfΣ.
  intros wext h. exact (weakening_conv_ne (Δ := []) wext h).
Qed.

Corollary weakening_conv_ne_whnf_0 {Γ Γ' pb M N A} :
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ⊢ M ~W[pb] N ▹ A ->
  Σ ;;; Γ ,,, Γ' ⊢ lift0 #|Γ'| M ~W[pb] lift0 #|Γ'| N ▹ lift0 #|Γ'| A.
Proof using wfΣ.
  intros wext h. exact (weakening_conv_ne_whnf (Δ := []) wext h).
Qed.

End Weakening.
