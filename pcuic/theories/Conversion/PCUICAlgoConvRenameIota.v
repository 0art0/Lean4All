(* Distributed under the terms of the MIT license. *)
(** * The [wh_iota_irrel] case of [whred1_rename]

    Conversion/PCUICAlgoConvRename.v proves every case of [whred1_rename] but
    one, the [wh_iota_irrel] step, whose reduct is the projection list
    [make_projections] builds.  This file proves that case, from the rule's own
    premises and from four SHAPE equations relating the predicate and the
    branch to the inductive declaration.

    ** Why the shape equations are separate

    Typing/PCUICRenameTyp.v already pushes a renaming through the very same
    reduct, in [cumul_iota_irrel_rename], and it is allowed to read
    [wf_predicate] and [wf_branch] off the [type_Case] side conditions the
    [cumul_iota_irrel] rule carries.  [wh_iota_irrel] carries
    [PCUICReduction.red_iota_irrel]'s premises only: a [declared_inductive], a
    typing of the constructor spine, an [is_irrelevant], two [nth_error]s, a
    [wf_local] and a conversion.  None of them pins the predicate's parameter
    list to [ind_npars], its context to the indices, or the branch context to
    the constructor arguments, and a well typed instance where they are NOT
    pinned does exist: over an inductive in [SProp] with no parameter, no
    index and one nullary constructor, a predicate with an EMPTY [pcontext]
    satisfies all seven premises while [wf_predicate] fails, since
    [wf_predicate] asks for one binder per index plus one for the scrutinee.
    So "the shape equations follow from the rule's premises" is refutable and
    is not what is assumed anywhere; what Conversion/PCUICAlgoConvRename.v
    keeps instead is the complementary CASE of the very statement it wants,
    which is a sub-statement of it and hence neither false nor vacuous.

    ** What is proved here

    Only the lengths of the predicate and of the branch are used, never the
    binder annotations [wf_predicate] and [wf_branch] also constrain, so the
    two commutation lemmas of Typing/PCUICRenameTyp.v are restated over the
    lengths alone ([rename_case_predicate_context_len],
    [rename_case_branch_type_len]); the original lemmas are untouched and
    still say what they said. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars PCUICInduction
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICGuardCondition
     PCUICSigmaCalculus PCUICClosed PCUICClosedTyp PCUICOnFreeVarsConv
     PCUICRenameDef PCUICRenameConv PCUICInstDef PCUICWeakeningConv
     PCUICRenameTyp PCUICWeakeningTyp PCUICContextConversionTyp
     PCUICGlobalEnv PCUICNormalLegacy.

From Equations Require Import Equations.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * The two [tCase] commutation lemmas over lengths alone                   *)
(* ========================================================================== *)

(** [case_predicate_context_length] over the length alone. *)
Lemma case_predicate_context_length_len {ci mdecl idecl p} :
  #|p.(pcontext)| = S #|ind_indices idecl| ->
  #|case_predicate_context (ci_ind ci) mdecl idecl p| = #|p.(pcontext)|.
Proof.
  intros hl.
  unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  rewrite map2_length /= //.
  2:len => //.
  len.
Qed.

Lemma rename_case_predicate_context_len {cf} {Σ : global_env_ext} {wfΣ : wf Σ}
  {ind mdecl idecl f p} :
  declared_inductive Σ ind mdecl idecl ->
  #|p.(pparams)| = ind_npars mdecl ->
  #|p.(pcontext)| = S #|ind_indices idecl| ->
  rename_context f (case_predicate_context ind mdecl idecl p) =
  case_predicate_context ind mdecl idecl (rename_predicate f p).
Proof.
  intros decli hpars hpctx.
  unfold case_predicate_context. simpl.
  unfold id. unfold case_predicate_context_gen.
  rewrite rename_context_set_binder_name.
  - len.
  - f_equal. rewrite /pre_case_predicate_context_gen.
    rewrite rename_inst_case_context.
    rewrite hpars (declared_minductive_ind_npars decli).
    now rewrite (rename_ind_predicate_context decli).
Qed.

Lemma rename_case_branch_type_len {cf} {Σ : global_env_ext} {wfΣ : wf Σ}
  f (ci : case_info) mdecl idecl p br i cdecl :
  declared_inductive Σ ci mdecl idecl ->
  #|p.(pparams)| = ind_npars mdecl ->
  #|p.(pcontext)| = S #|ind_indices idecl| ->
  #|br.(bcontext)| = #|cstr_args cdecl| ->
  let ptm := it_mkLambda_or_LetIn (case_predicate_context ci mdecl idecl p) (preturn p) in
  let p' := rename_predicate f p in
  let ptm' := it_mkLambda_or_LetIn (case_predicate_context ci mdecl idecl p') (preturn p') in
  case_branch_type ci mdecl idecl
     (rename_predicate f p)
     (map_branch_shift rename shiftn f br)
     ptm' i (rename_constructor_body mdecl f cdecl) =
  map_pair (rename_context f) (rename (shiftn #|bcontext br| f))
  (case_branch_type ci mdecl idecl p br ptm i cdecl).
Proof.
  intros decli hpars hpctx hbctx ptm p' ptm'.
  rewrite /case_branch_type /case_branch_type_gen /map_pair /=.
  rewrite rename_case_branch_context_gen //.
  { eapply (declared_inductive_closed_params decli). }
  { len. }
  { rewrite -(declared_minductive_ind_npars decli). exact hpars. }
  f_equal.
  rewrite rename_mkApps map_app map_map_compose.
  rewrite hbctx.
  f_equal.
  * rewrite /ptm' /ptm !lift_it_mkLambda_or_LetIn !rename_it_mkLambda_or_LetIn.
    rewrite !lift_rename. f_equal.
    ++ rewrite /p'. len.
      epose proof (rename_context_lift f #|cstr_args cdecl| 0).
        rewrite Nat.add_0_r in H.
        rewrite H. len.
        rewrite shiftn0 //. f_equal.
        rewrite (rename_case_predicate_context_len (Σ := Σ) decli hpars hpctx) //.
    ++ rewrite /p'. rewrite Nat.add_0_r. simpl. len.
      rewrite map2_length //. 1:{ len. }
      rewrite - !lift_rename; len. rewrite (case_predicate_context_length_len (ci := ci) hpctx) // shiftn_add.
      now rewrite -rename_shiftnk Nat.add_comm.
  * rewrite /= rename_mkApps /=. f_equal.
    ++ rewrite !map_map_compose /id. apply map_ext => t.
      rewrite /expand_lets /expand_lets_k.
      rewrite -rename_subst_instance. len.
      rewrite -shiftn_add -shiftn_add.
      rewrite rename_subst map_rev. f_equal.
      rewrite List.length_rev rename_subst.
      rewrite hpars.
      rewrite (declared_minductive_ind_npars decli).
      rewrite -{2}(context_assumptions_subst_instance (puinst p) (ind_params mdecl)).
      rewrite rename_closed_extended_subst.
      { rewrite closedn_subst_instance_context.
        apply (declared_inductive_closed_params decli). }
      f_equal. len. rewrite !shiftn_add.
      rewrite (Nat.add_comm _ (context_assumptions _)) rename_shiftnk.
      f_equal. rewrite Nat.add_comm rename_subst.
      rewrite rename_inds. f_equal.
      rewrite shiftn_add. now len.
    ++ unfold id. f_equal. f_equal.
       rewrite map_app map_map_compose.
       rewrite map_map_compose.
       setoid_rewrite rename_shiftn. len. f_equal.
       rewrite rename_to_extended_list.
       now rewrite /to_extended_list /to_extended_list_k reln_fold.
Qed.

(* ========================================================================== *)
(** * The shape equations                                                     *)
(* ========================================================================== *)

(** What [type_Case] would give as [wf_predicate] and as the branch's
    [eq_context_upto_names], reduced to the four numbers the renaming actually
    reads.  Everything below is proved from this and from the rule's own
    premises; nothing uses a binder annotation. *)
Definition case_shape (ind : inductive) mdecl idecl cdecl
  (p : predicate term) (br : branch term) : Prop :=
  #|p.(pparams)| = ind_npars mdecl /\
  #|p.(pcontext)| = S #|ind_indices idecl| /\
  #|br.(bcontext)| = #|cstr_args cdecl| /\
  context_assumptions br.(bcontext)
    = context_assumptions (cstr_branch_context ind mdecl cdecl).

Lemma case_shape_dec ind mdecl idecl cdecl p br :
  {case_shape ind mdecl idecl cdecl p br} + {~ case_shape ind mdecl idecl cdecl p br}.
Proof.
  unfold case_shape.
  destruct (Nat.eq_dec #|p.(pparams)| (ind_npars mdecl)) as [e1|e1];
    [|right; now intros (?&?&?&?)].
  destruct (Nat.eq_dec #|p.(pcontext)| (S #|ind_indices idecl|)) as [e2|e2];
    [|right; now intros (?&?&?&?)].
  destruct (Nat.eq_dec #|br.(bcontext)| #|cstr_args cdecl|) as [e3|e3];
    [|right; now intros (?&?&?&?)].
  destruct (Nat.eq_dec (context_assumptions br.(bcontext))
              (context_assumptions (cstr_branch_context ind mdecl cdecl))) as [e4|e4];
    [|right; now intros (?&?&?&?)].
  now left.
Defined.

(** [case_branch_context_assumptions_alpha] over the two numbers. *)
Lemma case_branch_context_assumptions_len {ind mdecl p br cdecl} :
  #|br.(bcontext)| = #|cstr_args cdecl| ->
  context_assumptions br.(bcontext)
    = context_assumptions (cstr_branch_context ind mdecl cdecl) ->
  context_assumptions
    (case_branch_context ind mdecl p (forget_types br.(bcontext)) cdecl) =
  context_assumptions br.(bcontext).
Proof.
  intros hlen hass.
  unfold case_branch_context, case_branch_context_gen,
    pre_case_branch_context_gen.
  rewrite map2_set_binder_name_context_assumptions.
  - unfold forget_types. len.
  - rewrite inst_case_context_assumptions. now symmetry.
Qed.

(** [make_projections_case_branch_length] over the two numbers. *)
Lemma make_projections_case_branch_length_len ind mdecl idecl cdecl p br ptm ci_br x :
  #|br.(bcontext)| = #|cstr_args cdecl| ->
  context_assumptions br.(bcontext)
    = context_assumptions (cstr_branch_context ind mdecl cdecl) ->
  let cbty := case_branch_type ind mdecl idecl p br ptm 0 cdecl in
  let get_proj y := List.rev (make_projections ci_br y p.(pparams) p.(puinst)
                       p.(pcontext) (cstr_branch_context ind mdecl cdecl)
                       cbty.1 cbty.1) in
  #|get_proj x| = context_assumptions br.(bcontext).
Proof.
  intros hlen hass cbty get_proj.
  unfold get_proj, cbty.
  rewrite List.length_rev make_projections_length case_branch_type_fst.
  now apply case_branch_context_assumptions_len.
Qed.

(** The branch context [case_branch_type] computes is as long as the
    constructor's argument context, hence as long as [cstr_branch_context]. *)
Lemma case_branch_type_fst_length {ind mdecl idecl p br ptm i cdecl} :
  #|br.(bcontext)| = #|cstr_args cdecl| ->
  #|(case_branch_type ind mdecl idecl p br ptm i cdecl).1|
  = #|cstr_branch_context ind mdecl cdecl|.
Proof.
  intros hlen.
  rewrite case_branch_type_fst.
  unfold case_branch_context, case_branch_context_gen,
    pre_case_branch_context_gen.
  rewrite map2_length; len.
Qed.

(* ========================================================================== *)
(** * The shape equations, read off a typing of the [tCase]                   *)
(* ========================================================================== *)

(** [wh_iota_irrel] does not pin the four numbers.  A TYPING of the subject
    does pin them: [type_Case] carries [case_side_conditions] and
    [case_branch_typing], and [wf_predicate], the branch's
    [eq_context_upto_names] and [wf_branches] between them give all four.

    PCUICInversion.v is not in [_RocqProject] on this branch (its dependencies
    are the untyped conversion stack this branch does not build), so the
    inversion is written here, and NARROWLY: only the four numbers
    [case_shape] asks for are extracted, never the rest of the side
    conditions.  Only two rules can conclude at a [tCase], [type_Case] and
    [type_Cumul], and the second only threads the induction hypothesis
    through.

    Stated OUTSIDE the section below, with [Σ] explicit, because the
    constructors of [typing] quantify over the environment: an induction on a
    typing derivation generalises it, and a motive mentioning a FIXED section
    variable cannot be formed.  Conversion/PCUICWhnfTypeShape.v states
    [typing_lam_type] the same way and says so.

    The branch half is an [All2i] over the constructors, since that is the
    shape [case_branch_typing] hands it in; [All2i_nth_error_r] and friends
    read the single branch out of it. *)
Lemma typing_tCase_shape {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall ci p c brs, t = tCase ci p c brs ->
  ∑ mdecl idecl,
    declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    (#|p.(pparams)| = ind_npars mdecl) ×
    (#|p.(pcontext)| = S #|ind_indices idecl|) ×
    All2i (fun _ cdecl br =>
             (#|br.(bcontext)| = #|cstr_args cdecl|) ×
             (context_assumptions br.(bcontext)
              = context_assumptions (cstr_branch_context ci.(ci_ind) mdecl cdecl)))
          0 idecl.(ind_ctors) brs.
Proof.
  induction H; intros ciX pX cX brsX ecase; try discriminate ecase.
  - (* type_Case: the only rule that builds a [tCase] *)
    clear X. noconf ecase.
    destruct c0 as [eq_npars wf_pred cons_ wf_pctx conv_pctx allow_elim elim_rel
                    ind_inst not_cofin].
    destruct c1 as [wf_brs brs_ty].
    destruct wf_pred as [hpars hannots].
    exists mdecl, idecl. split; [exact d|]. split; [exact hpars|]. split.
    + (* [wf_predicate] pins one binder per index plus one for the scrutinee *)
      apply Forall2_length in hannots.
      unfold forget_types in hannots. cbn in hannots.
      rewrite length_map in hannots. exact hannots.
    + (* the branch's [eq_context_upto_names] pins both branch numbers *)
      eapply All2i_impl; [exact brs_ty|].
      intros i cdecl br (halpha & _). split.
      * apply All2_length in halpha. rewrite halpha. now len.
      * now apply eq_context_upto_names_context_assumptions.
  - (* type_Cumul: only threads the induction hypothesis through *)
    exact (IHtyping1 ciX pX cX brsX ecase).
Qed.

(** ** The three congruence inversions

    [whred1_rename]'s induction has to hand its induction hypothesis a typing
    of the SUBTERM the congruence steps in, and only four rules of [whred1]
    have a subterm at all: [wh_app] and [wh_fix_arg] step in an application,
    [wh_case] in a scrutinee, [wh_proj_c] in a projected term.  Each is one
    more induction of the same shape, and each is stated as weakly as the use
    demands: a typing of the subterm at SOME type, since which type it is
    never matters. *)

Lemma typing_tApp_inv {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall u v, t = tApp u v ->
  (∑ Tu, Σ ;;; Γ |- u : Tu) × (∑ Tv, Σ ;;; Γ |- v : Tv).
Proof.
  induction H; intros uX vX eapp; try discriminate eapp.
  - (* type_App *)
    noconf eapp. split.
    + eexists. eassumption.
    + eexists. eassumption.
  - (* type_Cumul *)
    exact (IHtyping1 uX vX eapp).
Qed.

Lemma typing_tCase_scrut {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall ci p c brs, t = tCase ci p c brs -> ∑ Tc, Σ ;;; Γ |- c : Tc.
Proof.
  induction H; intros ciX pX cX brsX ecase; try discriminate ecase.
  - (* type_Case *)
    clear X. noconf ecase. eexists. eassumption.
  - (* type_Cumul *)
    exact (IHtyping1 ciX pX cX brsX ecase).
Qed.

Lemma typing_tProj_scrut {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall pr c, t = tProj pr c -> ∑ Tc, Σ ;;; Γ |- c : Tc.
Proof.
  induction H; intros prX cX eproj; try discriminate eproj.
  - (* type_Proj *)
    noconf eproj. eexists. eassumption.
  - (* type_Cumul *)
    exact (IHtyping1 prX cX eproj).
Qed.

(* ========================================================================== *)
(** * The [wh_iota_irrel] step under a renaming                               *)
(* ========================================================================== *)

Section IotaIrrelRename.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** [wfl_ren] wants each declaration of the context paired with its own
    renaming statement, which [typing_rename_P] supplies. *)
Lemma iota_wfl_rename {Γ Ξ Δ f} :
  wf_local Σ (Γ ,,, Ξ) ->
  renaming (shiftnP #|Γ| xpredT) Σ Γ Δ f ->
  wf_local Σ (Δ ,,, rename_context f Ξ).
Proof using wfΣ.
  intros w hf.
  refine (wfl_ren _ hf).
  eapply All_local_env_impl; [exact w|].
  intros Γ' j hj. eapply lift_typing_impl; [exact hj|].
  intros t T ht. split; [exact ht|].
  intros P Δ' f' hf'. exact (typing_rename_P hf' ht).
Qed.

(** The [wh_iota_irrel] case of [whred1_rename], from the rule's own premises
    and the four shape equations.  The proof follows
    Typing/PCUICRenameTyp.cumul_iota_irrel_rename step by step; the only
    difference is that the typing and conversion premises are transported by
    [typing_rename_P] and [cumulSpec0_rename] rather than by an induction
    hypothesis. *)
Lemma whred1_rename_iota_irrel_prem
  Γ Δ f ci mdecl idecl cdecl indices ind k u args p brs br s :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                      p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                      cbty.1 cbty.1) in
  renaming (shiftnP #|Γ| xpredT) Σ Γ Δ f ->
  case_shape ci.(ci_ind) mdecl idecl cdecl p br ->
  closedn_ctx #|p.(pparams)| br.(bcontext) ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  is_irrelevant typing Σ Γ
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  nth_error brs 0 = Some br ->
  wf_local Σ (Γ ,,, cbty.1) ->
  @cumulSpec0 cf typing Σ (Γ ,,, cbty.1) Conv
    (lift0 #|cbty.1| (mkApps ptm (indices ++ [mkApps (tConstruct ind k u) args])))
    cbty.2 (tSort s) ->
  Σ ;;; Δ |- rename f (tCase ci p (mkApps (tConstruct ind k u) args) brs)
         ⇝w rename f (iota_red 0 p (get_proj (mkApps (tConstruct ind k u) args)) br).
Proof using wfΣ.
  intros predctx ptm cbty ci_br get_proj hf (hpars & hpctx & hbctx & hbass) hclbctx
    isdecl helim ht hirr hnthc hnthbr hwfl hconv.
  set (c := mkApps (tConstruct ind k u) args) in *.
  (* the constructor declaration is closed, so a renaming leaves it alone *)
  assert (ecdecl : rename_constructor_body mdecl f cdecl = cdecl).
  { apply rename_closed_constructor_body.
    eapply (declared_constructor_closed (c := (ci.(ci_ind), 0))); tea.
    split; tea. }
  assert (epctx : rename_context f predctx
                = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
    by exact (rename_case_predicate_context_len (Σ := Σ) isdecl hpars hpctx).
  set (ptm' := it_mkLambda_or_LetIn
                 (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
                 (rename_predicate f p).(preturn)).
  assert (eptm : rename f ptm = ptm').
  { rewrite /ptm /ptm' rename_it_mkLambda_or_LetIn epctx.
    rewrite /predctx (case_predicate_context_length_len (ci := ci) hpctx) //. }
  set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl (rename_predicate f p)
                  (rename_branch f br) ptm' 0 cdecl).
  assert (ecbty : cbty' = map_pair (rename_context f) (rename (shiftn #|br.(bcontext)| f)) cbty).
  { rewrite /cbty' -{1}ecdecl.
    exact (rename_case_branch_type_len (Σ := Σ) f ci mdecl idecl p br 0 cdecl
             isdecl hpars hpctx hbctx). }
  assert (hcbctxlen : #|cstr_branch_context ci.(ci_ind) mdecl cdecl| = #|cbty.1|)
    by (symmetry; exact (case_branch_type_fst_length hbctx)).
  (* the three components of the goal, each pushed through the renaming *)
  assert (egoal1 : rename f (tCase ci p c brs)
                 = tCase ci (rename_predicate f p)
                     (mkApps (tConstruct ind k u) (map (rename f) args))
                     (map (rename_branch f) brs)).
  { rewrite /c /= rename_mkApps //. }
  assert (hskip : #|skipn 0 (get_proj c)| = context_assumptions br.(bcontext)).
  { rewrite skipn_0 /get_proj.
    exact (make_projections_case_branch_length_len ci.(ci_ind) mdecl idecl cdecl p br ptm
             ci_br c hbctx hbass). }
  assert (egoal2 : rename f (iota_red 0 p (get_proj c) br)
                 = iota_red 0 (rename_predicate f p)
                     (List.rev (make_projections ci_br (rename f c)
                        (rename_predicate f p).(pparams) (rename_predicate f p).(puinst)
                        (rename_predicate f p).(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty'.1 cbty'.1))
                     (rename_branch f br)).
  { rewrite (rename_iota_red f p 0 (get_proj c) br hskip hclbctx).
    f_equal.
    rewrite /get_proj map_rev.
    rewrite (rename_make_projections_ctx f ci_br c p.(pparams) p.(puinst) p.(pcontext)
               (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1 hcbctxlen).
    rewrite ecbty //. }
  (* the renaming the conversion premise is transported along *)
  assert (hrencbty : renaming (shiftnP #|Γ ,,, cbty.1| xpredT) Σ (Γ ,,, cbty.1)
                       (Δ ,,, rename_context f cbty.1) (shiftn #|cbty.1| f)).
  { split; [exact (iota_wfl_rename hwfl hf)|].
    eapply urenaming_ext.
    { now rewrite length_app -shiftnP_add. }
    { reflexivity. }
    apply urenaming_context. apply hf. }
  assert (hclcbty : is_closed_context (Γ ,,, cbty.1)).
  { exact (wf_local_closed_context (Σ := Σ) hwfl). }
  assert (egoal3 : rename f (mkApps ptm (indices ++ [c]))
                 = mkApps ptm' (map (rename f) indices ++ [rename f c])).
  { rewrite rename_mkApps map_app /= eptm //. }
  assert (elift : rename (shiftn #|cbty.1| f)
                    (lift0 #|cbty.1| (mkApps ptm (indices ++ [c])))
                = lift0 #|cbty.1| (mkApps ptm' (map (rename f) indices ++ [rename f c]))).
  { rewrite -egoal3.
    replace (shiftn #|cbty.1| f) with (shiftn (#|cbty.1| + 0) f)
      by now rewrite Nat.add_0_r.
    rewrite rename_shiftnk. now rewrite (rename_ext _ _ (shiftn0 f)). }
  assert (erc : rename f c = mkApps (tConstruct ind k u) (map (rename f) args))
    by (rewrite /c rename_mkApps //).
  rewrite erc in egoal2. rewrite erc in elift.
  rewrite egoal1 egoal2.
  eapply (wh_iota_irrel Σ Δ ci mdecl idecl cdecl (map (rename f) indices)
            ind k u (map (rename f) args) (rename_predicate f p)
            (map (rename_branch f) brs) (rename_branch f br) s).
  + exact isdecl.
  + (* the elimination premise is about the DECLARATION and does not move *)
    exact helim.
  + pose proof (ht' := typing_rename_P hf ht).
    rewrite ?rename_mkApps ?map_app /= in ht'. cbn. exact ht'.
  + destruct hirr as (s' & hs & hr). exists s'. split; [|exact hr].
    pose proof (hs' := typing_rename_P hf hs).
    rewrite ?rename_mkApps ?map_app /= in hs'. cbn. exact hs'.
  + exact hnthc.
  + rewrite nth_error_map hnthbr //.
  + rewrite -/ptm' -/cbty' ecbty. cbn [map_pair fst snd].
    exact (iota_wfl_rename hwfl hf).
  + rewrite -/ptm' -/cbty' ecbty. cbn [map_pair fst snd].
    replace #|rename_context f cbty.1| with #|cbty.1| by (now len).
    assert (ecbty1 : #|cbty.1| = #|br.(bcontext)|)
      by (rewrite /cbty (case_branch_type_fst_length hbctx); len).
    rewrite -elift -ecbty1.
    change (tSort s) with (rename (shiftn #|cbty.1| f) (tSort s)).
    exact (cumulSpec0_rename hrencbty hclcbty hconv).
  Unshelve. all: exact wfΣ.
Qed.

End IotaIrrelRename.
