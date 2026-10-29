(* Distributed under the terms of the MIT license. *)
(** Instantiating a branch with the arguments of its constructor. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICTyping PCUICCumulativitySpec
  PCUICContextSubst PCUICSubslet PCUICCtxInst PCUICGlobalEnv PCUICWeakeningEnvTyp
  PCUICUnivSubstitutionConv PCUICSubstitution PCUICRenameTyp PCUICSigmaCalculus
  PCUICCaseInstantiation PCUICAnnotatedBeta PCUICAnnotatedSpine PCUICConversionBoundary.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Set Default Goal Selector "!".

Lemma subst_context_lift_cancel σ k n Δ :
  n = #|σ| -> subst_context σ k (lift_context n k Δ) = Δ.
Proof.
  intros ->. induction Δ as [|[na [b|] A sd] Δ ih]; [reflexivity| |];
    rw !lift_context_snoc !subst_context_snoc /= /subst_decl /lift_decl /map_decl /=;
    rw ih /snoc; len; rw !simpl_subst_k //.
Qed.

Lemma to_extended_list_lift n k Δ :
  to_extended_list (lift_context n k Δ) = to_extended_list Δ.
Proof. unfold to_extended_list, to_extended_list_k, lift_context. now rw reln_fold. Qed.

Section BranchInstantiation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma cstr_node_type_parameters {Γ ind md cd u args pars indices} :
  #|pars| = context_assumptions md.(ind_params) ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)) ->
  cstr_node_type ind md cd u args = tInd ind u (pars ++ indices) ->
  firstn (context_assumptions md.(ind_params)) args = pars ×
  cstr_node_indices ind md cd u args = indices.
Proof using Type.
  intros hp hi he.
  pose proof (hlen := context_subst_assumptions_length (ctx_inst_context_subst hi)).
  rw /cstr_telescope context_assumptions_app !context_assumptions_subst_instance in hlen.
  assert (hpre : #|firstn (context_assumptions md.(ind_params)) args| = #|pars|).
  { rw length_firstn Nat.min_l; lia. }
  unfold cstr_node_type in he. injection he as he.
  pose proof (f_equal (firstn #|pars|) he) as hfirst.
  rw !firstn_app_left // in hfirst.
  split; [exact hfirst|]. rw hfirst in he. now apply app_inv_head in he.
Qed.

Lemma case_branch_ctx_inst {Γ ind md cd p br args indices} :
  #|p.(pparams)| = context_assumptions md.(ind_params) ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd p.(puinst))) ->
  cstr_node_type ind md cd p.(puinst) args =
    tInd ind p.(puinst) (p.(pparams) ++ indices) ->
  ctx_inst (typing Σ) Γ (skipn (context_assumptions md.(ind_params)) args)
    (List.rev (case_branch_context ind md p (forget_types br.(bcontext)) cd)).
Proof using Type.
  intros hnp halpha hi he.
  pose proof (cstr_node_type_parameters hnp hi he) as [hpars hindices].
  unfold cstr_telescope in hi. rw /app_context rev_app_distr in hi.
  pose proof (hsplit := ctx_inst_app_inv hi).
  rw context_assumptions_rev context_assumptions_subst_instance hpars in hsplit.
  destruct hsplit as [hp hb].
  pose proof (hcs := ctx_inst_context_subst hp).
  rw subst_telescope_subst_context in hb.
  assert (hctx : subst_context (ctx_inst_sub hp) 0 (subst_instance p.(puinst) cd.(cstr_args)) =
    inst_case_context p.(pparams) p.(puinst) (cstr_branch_context ind md cd)).
  { unfold inst_case_context, cstr_branch_context.
    rw (context_subst_subst_extended_subst _ _ _ hcs).
    rw (subst_context_map_subst_expand_lets _ _ _).
    - rw List.length_rev context_assumptions_subst_instance. symmetry. exact hnp.
    - now rw subst_instance_expand_lets_ctx. }
  rw hctx in hb.
  rw (case_branch_context_eq halpha).
  eapply ctx_inst_alpha; [|exact hb].
  apply All2_rev. apply inst_case_context_alpha. now symmetry.
Qed.

Lemma case_branch_substitution {Γ ind md cd p br args indices} :
  let Δ := case_branch_context ind md p (forget_types br.(bcontext)) cd in
  #|p.(pparams)| = context_assumptions md.(ind_params) ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd p.(puinst))) ->
  cstr_node_type ind md cd p.(puinst) args =
    tInd ind p.(puinst) (p.(pparams) ++ indices) ->
  wf_local Σ (Γ ,,, Δ) ->
  ∑ sb sp,
    context_subst (cstr_telescope ind md cd p.(puinst)) args (sb ++ sp) ×
    context_subst md.(ind_params)@[p.(puinst)] p.(pparams) sp ×
    context_subst Δ (skipn (context_assumptions md.(ind_params)) args) sb ×
    subslet Σ Γ sb Δ.
Proof using wfΣ gc gcc positivity_stable.
  intros Δ hnp halpha hi he hw.
  pose proof (cstr_node_type_parameters hnp hi he) as [hpars hindices].
  pose proof (hfull := ctx_inst_context_subst hi).
  pose proof (hsplit := context_subst_app hfull).
  destruct hsplit as [hfields hparams].
  cbn in hfields, hparams.
  rw context_assumptions_subst_instance hpars in hparams.
  rw context_assumptions_subst_instance in hfields.
  set (sp := skipn #|subst_instance p.(puinst) (cd.(cstr_args) : context)| (ctx_inst_sub hi)) in *.
  set (sb := firstn #|subst_instance p.(puinst) (cd.(cstr_args) : context)| (ctx_inst_sub hi)) in *.
  assert (hctx : subst_context sp 0 cd.(cstr_args)@[p.(puinst)] =
    inst_case_context p.(pparams) p.(puinst) (cstr_branch_context ind md cd)).
  { unfold inst_case_context, cstr_branch_context.
    rw (context_subst_subst_extended_subst _ _ _ hparams).
    rw (subst_context_map_subst_expand_lets _ _ _).
    - rw List.length_rev context_assumptions_subst_instance. symmetry. exact hnp.
    - now rw subst_instance_expand_lets_ctx. }
  rw hctx in hfields.
  assert (hcs : context_subst Δ (skipn (context_assumptions md.(ind_params)) args) sb).
  { unfold Δ. rw (case_branch_context_eq halpha).
    eapply context_subst_alpha; [|exact hfields].
    apply inst_case_context_alpha. now symmetry. }
  pose proof (hci := case_branch_ctx_inst hnp halpha hi he).
  pose proof (hsub := ctx_inst_subslet hw hci).
  pose proof (hseq := context_subst_fun hcs (ctx_inst_context_subst hci)).
  exists sb, sp. split.
  - unfold sb, sp. now rw firstn_skipn.
  - split; [exact hparams|]. split; [exact hcs|]. now rw hseq.
Qed.

Lemma case_branch_type_subst {ind md id cd p br args indices i sb sp} :
  let Δ := case_branch_context ind md p (forget_types br.(bcontext)) cd in
  let predctx := case_predicate_context ind md id p in
  let ptm := case_motive predctx p in
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
  firstn (context_assumptions md.(ind_params)) args = p.(pparams) ->
  cstr_node_indices ind md cd p.(puinst) args = indices ->
  context_subst (cstr_telescope ind md cd p.(puinst)) args (sb ++ sp) ->
  context_subst md.(ind_params)@[p.(puinst)] p.(pparams) sp ->
  context_subst Δ (skipn (context_assumptions md.(ind_params)) args) sb ->
  subst0 sb (case_branch_type ind md id p br ptm i cd).2 =
    case_type predctx p indices (tConstruct ind i p.(puinst) args).
Proof using Type.
  intros Δ predctx ptm ha hpars hindices hfull hparams hbranch.
  assert (hlen : #|sb| = #|cd.(cstr_args)|).
  { pose proof (context_subst_length hbranch) as hl.
    unfold Δ in hl. rw (case_branch_context_eq ha) inst_case_branch_context_length in hl.
    pose proof (All2_length ha) as hα.
    rw cstr_branch_context_length in hα. lia. }
  assert (hext : to_extended_list Δ = to_extended_list cd.(cstr_args)).
  { unfold Δ. rw (case_branch_context_eq ha) /inst_case_branch_context /inst_case_context.
    unfold to_extended_list at 1. rw to_extended_list_k_subst.
    change (to_extended_list br.(bcontext)@[p.(puinst)] = to_extended_list cd.(cstr_args)).
    rw to_extended_list_subst_instance.
    rw /to_extended_list (eq_context_upto_names_to_extended_list_k 0 ha).
    unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx.
    rw to_extended_list_k_subst.
    apply to_extended_list_lift. }
  assert (hcstr : subst0 sb
    (tConstruct ind i p.(puinst)
      (map (lift0 #|cd.(cstr_args)|) p.(pparams) ++ to_extended_list cd.(cstr_args))) =
    tConstruct ind i p.(puinst) args).
  { cbn. f_equal. rw map_app -hext (context_subst_subst_to_extended_list_k hbranch).
    assert (hp : map (subst0 sb) (map (lift0 #|cd.(cstr_args)|) p.(pparams)) = p.(pparams)).
    { rw map_map_compose -{2}(map_id p.(pparams)). apply map_ext. intro x.
      apply simpl_subst_k. symmetry. exact hlen. }
    rw hp -hpars. apply firstn_skipn. }
  assert (hidx : map (subst0 sb)
    (map (subst (List.rev p.(pparams)) #|cd.(cstr_args)|)
      (map (expand_lets_k md.(ind_params)@[p.(puinst)] #|cd.(cstr_args)|)
        (map (subst_instance p.(puinst)) cd.(cstr_indices)))) = indices).
  { rw -hindices /cstr_node_indices !map_map_compose. apply map_ext. intro x.
    cbn. rw -(context_subst_subst_expand_lets _ _ _ _ _ hparams).
    rw -(context_subst_subst_expand_lets _ _ _ _ _ hfull).
    rw subst_app_simpl hlen. reflexivity. }
  change (subst0 sb
    (mkApps (lift0 #|cd.(cstr_args)| ptm)
      (app_spine (lift_context #|cd.(cstr_args)| 0 predctx)
        (Sort.super p.(psort)) (tSort p.(psort))
        (map (subst (List.rev p.(pparams)) #|cd.(cstr_args)|)
          (map (expand_lets_k md.(ind_params)@[p.(puinst)] #|cd.(cstr_args)|)
            (map (subst_instance p.(puinst)) cd.(cstr_indices))) ++
          [tConstruct ind i p.(puinst)
            (map (lift0 #|cd.(cstr_args)|) p.(pparams) ++ to_extended_list cd.(cstr_args))]))) =
      case_type predctx p indices (tConstruct ind i p.(puinst) args)).
  rw subst_mkApps_app_spine (simpl_subst_k sb ptm 0 _ (eq_sym hlen)).
  rw (subst_context_lift_cancel sb 0 _ predctx (eq_sym hlen)).
  rw map_app map_cons hidx hcstr. reflexivity.
Qed.

Lemma inversion_tConstruct_decl {Γ ind k ui args T} :
  Σ ;;; Γ |- tConstruct ind k ui args : T ->
  ∑ mdecl idecl cdecl, declared_constructor Σ (ind, k) mdecl idecl cdecl
    × consistent_instance_ext Σ mdecl.(ind_universes) ui.
Proof using wfΣ gc.
  intro h. depind h; [|eauto]. do 3 eexists; split; eassumption.
Qed.

(** The constructor's congruence asks for BOTH instances to be declared.  The
    scrutinee's typing carries that for its own instance: typing is syntax
    directed, so the derivation of a constructor node ends with
    [type_Construct] followed by trailing [type_Cumul] steps, and the
    declaration it names is the one declaredness already fixes. *)
Lemma constructor_instance_consistent {Γ ind k ui args T md' id' cd'} :
  declared_constructor Σ (ind, k) md' id' cd' ->
  Σ ;;; Γ |- tConstruct ind k ui args : T ->
  consistent_instance_ext Σ md'.(ind_universes) ui.
Proof using wfΣ gc.
  intros hd h.
  destruct (inversion_tConstruct_decl h) as (mdecl & idecl & cdecl & hd0 & cu).
  unshelve eapply declared_constructor_to_gen in hd; tea.
  unshelve eapply declared_constructor_to_gen in hd0; tea.
  destruct (declared_constructor_inj hd0 hd) as [-> [-> ->]].
  exact cu.
Qed.

Lemma iota_rel_conv_boundary {Γ ci md id cd k u args p ps brs br indices} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let ptm := case_motive predctx p in
  declared_inductive Σ ci.(ci_ind) md id ->
  cmp_universe_instance (compare_universe Σ Conv) u p.(puinst) ->
  Σ ;;; Γ |- tConstruct ci.(ci_ind) k u args :
    tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  nth_error id.(ind_ctors) k = Some cd ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ci.(ci_ind) md cd p.(puinst))) ->
  cstr_node_type ci.(ci_ind) md cd p.(puinst) args =
    tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id ptm brs ->
  Σ ;;; Γ |- case_type predctx p indices (tConstruct ci.(ci_ind) k u args) : tSort ps ->
  nth_error brs k = Some br ->
  conv_boundary (Σ := Σ) Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br)
    (case_type predctx p indices (tConstruct ci.(ci_ind) k u args)).
Proof using wfΣ gc gcc positivity_stable.
  intros predctx ptm hd hu hc hcd hi he hp hs hb hcase hbr.
  split; [now eapply type_Case|].
  pose proof (hw := typing_wf_local hc).
  pose proof (hs0 := hs).
  destruct hs0 as [hnp wfpr hcu hwpr hapr helim hrel hind hfinite hprojs hindices hsort].
  assert (hpars : #|p.(pparams)| = context_assumptions md.(ind_params)).
  { rw (onNpars (on_declared_inductive hd).1). exact (proj1 wfpr). }
  destruct hb as [wfbrs hb].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hb hbr) as [cd' [hcd' hbranch]].
  rw hcd in hcd'. injection hcd' as <-.
  destruct hbranch as [halpha [hwbr [hbody hbodyty]]].
  destruct (case_branch_substitution hpars halpha hi he hwbr)
    as [sb [sp [hfull [hparams [hbs hsub]]]]].
  pose proof (cstr_node_type_parameters hpars hi he) as [hfirst hidx].
  pose proof (hres := case_branch_type_subst (id := id) (i := k)
    halpha hfirst hidx hfull hparams hbs).
  assert (hred : iota_red ci.(ci_npar) p args br = subst0 sb br.(bbody)).
  { unfold iota_red. rw -hnp -(onNpars (on_declared_inductive hd).1).
    rw -(case_branch_context_eq halpha).
    symmetry. exact (context_subst_subst_expand_lets _ _ _ _ 0 hbs). }
  pose proof (hredty := substitution (Δ := []) hsub hbody).
  change (Σ ;;; Γ |- subst0 sb br.(bbody) :
    subst0 sb (case_branch_type ci.(ci_ind) md id p br ptm k cd).2) in hredty.
  rw hres in hredty. rw hred.
  assert (hc0 : Σ ;;; Γ |- tConstruct ci.(ci_ind) k p.(puinst) args :
    tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)).
  { rw -he. eapply type_Construct; [exact hw|exact (conj hd hcd)|exact hcu|exact hi]. }
  assert (hcconv : cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k p.(puinst) args) (tConstruct ci.(ci_ind) k u args)
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices))).
  { rw -he. eapply cumul_Construct.
    - exact hw.
    - exact (conj hd hcd).
    - exact hcu.
    - exact (constructor_instance_consistent (conj hd hcd) hc).
    - now symmetry.
    - exact (cumul_ctx_inst_refl hi). }
  eapply type_Cumul; [exact hredty| |].
  - exact (case_type_sorting hd hp hs hc).
  - exact (case_type_scrutinee_conv hd hp hs hc0 hc hcconv).
Qed.

End BranchInstantiation.

End AbstractPositivity.

Set Default Goal Selector "!".
