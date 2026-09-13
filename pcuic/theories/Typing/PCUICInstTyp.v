(* Distributed under the terms of the MIT license. *)
(** * Instantiation for typing and for typed conversion, simultaneously.

    Port of upstream [Typing/PCUICInstTyp.v] to the fully typed conversion
    fork.  It stands to [Conversion/PCUICInstConv.v] exactly as
    [Typing/PCUICRenameTyp.v] stands to [Conversion/PCUICRenameConv.v], and it
    is deliberately written in that file's shape: same two motives, same
    per-extension transport lemmas, same use of [typing_cumulSpec0_ind].  The
    duplication between the two is a decision, not an oversight; removing it
    would mean an abstract substitution algebra, which we chose not to build.

    ** What is taken on trust

    Nothing.  All 43 constructor cases are proved and every result in the file
    is closed by [Qed].  As in [PCUICRenameTyp.v], the [cumul_iota_irrel] case
    is kept out of line, as [cumul_iota_irrel_inst], because of its length.

    ** Why [well_subst] and not [closed_subst]

    The hypothesis carried through the induction is [Σ ;;; Δ ⊢ σ : Γ]
    ([well_subst]), not [closed_subst].  A typed conversion rule stores
    [typing] derivations, so its [cumul_rel] / [cumul_Lambda] / ... cases need
    [Σ ;;; Δ |- σ x : _], which [closed_subst] does not supply.  Upstream can
    afford [closed_subst] for [inst_cumulSpec] only because its cumulativity
    relation is untyped.

    ** Why [is_closed_context Γ] appears on the conversion side

    Same reason as in [PCUICRenameTyp.v]: several rules need
    [PCUICOnFreeVarsSpec.cumulSpec0_is_open] on their own premises.  Openness
    is a theorem invoked at each such rule, never a hypothesis threaded through
    the induction.

    ** One change to a shared definition: [usubst] now preserves types

    [Syntax/PCUICInstDef.usubst] gained a fourth conjunct in the left disjunct
    of its let-case, [rename (rshiftk (S x')) decl'.(decl_type) =
    decl.(decl_type).[/^(S x) o_s sigma]], written there in sigma-calculus form.
    It is forced by [cumul_rel], whose conclusion carries the type index
    [lift0 (S i) decl.(decl_type)]: when the substitution sends the let-bound
    variable [i] to a variable [x'] of the target context, the instantiated
    derivation has to be a [cumul_rel] at [x'], whose type index is
    [lift0 (S x') decl'.(decl_type)], and nothing else in the judgement can
    move it to the required one.  [urenaming] already carries exactly this
    equation, for every variable rather than only for let-bound ones, which is
    why the renaming development never met the problem.

    The equation cannot be hoisted out of the disjunct: a substitution list may
    send a let-bound variable to a term that happens to be a [tRel] whose
    declared type is only *convertible* to the substituted one, and there
    [subslet_usubst] takes the right disjunct, where the conclusion is closed
    by [cumul_Refl] instead.  The five places that build a [usubst]
    ([usubst_ext], [usubst_Up], [usubst_Up'], [subs_usubst], [subslet_usubst])
    prove the new conjunct by the same script that already proved the
    [decl_body] one next to it.

    ** The four deferred [well_subst] lemmas

    [Conversion/PCUICInstConv.v] deferred [well_subst_Up], [well_subst_Up'],
    [well_subst_app] and [well_subst_app_up] because they route through
    weakening for typing, which on this branch is a *consequence* of renaming
    and so lives downstream of [PCUICInstConv.v].  They are proved here, at the
    head of the file, from [Typing/PCUICWeakeningTyp.weakening_rename_typing];
    the proofs are upstream's verbatim.  [wf_local_app_inst] follows them, and
    was deferred for the same reason. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases PCUICInduction
  PCUICLiftSubst PCUICUnivSubst
  PCUICTyping PCUICReduction PCUICGlobalEnv PCUICClosed PCUICEquality
  PCUICRenameDef PCUICInstDef
  PCUICSigmaCalculus PCUICOnFreeVars PCUICOnFreeVarsConv PCUICGuardCondition
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnvConv PCUICWeakeningEnvTyp PCUICClosedConv PCUICClosedTyp
  PCUICRenameConv PCUICInstConv PCUICOnFreeVarsSpec
  PCUICRenameTyp PCUICWeakeningConv PCUICWeakeningTyp.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
Set Equations With UIP.

Open Scope sigma_scope.
Set Keyed Unification.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(* ========================================================================= *)
(** * The four [well_subst] lemmas deferred by [Conversion/PCUICInstConv.v]   *)
(* ========================================================================= *)

Section WellSubst.
Context `{cf : checker_flags}.

Lemma well_subst_Up {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Δ σ na A} :
  wf_local Σ (Δ ,, vass na A.[σ]) ->
  Σ ;;; Δ ⊢ σ : Γ ->
  Σ ;;; Δ ,, vass na A.[σ] ⊢ ⇑ σ : Γ ,, vass na A.
Proof using Type.
  intros hΔ h. split.
  - intros [|n] decl e.
    + simpl in *. inversion e. subst. clear e. simpl.
      eapply meta_conv.
      * econstructor ; auto.
        reflexivity.
      * simpl. now autorewrite with sigma.
    + sigma. specialize (h.1 _ _ e) as h1. sigma in h1.
      eapply meta_conv.
      * epose proof (weakening_rename_typing (Γ' := []) (Γ'' := [_]) hΔ h1).
        simpl in X.
        sigma in X. eapply X.
      * eapply inst_ext. rewrite ren_lift_renaming.
        now sigma.
  - eapply usubst_Up; eauto; intuition auto with *.
Qed.

Lemma well_subst_Up' {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Δ σ na t A} :
  wf_local Σ (Δ ,, vdef na t.[σ] A.[σ]) ->
  Σ ;;; Δ ⊢ σ : Γ ->
  Σ ;;; Δ ,, vdef na t.[σ] A.[σ] ⊢ ⇑ σ : Γ ,, vdef na t A.
Proof using Type.
  intros wf h. split.
  - intros [|n] decl e.
    * simpl in *. inversion e. subst. clear e. simpl.
      rewrite lift_rename. rewrite rename_inst.
      autorewrite with sigma.
      eapply meta_conv.
      + econstructor; auto; reflexivity.
      + rewrite lift0_inst /=.
        now autorewrite with sigma.
    * cbn -[rshiftk] in *.
      specialize (h.1 _ _ e).
      sigma. sigma in h. intro.
      eapply meta_conv.
      + epose proof (weakening_rename_typing (Γ' := []) (Γ'' := [_]) wf X).
        simpl in X0.
        sigma in X0. eapply X0.
      + eapply inst_ext. rewrite ren_lift_renaming.
        now sigma.
  - eapply usubst_Up'; eauto; intuition auto with *.
Qed.

Lemma well_subst_app {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Δ σ Δ'} :
  wf_local Σ (Δ ,,, inst_context σ Δ') ->
  Σ ;;; Δ ⊢ σ : Γ ->
  Σ ;;; Δ ,,, inst_context σ Δ' ⊢ ⇑^#|Δ'| σ : Γ ,,, Δ'.
Proof using Type.
  induction Δ' as [|[na [b|] ty] Δ']; simpl => hwf hsub.
  - eapply well_subst_ext; eauto.
    now rewrite Upn_0.
  - rewrite inst_context_snoc.
    eapply well_subst_ext.
    2:now rewrite Upn_S. simpl.
    apply well_subst_Up'.
    * rewrite inst_context_snoc in hwf.
      apply hwf.
    * rewrite inst_context_snoc in hwf.
      depelim hwf. apply IHΔ' => //.
  - rewrite inst_context_snoc.
    eapply well_subst_ext.
    2:now rewrite Upn_S. simpl.
    apply well_subst_Up.
    * rewrite inst_context_snoc in hwf.
      apply hwf.
    * rewrite inst_context_snoc in hwf.
      depelim hwf. apply IHΔ' => //.
Qed.

Lemma well_subst_app_up {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Δ σ Δ'} :
  wf_local Σ (Δ ,,, inst_context σ Δ') ->
  Σ ;;; Δ ⊢ σ : Γ ->
  Σ ;;; Δ ,,, inst_context σ Δ' ⊢ up #|Δ'| σ : Γ ,,, Δ'.
Proof using Type.
  intros wf Hσ.
  eapply well_subst_ext.
  2:now rewrite up_Upn.
  now apply well_subst_app.
Qed.

(** Deferred by [Conversion/PCUICInstConv.v] for the same reason: it is
    [well_subst_app] that it was waiting for. *)
Lemma wf_local_app_inst (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ :
  All_local_rel (fun Γ j =>
    forall Δ σ,
    wf_local Σ Δ ->
    Σ ;;; Δ ⊢ σ : Γ ->
    lift_typing0 (fun t T => Σ ;;; Δ |- t.[σ] : T.[σ]) j) Γ Δ ->
  forall Δ' σ,
  Σ ;;; Δ' ⊢ σ : Γ ->
  wf_local Σ Δ' ->
  wf_local Σ (Δ' ,,, inst_context σ Δ).
Proof using Type.
  intros.
  induction X using All_local_rel_ind1.
  - now simpl.
  - rewrite inst_context_snoc /=.
    apply All_local_env_snoc; auto.
    apply lift_typing_map with (j := j_decl _) => //.
    eapply X; tas.
    eapply well_subst_app; auto.
Qed.

End WellSubst.

(* ========================================================================= *)
(** * Syntactic commutation lemmas that upstream keeps in this file          *)
(* ========================================================================= *)

Section Instantiation.

Context `{cf : checker_flags}.

(** The [inst] analogues of [PCUICRenameConv]'s
    [inst_case_predicate_context_rename] / [inst_case_branch_context_rename].
    Upstream states them in [Typing/PCUICInstTyp.v] rather than in
    [Conversion/PCUICInstConv.v], and they are pure syntax. *)

Lemma inst_context_on_free_vars σ n l :
  on_free_vars_ctx (closedP n xpredT) l ->
  inst_context (⇑^n σ) l = l.
Proof using Type.
  intro Hclosed.
  unfold on_free_vars_ctx in Hclosed.
  unfold inst_context, fold_context_k.
  induction l; eauto.
  cbn in *. rewrite alli_app in Hclosed. toProp Hclosed.
  destruct Hclosed as [H Hclosed].
  rewrite mapi_rec_app. rewrite List.distr_rev.
  rewrite IHl; eauto.
  cbn in *. f_equal.
  toProp Hclosed. replace (#|List.rev l| + 0) with (#|List.rev l|) in * by lia.
  destruct Hclosed as [Hclosed _].
  destruct a; unfold map_decl; cbn.
  unfold on_free_vars_decl in Hclosed.
  unfold test_decl in Hclosed.
  toProp Hclosed. cbn in Hclosed.
  destruct Hclosed as [Hbody Htype].
  f_equal.
  - destruct decl_body; eauto; cbn in *.
    f_equal. rewrite closedP_shiftnP in Hbody.
    rewrite <- Upn_Upn.
    rewrite shiftnP_add in Hbody.
    apply inst_on_free_vars; eauto.
  - rewrite closedP_shiftnP in Htype.
    rewrite shiftnP_add in Htype. rewrite <- Upn_Upn.
    apply inst_on_free_vars; eauto.
Qed.

Lemma inst_case_predicate_context_inst σ p :
  on_free_vars_ctx (closedP #|pparams p| xpredT) (pcontext p) ->
  PCUICCases.inst_case_predicate_context (inst_predicate σ p) =
  inst_context σ (PCUICCases.inst_case_predicate_context p).
Proof using Type.
  intro Hclosed. unfold PCUICCases.inst_case_predicate_context.
  unfold pparams at 1. cbn.
  replace (pcontext p) with
    (inst_context (⇑^#|pparams p| σ) (pcontext p)) at 1.
  - rewrite <- inst_inst_case_context; eauto.
  - apply inst_context_on_free_vars; eauto.
Qed.

Lemma inst_case_branch_context_inst σ p x :
  on_free_vars_ctx (closedP #|pparams p| xpredT) (bcontext x) ->
  inst_case_branch_context (inst_predicate σ p) (inst_branch σ x) =
  inst_context σ (inst_case_branch_context p x).
Proof using Type.
  intro Hclosed. unfold inst_case_branch_context. cbn.
  replace (bcontext x) with
    (inst_context (⇑^#|pparams p| σ) (bcontext x)) at 1.
  - rewrite <- inst_inst_case_context; eauto.
  - apply inst_context_on_free_vars; eauto.
Qed.

(** [inst_predicate] and [inst_branch] shift with [up], while [inst_context]
    and [well_subst_app] produce [⇑^]; the two are pointwise equal ([up_Upn])
    but not convertible, so the exchange is done by this equation rather than
    by a setoid rewrite under [inst]. *)
Lemma inst_up_Upn {n σ} t : t.[up n σ] = t.[⇑^n σ].
Proof using Type.
  exact (inst_ext _ _ (@up_Upn n σ) t).
Qed.

Lemma inst_up_Up {σ} t : t.[up 1 σ] = t.[⇑ σ].
Proof using Type.
  exact (inst_ext _ _ (up_Up σ) t).
Qed.

Lemma inst_context_up_Upn {n σ} Ξ : inst_context (up n σ) Ξ = inst_context (⇑^n σ) Ξ.
Proof using Type.
  exact (inst_context_ext _ _ (@up_Upn n σ) _ _ eq_refl).
Qed.

Lemma inst_prim_type σ p pty : (prim_type p pty).[σ] = prim_type (map_prim (inst σ) p) pty.
Proof using Type.
  destruct p as [? []] => //.
Qed.

End Instantiation.

(* ========================================================================= *)
(** * Instantiation for typing and for typed conversion                      *)
(* ========================================================================= *)

Section InstTyping.

Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The two motives.  [inst_cumul_pred] carries [is_closed_context Γ] for the
    same reason [PCUICRenameTyp]'s [rename_cumul_pred] does. *)

Definition inst_typing_pred (Γ : context) (t A : term) : Type :=
  forall Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Γ -> Σ ;;; Δ |- t.[σ] : A.[σ].

Definition inst_cumul_pred (Γ : context) pb (t u A : term) : Type :=
  forall Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Γ -> is_closed_context Γ ->
    @cumulSpec0 cf typing Σ Δ pb t.[σ] u.[σ] A.[σ].

Lemma wf_local_app_inst_P Γ Ξ :
  All_local_rel (lift_typing1 inst_typing_pred) Γ Ξ ->
  forall Δ σ,
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Γ ->
  wf_local Σ (Δ ,,, inst_context σ Ξ).
Proof using wfΣ.
  intros X Δ σ hΔ hσ.
  induction X using All_local_rel_ind1.
  1: assumption.
  rewrite inst_context_snoc /=. apply All_local_env_snoc; auto.
  eapply lift_typing_map with (j := j_decl _) => //.
  eapply lift_typing_impl; [exact X|].
  intros t T HT. eapply HT.
  - assumption.
  - now eapply well_subst_app.
Qed.

(** The instantiation instance of [lt_conj_map]. *)
Lemma lt_inst {Γ j Δ σ} :
  lift_typing1 (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × inst_typing_pred Γ' t T)%type) Γ j ->
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Γ ->
  lift_typing0 (typing Σ Δ) (judgment_map (inst σ) j).
Proof using wfΣ.
  intros X hΔ hσ.
  exact (lt_conj_map Σ _ (Δ := Δ) X (fun t T _ HT => HT _ _ hΔ hσ) (fun _ => eq_refl)).
Qed.

(** [wf_local] for an instantiated context extension, straight from the premise
    the induction principle hands over. *)
Lemma wfl_inst {Γ Ξ Δ σ} :
  All_local_env
    (lift_typing1 (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × inst_typing_pred Γ' t T)%type))
    (Γ ,,, Ξ) ->
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Γ ->
  wf_local Σ (Δ ,,, inst_context σ Ξ).
Proof using wfΣ.
  intros X hΔ hσ.
  eapply (wf_local_app_inst_P Γ Ξ); [|exact hΔ|exact hσ].
  refine (snd (All_local_env_app_inv (Γ := Γ) (Γ' := Ξ) _)).
  refine (wfl_conj_impl Σ _ X _). intros ? ? ? _ h; exact h.
Qed.

(** ** Instantiating the two [tCase] side-condition records

    [type_Case], [cumul_Case], [cumul_iota_rel] and [cumul_iota_irrel] all
    carry the same two records, so the work is done once here. *)

Notation inst_conj :=
  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × inst_typing_pred Γ' t T)%type) (only parsing).

Lemma csc_inst {Γ ci p ps mdecl idecl indices Δ σ} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Γ ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci
    (inst_predicate σ p) ps mdecl idecl (map (inst σ) indices)
    (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p)).
Proof using wfΣ.
  intros isdecl Hside hΔ hσ.
  destruct Hside as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
    by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
  econstructor; tea.
  - now eapply inst_wf_predicate.
  - rewrite -epctx. exact (wfl_inst wfpctx hΔ hσ).
  - revert ind_inst.
    rewrite /= /id -map_app.
    rewrite -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
    { pose proof (declared_inductive_closed_pars_indices isdecl).
      now rewrite closedn_subst_instance_context. }
    rewrite inst_context_telescope.
    rewrite inst_telescope_upn0.
    intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ hΔ hσ)
                      eq_refl (inst_telescope_cons σ)
                      (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
Qed.

Lemma cbt_inst {Γ ci p ps mdecl idecl brs Δ σ} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl
    (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn))
    brs ->
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Γ ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci
    (inst_predicate σ p) ps mdecl idecl
    (it_mkLambda_or_LetIn
       (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
       (inst_predicate σ p).(preturn))
    (map (inst_branch σ) brs).
Proof using wfΣ.
  intros isdecl wfp Hbrty hΔ hσ.
  destruct Hbrty as [wfbrs Hbrs].
  assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
    by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
  econstructor.
  - now eapply inst_wf_branches.
  - eapply Forall2_All2 in wfbrs.
    eapply All2i_All2_mix_left in Hbrs; tea.
    eapply All2i_nth_hyp in Hbrs.
    eapply All2i_map_right, (All2i_impl Hbrs) => i cdecl br.
    set (brctxty := case_branch_type _ _ _ _ _ _ _ _).
    intros (Hnth & wfbr & eqbctx & IHbctx & (Hbod & IHbod) & Hbty & IHbty).
    assert (declc : declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl)
      by (split; tea).
    rewrite -(inst_closed_constructor_body mdecl cdecl σ).
    { eapply (declared_constructor_closed (c := (ci.(ci_ind), i))); tea. }
    split; auto.
    { simpl. rewrite -inst_cstr_branch_context //.
      1: eapply (declared_inductive_closed_params isdecl).
      rewrite (inst_context_ext (up (context_assumptions (ind_params mdecl)) σ) _ up_Upn _ _ eq_refl).
      rewrite inst_closedn_ctx //.
      eapply closed_cstr_branch_context. exact declc. }
    cbn -[case_branch_type case_predicate_context it_mkLambda_or_LetIn].
    rewrite case_branch_type_fst.
    rewrite -(inst_case_branch_context_gen (Σ := Σ) declc).
    1:{ len. now rewrite (wf_branch_length wfbr). }
    1:{ rewrite (wf_predicate_length_pars wfp).
        now rewrite (declared_minductive_ind_npars isdecl). }
    set (brctx' := inst_context σ _).
    assert (wfbrctx : wf_local Σ (Δ ,,, brctx')) by exact (wfl_inst IHbctx hΔ hσ).
    split => //.
    rewrite (inst_case_branch_type (Σ := Σ) σ ci i mdecl idecl p br cdecl
               declc wfp wfbr).
    split.
    { eapply IHbod; [exact wfbrctx|].
      rewrite /brctx' case_branch_type_fst.
      relativize #|bcontext br|; [eapply well_subst_app_up; tea|].
      rewrite case_branch_context_length //. }
    { eapply IHbty; [exact wfbrctx|].
      rewrite /brctx' case_branch_type_fst.
      relativize #|bcontext br|; [eapply well_subst_app_up; tea|].
      rewrite case_branch_context_length //. }
  Unshelve. all: exact wfΣ.
Qed.

(** Stripping the conjoined relation off the two records, so that
    [case_open_facts_typing] (stated for a bare [typing]) applies. *)
Lemma csc_strip_inst {Γ ci p ps mdecl idecl indices predctx} :
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices predctx ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl indices predctx.
Proof using Type.
  intro H. refine (csc_conj_impl Σ _ H (fun u h => h) _ (fun _ _ _ ht _ => ht)).
  intros Δ' h. exact (wfl_conj_impl Σ _ h (fun _ _ _ ht _ => ht)).
Qed.

Lemma cbt_strip_inst {Γ ci p ps mdecl idecl ptm brs} :
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl ptm brs ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl ptm brs.
Proof using Type.
  intro H. refine (cbt_conj_impl Σ _ H _ (fun _ _ _ ht _ => ht)).
  intros Δ' h. exact (wfl_conj_impl Σ _ h (fun _ _ _ ht _ => ht)).
Qed.

(** The [cumul_branches] premise of [cumul_Case].  As in [PCUICRenameTyp.v],
    it cannot go through [All3_map_all]: the third list of the [All3] holds the
    *types* of the branch bodies, which live in the branch contexts, so each is
    instantiated by a different [⇑^#|bcontext br| σ].  Hence the explicit
    [map2]. *)
Lemma cumul_branches_inst {Γ p brs brs' typs Δ σ} :
  All (fun br =>
        ((All_local_env (lift_typing1 inst_conj) (Γ ,,, inst_case_branch_context p br))
         × on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext))%type) brs ->
  All3 (fun br br' ty =>
        (eq_context_upto_names br.(bcontext) br'.(bcontext)
         × ((cumulSpec0 typing Σ (Γ ,,, inst_case_branch_context p br) Conv
               br.(bbody) br'.(bbody) ty)
            × inst_cumul_pred (Γ ,,, inst_case_branch_context p br) Conv
                br.(bbody) br'.(bbody) ty))%type)
       brs brs' typs ->
  wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Γ ->
  cumul_branches (fun Γ' t u A => cumulSpec0 typing Σ Γ' Conv t u A) Δ
    (inst_predicate σ p) (map (inst_branch σ) brs) (map (inst_branch σ) brs')
    (map2 (fun br ty => inst (⇑^#|br.(bcontext)| σ) ty) brs typs).
Proof using wfΣ.
  intros hall h hΔ hσ.
  unfold cumul_branches, cumul_branch.
  induction h as [|br br' ty l l' l'' r rs ih] in hall |- *; [constructor|].
  depelim hall. destruct p0 as [wfbr' hbrof].
  destruct r as [eqb [hbod ihbod]].
  cbn. constructor; [|now apply ih].
  assert (hlenb : #|br.(bcontext)| = #|br'.(bcontext)|) by exact (All2_length eqb).
  assert (hclb : is_closed_context (Γ ,,, inst_case_branch_context p br))
    by exact (wf_local_closed_context (Σ := Σ)
                (wfl_conj_impl Σ _ wfbr' (fun _ _ _ ht _ => ht))).
  assert (hwfb : wf_local Σ (Δ ,,, inst_context σ (inst_case_branch_context p br)))
    by exact (wfl_inst wfbr' hΔ hσ).
  assert (hsubb : Σ ;;; Δ ,,, inst_context σ (inst_case_branch_context p br)
                    ⊢ ⇑^#|inst_case_branch_context p br| σ
                    : Γ ,,, inst_case_branch_context p br)
    by now apply well_subst_app.
  specialize (ihbod _ _ hwfb hsubb hclb).
  rewrite inst_case_branch_context_length in ihbod.
  split; [exact eqb|].
  rewrite (inst_case_branch_context_inst σ p br hbrof).
  cbn. rewrite -hlenb !inst_up_Upn. exact ihbod.
Qed.

(** ** The [cumul_iota_irrel] case, split off as its own lemma

    The exact analogue of [PCUICRenameTyp.cumul_iota_irrel_rename], kept out of
    line for the same reason, its length, and proved by the same route as the
    [cumul_iota_rel] case just above: [csc_inst] and [cbt_inst] for the [tCase]
    side conditions, [case_open_facts_typing] for the openness facts the
    syntactic lemmas ask for, and, for the reduct,
    [Conversion/PCUICInstConv]'s [inst_make_projections_ctx] followed by
    [inst_iota_red].

    [inst_make_projections] is the one lemma this case needs that upstream
    does not have.  It is statable only because the motive of
    [make_projections] carries a [lift0 #|pcontext|]; with that lift in
    place it holds exactly as its renaming twin does, since [inst (up k σ)]
    commutes with [lift0 k] ([inst_lift]), so the projection list, the
    scrutinee and the parameters are instantiated by the same [σ] at every
    depth of the recursion. *)
Lemma cumul_iota_irrel_inst :
  forall Γ pb ci mdecl idecl cdecl indices c p ps brs br s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    inst_typing_pred Γ c
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    is_irrelevant (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T) Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    inst_typing_pred (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    @cumulSpec0 cf typing Σ (Γ ,,, cbty.1) Conv
      (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
    inst_cumul_pred (Γ ,,, cbty.1) Conv
      (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                        p.(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1
                        cbty.1) in
    inst_cumul_pred Γ pb (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
      (mkApps ptm (indices ++ [c])).
Proof.
  intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm isdecl helim
    ht iht hirr hret ihret Hside Hbrty hnthc hnthbr cbty hconv ihconv ci_br
    get_proj Δ σ hΔ hσ hΓ.
  pose proof Hside as Hside0.
  destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  (* openness of the parameters and indices, read off the type of the scrutinee *)
  assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
  { pose proof (type_is_open_term ht) as h.
    move: h. rewrite on_free_vars_mkApps /=. trivial. }
  rewrite forallb_app in hpi. move/andP: hpi => [] hpars hindices.
  destruct (case_open_facts_typing hΓ isdecl hret (csc_strip_inst Hside)
              (cbt_strip_inst Hbrty) hpars)
    as [hpctx hpreturn hbrsf hptm].
  pose proof (nth_error_all hnthbr hbrsf) as hbr.
  move/andP: hbr => [] hbctx hbbody.
  assert (hclbctx : closedn_ctx #|p.(pparams)| br.(bcontext)).
  { rewrite closedn_ctx_on_free_vars.
    now rewrite test_context_k_closed_on_free_vars_ctx in hbctx. }
  (* the data of the 0-th branch *)
  pose proof Hbrty as Hbrty0.
  destruct Hbrty0 as [wf_brs brs_ty].
  apply Forall2_All2 in wf_brs.
  eapply All2i_All2_mix_left in brs_ty; tea.
  pose proof (All2i_nth_error brs_ty hnthc hnthbr) as [hwfbr [halpha [hwfbrctx _]]].
  cbn [Nat.add] in hwfbrctx.
  assert (declc : declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl)
    by (split; tea).
  assert (hcbtylen : #|cbty.1| = #|br.(bcontext)|).
  { rewrite /cbty case_branch_type_fst. exact (case_branch_context_length hwfbr). }
  assert (hcbctxlen : #|cstr_branch_context ci.(ci_ind) mdecl cdecl| = #|cbty.1|).
  { rewrite hcbtylen. symmetry. exact (All2_length halpha). }
  assert (ecdecl : inst_constructor_body mdecl σ cdecl = cdecl).
  { apply inst_closed_constructor_body.
    eapply (declared_constructor_closed (c := (ci.(ci_ind), 0))); tea. }
  assert (epctx : inst_context σ predctx
                = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
    by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
  set (ptm' := it_mkLambda_or_LetIn
                 (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
                 (inst_predicate σ p).(preturn)).
  assert (eptm : ptm.[σ] = ptm').
  { rewrite /ptm /ptm' inst_it_mkLambda_or_LetIn epctx -inst_predicate_preturn.
    rewrite /predctx case_predicate_context_length //. }
  set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl (inst_predicate σ p)
                  (inst_branch σ br) ptm' 0 cdecl).
  assert (ecbty : cbty' = map_pair (inst_context σ) (inst (up #|br.(bcontext)| σ)) cbty).
  { rewrite /cbty' -{1}ecdecl.
    exact (inst_case_branch_type (Σ := Σ) (wfΣ := wfΣ) σ ci 0 mdecl idecl p br cdecl
             declc wfp hwfbr). }
  (* the three components of the goal, each pushed through the substitution *)
  assert (egoal1 : (tCase ci p c brs).[σ]
                 = tCase ci (inst_predicate σ p) c.[σ] (map (inst_branch σ) brs))
    by reflexivity.
  assert (egoal3 : (mkApps ptm (indices ++ [c])).[σ]
                 = mkApps ptm' (map (inst σ) indices ++ [c.[σ]])).
  { rewrite inst_mkApps map_app /= eptm //. }
  assert (hskip : #|skipn 0 (get_proj c)| = context_assumptions br.(bcontext)).
  { rewrite skipn_0 /get_proj.
    exact (make_projections_case_branch_length ci.(ci_ind) mdecl idecl cdecl p br ptm
             ci_br c halpha). }
  assert (egoal2 : (iota_red 0 p (get_proj c) br).[σ]
                 = iota_red 0 (inst_predicate σ p)
                     (List.rev (make_projections ci_br c.[σ]
                        (inst_predicate σ p).(pparams) (inst_predicate σ p).(puinst)
                        (inst_predicate σ p).(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty'.1 cbty'.1))
                     (inst_branch σ br)).
  { rewrite (inst_iota_red σ p 0 (get_proj c) br hskip hclbctx).
    f_equal.
    rewrite /get_proj map_rev.
    rewrite (inst_make_projections_ctx σ ci_br c p.(pparams) p.(puinst) p.(pcontext)
               (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1 hcbctxlen).
    rewrite ecbty //. }
  (* the two substitutions the induction hypotheses are applied at *)
  assert (wfpctx' : wf_local Σ (Δ ,,, inst_context σ predctx))
    by exact (wfl_inst wfpctx hΔ hσ).
  assert (hsubp : Σ ;;; Δ ,,, inst_context σ predctx ⊢ ⇑^#|predctx| σ : Γ ,,, predctx)
    by now apply well_subst_app.
  assert (wfcbty' : wf_local Σ (Δ ,,, inst_context σ cbty.1))
    by exact (wfl_inst hwfbrctx hΔ hσ).
  assert (hsubcbty : Σ ;;; Δ ,,, inst_context σ cbty.1 ⊢ ⇑^#|cbty.1| σ : Γ ,,, cbty.1)
    by now apply well_subst_app.
  assert (hclcbty : is_closed_context (Γ ,,, cbty.1)).
  { pose proof (wfl_conj_impl Σ _ hwfbrctx (fun _ _ _ ht _ => ht)) as hwf.
    exact (wf_local_closed_context hwf). }
  assert (elift : (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))).[⇑^#|cbty.1| σ]
                = lift0 #|cbty.1| (mkApps ptm' (map (inst σ) indices ++ [c.[σ]]))).
  { rewrite -egoal3.
    replace (⇑^#|cbty.1| σ) with (⇑^(#|cbty.1| + 0) σ) by now rewrite Nat.add_0_r.
    rewrite inst_lift. now rewrite (inst_ext _ _ (Upn_0 σ)). }
  rewrite egoal1 egoal2 egoal3.
  eapply cumul_iota_irrel.
  + exact isdecl.
  + exact helim.
  + specialize (iht _ _ hΔ hσ). rewrite inst_mkApps map_app in iht. exact iht.
  + pose proof (is_irrelevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hirr
                  (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)) as hirr'.
    rewrite inst_mkApps map_app in hirr'. exact hirr'.
  + rewrite -epctx.
    cbn. rewrite inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ).
    1: exact (ihret _ _ wfpctx' hsubp).
    rewrite /predctx case_predicate_context_length //.
  + exact (csc_inst isdecl Hside hΔ hσ).
  + exact (cbt_inst isdecl wfp Hbrty hΔ hσ).
  + exact hnthc.
  + rewrite nth_error_map hnthbr //.
  + rewrite -/ptm' -/cbty' ecbty. cbn [map_pair fst snd].
    rewrite -hcbtylen.
    replace #|inst_context σ cbty.1| with #|cbty.1| by (now len).
    rewrite -elift inst_up_Upn.
    exact (ihconv _ _ wfcbty' hsubcbty hclcbty).
  Unshelve. all: exact wfΣ.
Qed.

Lemma typing_cumulSpec0_inst :
  (forall Γ t A, Σ ;;; Γ |- t : A -> inst_typing_pred Γ t A)
  × (forall Γ pb t u A, @cumulSpec0 cf typing Σ Γ pb t u A -> inst_cumul_pred Γ pb t u A).
Proof.
  apply (typing_cumulSpec0_ind Σ inst_typing_pred inst_cumul_pred).

  (* ---------------------------------------------------------------- *)
  (* T1. type_Rel *)
  - intros Γ n decl wfΓ isdecl Δ σ hΔ hσ.
    cbn. eapply hσ.1. eassumption.

  (* T2. type_Sort *)
  - intros Γ s wfΓ hs Δ σ hΔ hσ.
    cbn. constructor; assumption.

  (* T3. type_Prod *)
  - intros Γ na A B s1 s2 X hB ihB Δ σ hΔ hσ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] s1))
      by exact (lt_inst (j := j_vass_s na A s1) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na A.[σ]))
      by (constructor; [exact hΔ|eapply lift_sorting_forget_univ, HA]).
    sigma. econstructor; tea.
    eapply ihB; [exact wfext|now eapply well_subst_Up].

  (* T4. type_Lambda *)
  - intros Γ na A t B X ht iht Δ σ hΔ hσ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass na A.[σ]))
      by exact (lt_inst (j := j_vass na A) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    sigma. econstructor; tea.
    eapply iht; [exact wfext|now eapply well_subst_Up].

  (* T5. type_LetIn *)
  - intros Γ na b B t A X ht iht Δ σ hΔ hσ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vdef na b.[σ] B.[σ]))
      by exact (lt_inst (j := j_vdef na b B) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vdef na b.[σ] B.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    sigma. econstructor; tea.
    eapply iht; [exact wfext|now eapply well_subst_Up'].

  (* T6. type_App *)
  - intros Γ t na A B s u hty ihty ht iht hu ihu Δ σ hΔ hσ.
    cbn. rewrite subst10_inst. eapply type_App.
    + specialize (ihty _ _ hΔ hσ). cbn in ihty.
      eapply meta_conv_term; [exact ihty|]. now rewrite up_Up.
    + specialize (iht _ _ hΔ hσ). cbn in iht.
      eapply meta_conv; [exact iht|]. cbn. now rewrite up_Up.
    + now eapply ihu.

  (* T7. type_Const *)
  - intros Γ cst u decl wfΓ isdecl hcons Δ σ hΔ hσ.
    cbn. eapply meta_conv.
    + constructor; eassumption.
    + rewrite inst_closed0. 2: reflexivity.
      rewrite closedn_subst_instance.
      eapply declared_constant_closed_type; eassumption.

  (* T8. type_Ind *)
  - intros Γ ind u mdecl idecl wfΓ isdecl hcons Δ σ hΔ hσ.
    cbn. eapply meta_conv.
    + econstructor; eassumption.
    + rewrite inst_closed0. 2: reflexivity.
      rewrite closedn_subst_instance.
      eapply declared_inductive_closed_type; eassumption.

  (* T9. type_Construct *)
  - intros Γ ind i u mdecl idecl cdecl wfΓ isdecl hcons Δ σ hΔ hσ.
    cbn. eapply meta_conv.
    + econstructor; eassumption.
    + rewrite inst_closed0. 2: reflexivity.
      eapply declared_constructor_closed_type; eassumption.

  (* T10. type_Case *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret Hc IHc
      Hside Hbrty Δ σ hΔ hσ.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
      by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (wfpctx' : wf_local Σ (Δ ,,, inst_context σ predctx))
      by exact (wfl_inst wfpctx hΔ hσ).
    assert (hsubp : Σ ;;; Δ ,,, inst_context σ predctx ⊢ ⇑^#|predctx| σ : Γ ,,, predctx)
      by now apply well_subst_app.
    simpl.
    rewrite inst_mkApps.
    rewrite map_app. simpl.
    rewrite inst_it_mkLambda_or_LetIn.
    relativize #|predctx|.
    2: rewrite /predctx case_predicate_context_length //.
    erewrite inst_predicate_preturn.
    rewrite epctx.
    eapply type_Case.
    + exact isdecl.
    + rewrite -epctx.
      cbn. rewrite inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ).
      1: exact (IHpret _ _ wfpctx' hsubp).
      rewrite /predctx case_predicate_context_length //.
    + specialize (IHc _ _ hΔ hσ). rewrite inst_mkApps map_app in IHc. exact IHc.
    + exact (csc_inst isdecl Hside hΔ hσ).
    + exact (cbt_inst isdecl wfp Hbrty hΔ hσ).

  (* T11. type_Proj *)
  - intros Γ pr c u mdecl idecl cdecl pdecl args sp isdecl hc ihc e hs ihs
      Δ σ hΔ hσ.
    (* the conclusion type commutes with the substitution; the rule's sort
       premise is transported by the same equation *)
    assert (e0 : (subst0 (c :: List.rev args) (proj_type pdecl)@[u]).[σ]
               = subst0 (c.[σ] :: List.rev (map (inst σ) args))
                   (proj_type pdecl)@[u]).
    { rewrite inst_subst0. cbn. rewrite map_rev. f_equal.
      rewrite inst_closed. 2: reflexivity.
      rewrite closedn_subst_instance.
      eapply declared_projection_closed_type in isdecl.
      rewrite List.length_rev. rewrite e. assumption. }
    cbn. eapply meta_conv.
    + econstructor.
      * eassumption.
      * eapply meta_conv.
        -- eapply ihc; tea.
        -- rewrite inst_mkApps. reflexivity.
      * rewrite length_map. assumption.
      * specialize (ihs _ _ hΔ hσ). cbn in ihs. rewrite e0 in ihs. exact ihs.
    + exact (eq_sym e0).

  (* T12. type_Fix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix Δ σ hΔ hσ.
    assert (wffc : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix)))
      by exact (wfl_inst wffixctx hΔ hσ).
    assert (hsubf : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                      ⊢ up #|mfix| σ : Γ ,,, fix_context mfix).
    { rewrite -(fix_context_length mfix).
      eapply (well_subst_app_up (Δ' := fix_context mfix)); tea. }
    cbn. eapply meta_conv.
    + eapply type_Fix.
      * exact hΔ.
      * now eapply fix_guard_inst.
      * rewrite nth_error_map hdecl //.
      * exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
                 (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
      * apply All_map. eapply All_impl; [exact hmfixb|].
        intros x Hx. unfold on_def_body in *.
        rewrite fix_context_length length_map /=. rewrite inst_fix_context_up.
        relativize (lift0 _ _).
        1: exact (lt_inst Hx wffc hsubf).
        len. rewrite lift0_inst. now sigma.
      * now eapply inst_wf_fixpoint.
    + reflexivity.

  (* T13. type_CoFix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wfcofix Δ σ hΔ hσ.
    assert (wffc : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix)))
      by exact (wfl_inst wffixctx hΔ hσ).
    assert (hsubf : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                      ⊢ up #|mfix| σ : Γ ,,, fix_context mfix).
    { rewrite -(fix_context_length mfix).
      eapply (well_subst_app_up (Δ' := fix_context mfix)); tea. }
    cbn. eapply meta_conv.
    + eapply type_CoFix.
      * exact hΔ.
      * now eapply cofix_guard_inst.
      * rewrite nth_error_map hdecl //.
      * exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
                 (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
      * apply All_map. eapply All_impl; [exact hmfixb|].
        intros x Hx. unfold on_def_body in *.
        rewrite fix_context_length length_map /=. rewrite inst_fix_context_up.
        relativize (lift0 _ _).
        1: exact (lt_inst Hx wffc hsubf).
        len. rewrite lift0_inst. now sigma.
      * now eapply inst_wf_cofixpoint.
    + reflexivity.

  (* T14. type_Cumul *)
  - intros Γ t A B s ht iht hB ihB cum icum Δ σ hΔ hσ.
    eapply type_Cumul.
    + eapply iht; tea.
    + exact (ihB _ _ hΔ hσ).
    + exact (icum _ _ hΔ hσ (wf_local_closed_context (typing_wf_local ht))).

  (* ---------------------------------------------------------------- *)
  (* C1. cumul_Trans *)
  - intros Γ pb t u v A hclΓ c1 ic1 c2 ic2 Δ σ hΔ hσ hΓ.
    eapply cumul_Trans.
    + exact (wf_local_closed_context (Σ := Σ) hΔ).
    + exact (ic1 _ _ hΔ hσ hΓ).
    + exact (ic2 _ _ hΔ hσ hΓ).

  (* C2. cumul_Sym *)
  - intros Γ pb t u A c ic Δ σ hΔ hσ hΓ.
    eapply cumul_Sym. exact (ic _ _ hΔ hσ hΓ).

  (* C3. cumul_Refl *)
  - intros Γ pb t A ht iht Δ σ hΔ hσ hΓ.
    eapply cumul_Refl. exact (iht _ _ hΔ hσ).

  (* C4. cumul_Cumul *)
  - intros Γ pb t u A B s c1 ic1 hB ihB c2 ic2 Δ σ hΔ hσ hΓ.
    eapply cumul_Cumul.
    + exact (ic1 _ _ hΔ hσ hΓ).
    + exact (ihB _ _ hΔ hσ).
    + exact (ic2 _ _ hΔ hσ hΓ).

  (* C5. cumul_Ind.  Bare rule: the type is closed, so the substitution
     leaves it alone, exactly as at [cumul_Const] below. *)
  - intros Γ pb i u u' mdecl idecl wfΓ hdecl cu cu' hcmp Δ σ hΔ hσ hΓ.
    assert (e : (ind_type idecl)@[u].[σ] = (ind_type idecl)@[u]).
    { rewrite inst_closed0 //. rewrite closedn_subst_instance.
      eapply declared_inductive_closed_type; eassumption. }
    cbn. rewrite e. eapply cumul_Ind; tea.

  (* C6. cumul_Construct *)
  - intros Γ pb i k u u' mdecl idecl cdecl wfΓ hdecl cu cu' hcmp Δ σ hΔ hσ hΓ.
    assert (e : (type_of_constructor mdecl cdecl (i, k) u).[σ]
                = type_of_constructor mdecl cdecl (i, k) u).
    { rewrite inst_closed0 //.
      eapply declared_constructor_closed_type; eassumption. }
    cbn. rewrite e. eapply cumul_Construct; tea.

  (* C7. cumul_Sort *)
  - intros Γ pb s s' wfΓ hs hs' hcmp Δ σ hΔ hσ hΓ.
    cbn. eapply cumul_Sort; tea.

  (* C8. cumul_Const *)
  - intros Γ pb c decl u u' wfΓ hdecl cu cu' hcmp Δ σ hΔ hσ hΓ.
    assert (e : (cst_type decl)@[u].[σ] = (cst_type decl)@[u]).
    { rewrite inst_closed0 //. rewrite closedn_subst_instance.
      eapply declared_constant_closed_type; eassumption. }
    cbn. rewrite e. eapply cumul_Const; tea.

  (* C9. cumul_App *)
  - intros Γ pb t t' u u' na A B s hprod ihprod c1 ic1 c2 ic2 Δ σ hΔ hσ hΓ.
    specialize (ihprod _ _ hΔ hσ). cbn in ihprod. rewrite inst_up_Up in ihprod.
    specialize (ic1 _ _ hΔ hσ hΓ). cbn in ic1. rewrite inst_up_Up in ic1.
    cbn. rewrite subst10_inst. eapply cumul_App; tea.
    exact (ic2 _ _ hΔ hσ hΓ).

  (* C10. cumul_Lambda *)
  - intros Γ pb na na' ty ty' codom s s2 t t' eqna X c1 ic1 hcod ihcod c2 ic2
           Δ σ hΔ hσ hΓ.
    destruct (cumulSpec0_is_open hΓ c1) as [hty [hty' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na ty))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na ty.[σ] s))
      by exact (lt_inst (j := j_vass_s na ty s) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na ty.[σ]))
      by (constructor; [exact hΔ|eapply lift_sorting_forget_univ, HA]).
    cbn. rewrite !inst_up_Up. eapply cumul_Lambda; tea.
    + exact (ic1 _ _ hΔ hσ hΓ).
    + eapply ihcod; [exact wfext|now eapply well_subst_Up].
    + eapply ic2; [exact wfext|now eapply well_subst_Up|exact hΓ'].

  (* C11. cumul_Prod *)
  - intros Γ pb na na' a a' b b' s1 s2 eqna X c1 ic1 c2 ic2 Δ σ hΔ hσ hΓ.
    destruct (cumulSpec0_is_open hΓ c1) as [ha [ha' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na a))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na a.[σ] s1))
      by exact (lt_inst (j := j_vass_s na a s1) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na a.[σ]))
      by (constructor; [exact hΔ|eapply lift_sorting_forget_univ, HA]).
    cbn. rewrite !inst_up_Up. eapply cumul_Prod; tea.
    + exact (ic1 _ _ hΔ hσ hΓ).
    + eapply ic2; [exact wfext|now eapply well_subst_Up|exact hΓ'].

  (* C12. cumul_LetIn *)
  - intros Γ pb na na' t t' ty ty' codom s s2 u u' eqna X c1 ic1 c2 ic2
           hcod ihcod c3 ic3 Δ σ hΔ hσ hΓ.
    destruct (cumulSpec0_is_open hΓ c1) as [ht [ht' hty]].
    assert (hΓ' : is_closed_context (Γ ,, vdef na t ty))
      by now apply on_free_vars_ctx_snoc_def.
    assert (HA : lift_typing0 (typing Σ Δ)
                   (Judge (Some t.[σ]) ty.[σ] (Some s) (Some na.(binder_relevance))))
      by exact (lt_inst (j := Judge (Some t) ty (Some s) (Some na.(binder_relevance))) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vdef na t.[σ] ty.[σ]))
      by (constructor; [exact hΔ|eapply lift_sorting_forget_univ, HA]).
    cbn. rewrite !inst_up_Up. eapply cumul_LetIn; tea.
    + exact (ic1 _ _ hΔ hσ hΓ).
    + exact (ic2 _ _ hΔ hσ hΓ).
    + eapply ihcod; [exact wfext|now eapply well_subst_Up'].
    + eapply ic3; [exact wfext|now eapply well_subst_Up'|exact hΓ'].

  (* C13. cumul_Case *)
  - intros Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' isdecl
      hret ihret Hside Hbrty hret' ihret' Hside' Hbrty'
      hp hcc ihcc hbrs Δ σ hΔ hσ hΓ.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    pose proof Hside' as Hside0'.
    destruct Hside0'
      as [eq_npars' wfp2 cup2 wfpctx2 conv_pctx2 isallowed2 Her2 ind_inst2 iscof2].
    pose proof Hbrty as Hbrty0.
    destruct Hbrty0 as [wfbrs Hbrs].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    unfold ptm' in *. unfold predctx' in *. clear ptm' predctx'.
    assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
      by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
    assert (epctx2 : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p')
                   = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p'))
      by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp2).
    assert (hpeq : case_predicate_context ci.(ci_ind) mdecl idecl p
                 = PCUICCases.inst_case_predicate_context p)
      by exact (case_predicate_context_eq conv_pctx).
    destruct (cumulSpec0_is_open hΓ hcc) as [hcopen [hc'open hind]].
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { move: hind. rewrite on_free_vars_mkApps /=. trivial. }
    rewrite forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts_typing hΓ isdecl hret (csc_strip_inst Hside)
                (cbt_strip_inst Hbrty) hpars)
      as [hpctx hpreturn hbrsf hptm].
    assert (hpctxof : on_free_vars_ctx (closedP #|p.(pparams)| xpredT) p.(pcontext)).
    { now rewrite test_context_k_closed_on_free_vars_ctx in hpctx. }
    assert (Allbr : All (fun br =>
              ((All_local_env (lift_typing1
                  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × inst_typing_pred Γ' t T)%type))
                  (Γ ,,, inst_case_branch_context p br))
               × on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext))%type) brs).
    { eapply All_prod.
      - eapply All2i_All_right; [exact Hbrs|].
        intros i cdecl br (eqbctx & wfbrctx & _ & _).
        rewrite -(case_branch_context_eq (p := p) eqbctx).
        exact wfbrctx.
      - eapply All_impl; [exact hbrsf|].
        intros br h. move/andP: h => [] h1 _.
        now rewrite test_context_k_closed_on_free_vars_ctx in h1. }
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (wfpctx' : wf_local Σ (Δ ,,, inst_context σ predctx))
      by exact (wfl_inst wfpctx hΔ hσ).
    assert (hsubp : Σ ;;; Δ ,,, inst_context σ predctx ⊢ ⇑^#|predctx| σ : Γ ,,, predctx)
      by now apply well_subst_app.
    (* the same two facts at the MIRROR predicate [p'] *)
    set (predctx2 := case_predicate_context ci.(ci_ind) mdecl idecl p') in *.
    assert (wfpctx2' : wf_local Σ (Δ ,,, inst_context σ predctx2))
      by exact (wfl_inst wfpctx2 hΔ hσ).
    assert (hsubp2 : Σ ;;; Δ ,,, inst_context σ predctx2 ⊢ ⇑^#|predctx2| σ
                       : Γ ,,, predctx2)
      by now apply well_subst_app.
    simpl.
    rewrite inst_mkApps.
    rewrite map_app. simpl.
    rewrite inst_it_mkLambda_or_LetIn.
    relativize #|predctx|.
    2: rewrite /predctx case_predicate_context_length //.
    erewrite inst_predicate_preturn.
    rewrite epctx.
    eapply cumul_Case.
    + exact isdecl.
    + rewrite -epctx.
      cbn. rewrite inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ).
      1: exact (ihret _ _ wfpctx' hsubp).
      rewrite /predctx case_predicate_context_length //.
    + exact (csc_inst isdecl Hside hΔ hσ).
    + exact (cbt_inst isdecl wfp Hbrty hΔ hσ).
    + (* the [p'] mirror of the return type judgement *)
      rewrite -epctx2.
      cbn. rewrite inst_up_Upn. relativize (⇑^#|p'.(pcontext)| σ).
      1: exact (ihret' _ _ wfpctx2' hsubp2).
      rewrite /predctx2 case_predicate_context_length //.
    + exact (csc_inst isdecl Hside' hΔ hσ).
    + exact (cbt_inst isdecl wfp2 Hbrty' hΔ hσ).
    + (* cumul_predicate *)
      destruct hp as [hpars3 [huniv [hpctxeq [hpret ihpret]]]].
      assert (hlenp : #|p.(pcontext)| = #|p'.(pcontext)|) by exact (All2_length hpctxeq).
      refine (_, (huniv, (hpctxeq, _))).
      * exact (all3_cumul_conj_map Σ _ (Δ := Δ) (Q := fun Δ' => cumulSpec0 typing Σ Δ' Conv)
                 hpars3 (fun t u A _ hc => hc _ _ hΔ hσ hΓ)).
      * assert (wficp : All_local_env (lift_typing1
                  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × inst_typing_pred Γ' t T)%type))
                  (Γ ,,, PCUICCases.inst_case_predicate_context p))
          by (rewrite -hpeq; exact wfpctx).
        assert (hcl2 : is_closed_context (Γ ,,, PCUICCases.inst_case_predicate_context p))
          by exact (wf_local_closed_context (Σ := Σ)
                      (wfl_conj_impl Σ _ wficp (fun _ _ _ ht _ => ht))).
        assert (wf2 : wf_local Σ
                  (Δ ,,, inst_context σ (PCUICCases.inst_case_predicate_context p)))
          by exact (wfl_inst wficp hΔ hσ).
        assert (hsub2 : Σ ;;; Δ ,,, inst_context σ (PCUICCases.inst_case_predicate_context p)
                          ⊢ ⇑^#|PCUICCases.inst_case_predicate_context p| σ
                          : Γ ,,, PCUICCases.inst_case_predicate_context p)
          by now apply well_subst_app.
        specialize (ihpret _ _ wf2 hsub2 hcl2).
        rewrite inst_case_predicate_context_length in ihpret.
        rewrite (inst_case_predicate_context_inst σ p hpctxof).
        cbn. rewrite -hlenp !inst_up_Upn. exact ihpret.
    + specialize (ihcc _ _ hΔ hσ hΓ). rewrite inst_mkApps map_app in ihcc. exact ihcc.
    + (* cumul_branches *)
      exact (cumul_branches_inst Allbr hbrs hΔ hσ).

  (* C14. cumul_Proj *)
  - intros Γ pb pr c c' u mdecl idecl cdecl pdecl args sp isdecl hlen hps ihps
      cc icc Δ σ hΔ hσ hΓ.
    cbn.
    assert (e : (subst0 (c :: List.rev args) (proj_type pdecl)@[u]).[σ]
              = subst0 (c.[σ] :: List.rev (map (inst σ) args)) (proj_type pdecl)@[u]).
    { rewrite inst_subst0. cbn. rewrite map_rev. f_equal.
      rewrite inst_closed. 2: reflexivity.
      rewrite closedn_subst_instance.
      eapply declared_projection_closed_type in isdecl.
      rewrite List.length_rev. rewrite hlen. assumption. }
    rewrite e. eapply cumul_Proj; tea.
    + rewrite length_map. assumption.
    + (* the conclusion type's sort, transported exactly as the conclusion
         type itself is *)
      specialize (ihps _ _ hΔ hσ). rewrite e in ihps. exact ihps.
    + specialize (icc _ _ hΔ hσ hΓ). now rewrite inst_mkApps in icc.

  (* C15. cumul_Fix *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf Δ σ hΔ hσ hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hmf)).
    assert (hdtype : All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) mfix).
    { eapply All_impl; [exact hty1|]. intros d hd.
      destruct hd as [_ (s & hs & _)]. exact (subject_is_open_term hs.1). }
    assert (hfc : is_closed_context (Γ ,,, fix_context mfix))
      by exact (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype).
    assert (wffc : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix)))
      by exact (wfl_inst wfc1 hΔ hσ).
    assert (hsubf : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                      ⊢ up #|mfix| σ : Γ ,,, fix_context mfix).
    { rewrite -(fix_context_length mfix).
      eapply (well_subst_app_up (Δ' := fix_context mfix)); tea. }
    assert (wffc' : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix')))
      by exact (wfl_inst wfc2 hΔ hσ).
    assert (hsubf' : Σ ;;; Δ ,,, inst_context σ (fix_context mfix')
                       ⊢ up #|mfix'| σ : Γ ,,, fix_context mfix').
    { rewrite -(fix_context_length mfix').
      eapply (well_subst_app_up (Δ' := fix_context mfix')); tea. }
    cbn. change ((dtype decl).[σ])
      with (dtype (map_def (inst σ) (inst (up #|mfix| σ)) decl)).
    eapply cumul_Fix.
    + rewrite nth_error_map hnth //.
    + exact hΔ.
    + now eapply fix_guard_inst.
    + now eapply fix_guard_inst.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty1
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod1|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=. rewrite inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lt_inst Hx wffc hsubf).
      len. rewrite lift0_inst. now sigma.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty2
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod2|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=. rewrite inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lt_inst Hx wffc' hsubf').
      len. rewrite lift0_inst. now sigma.
    + now eapply inst_wf_fixpoint.
    + now eapply inst_wf_fixpoint.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All2_impl; [exact hmf|].
      cbn. intros d d' [s [[cty icty] [[cbod icbod] [hrarg hname]]]].
      exists s. repeat split.
      * exact (icty _ _ hΔ hσ hΓ).
      * rewrite hlen inst_fix_context_up.
        assert (hsubf2 : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                           ⊢ ⇑^#|fix_context mfix| σ : Γ ,,, fix_context mfix)
          by now apply well_subst_app.
        specialize (icbod _ _ wffc hsubf2 hfc).
        rewrite fix_context_length in icbod.
        relativize (lift0 _ _); [rewrite !inst_up_Upn; exact icbod|].
        len. rewrite lift0_inst. now sigma.
      * exact hrarg.
      * exact hname.

  (* C16. cumul_CoFix *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf Δ σ hΔ hσ hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hmf)).
    assert (hdtype : All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) mfix).
    { eapply All_impl; [exact hty1|]. intros d hd.
      destruct hd as [_ (s & hs & _)]. exact (subject_is_open_term hs.1). }
    assert (hfc : is_closed_context (Γ ,,, fix_context mfix))
      by exact (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype).
    assert (wffc : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix)))
      by exact (wfl_inst wfc1 hΔ hσ).
    assert (hsubf : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                      ⊢ up #|mfix| σ : Γ ,,, fix_context mfix).
    { rewrite -(fix_context_length mfix).
      eapply (well_subst_app_up (Δ' := fix_context mfix)); tea. }
    assert (wffc' : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix')))
      by exact (wfl_inst wfc2 hΔ hσ).
    assert (hsubf' : Σ ;;; Δ ,,, inst_context σ (fix_context mfix')
                       ⊢ up #|mfix'| σ : Γ ,,, fix_context mfix').
    { rewrite -(fix_context_length mfix').
      eapply (well_subst_app_up (Δ' := fix_context mfix')); tea. }
    cbn. change ((dtype decl).[σ])
      with (dtype (map_def (inst σ) (inst (up #|mfix| σ)) decl)).
    eapply cumul_CoFix.
    + rewrite nth_error_map hnth //.
    + exact hΔ.
    + now eapply cofix_guard_inst.
    + now eapply cofix_guard_inst.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty1
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod1|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=. rewrite inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lt_inst Hx wffc hsubf).
      len. rewrite lift0_inst. now sigma.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty2
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod2|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=. rewrite inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lt_inst Hx wffc' hsubf').
      len. rewrite lift0_inst. now sigma.
    + now eapply inst_wf_cofixpoint.
    + now eapply inst_wf_cofixpoint.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All2_impl; [exact hmf|].
      cbn. intros d d' [s [[cty icty] [[cbod icbod] [hrarg hname]]]].
      exists s. repeat split.
      * exact (icty _ _ hΔ hσ hΓ).
      * rewrite hlen inst_fix_context_up.
        assert (hsubf2 : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                           ⊢ ⇑^#|fix_context mfix| σ : Γ ,,, fix_context mfix)
          by now apply well_subst_app.
        specialize (icbod _ _ wffc hsubf2 hfc).
        rewrite fix_context_length in icbod.
        relativize (lift0 _ _); [rewrite !inst_up_Upn; exact icbod|].
        len. rewrite lift0_inst. now sigma.
      * exact hrarg.
      * exact hname.

  (* C17. cumul_beta *)
  - intros Γ pb na A t a B sB X ht iht hB ihB ha iha Δ σ hΔ hσ hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass na A.[σ]))
      by exact (lt_inst (j := j_vass na A) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rewrite !subst10_inst !inst_up_Up. eapply cumul_beta; tea.
    + eapply iht; [exact wfext|now eapply well_subst_Up].
    + eapply ihB; [exact wfext|now eapply well_subst_Up].
    + exact (iha _ _ hΔ hσ).

  (* C18. cumul_zeta *)
  - intros Γ pb na A t a B sB X ht iht hB ihB Δ σ hΔ hσ hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vdef na a.[σ] A.[σ]))
      by exact (lt_inst (j := j_vdef na a A) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vdef na a.[σ] A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rewrite !subst10_inst !inst_up_Up. eapply cumul_zeta; tea.
    + eapply iht; [exact wfext|now eapply well_subst_Up'].
    + eapply ihB; [exact wfext|now eapply well_subst_Up'].

  (* C19. cumul_rel *)
  - intros Γ pb i body decl wfΓ hnth hbody Δ σ hΔ hσ hΓ.
    destruct hσ as [tyσ usσ].
    specialize (usσ _ _ hnth) as h1.
    specialize (h1 _ hbody) as [[x' [decl' [hrel [hnth' [hbo htyp]]]]]|hexp].
    + (* the substitution sends [i] to a variable, which is let-bound in Δ *)
      destruct (decl_body decl') as [body'|] eqn:hdecl => //=.
      cbn in hbo. injection hbo as hb.
      assert (e1 : (lift0 (S i) decl.(decl_type)).[σ] = lift0 (S x') decl'.(decl_type)).
      { rewrite lift0_inst inst_assoc -htyp. now rewrite rename_inst lift0_inst. }
      assert (e2 : (lift0 (S i) body).[σ] = lift0 (S x') body').
      { rewrite lift0_inst inst_assoc -hb. now rewrite rename_inst lift0_inst. }
      cbn. rewrite hrel e1 e2.
      eapply cumul_rel; tea.
    + (* the substitution expands the let-binding *)
      assert (e2 : (lift0 (S i) body).[σ] = (tRel i).[σ]).
      { cbn. rewrite hexp lift0_inst. now rewrite inst_assoc. }
      rewrite e2. eapply cumul_Refl.
      specialize (tyσ _ _ hnth). cbn in tyσ |- *. exact tyσ.

  (* C20. cumul_iota_rel *)
  - intros Γ pb ci mdecl idecl cnum u args p ps brs br indices predctx ptm isdecl
      ht iht hrel hret ihret Hside Hbrty hnth hlen Δ σ hΔ hσ hΓ.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
      by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { pose proof (type_is_open_term ht) as h.
      move: h. rewrite on_free_vars_mkApps /=. trivial. }
    rewrite forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts_typing hΓ isdecl hret (csc_strip_inst Hside)
                (cbt_strip_inst Hbrty) hpars)
      as [hpctx hpreturn hbrsf hptm].
    pose proof (nth_error_all hnth hbrsf) as hbr.
    move/andP: hbr => [] hbctx hbbody.
    assert (hclbctx : closedn_ctx #|p.(pparams)| br.(bcontext)).
    { rewrite closedn_ctx_on_free_vars.
      now rewrite test_context_k_closed_on_free_vars_ctx in hbctx. }
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (wfpctx' : wf_local Σ (Δ ,,, inst_context σ predctx))
      by exact (wfl_inst wfpctx hΔ hσ).
    assert (hsubp : Σ ;;; Δ ,,, inst_context σ predctx ⊢ ⇑^#|predctx| σ : Γ ,,, predctx)
      by now apply well_subst_app.
    simpl.
    rewrite !inst_mkApps.
    rewrite map_app. simpl.
    rewrite inst_it_mkLambda_or_LetIn.
    relativize #|predctx|.
    2: rewrite /predctx case_predicate_context_length //.
    erewrite inst_predicate_preturn.
    rewrite epctx.
    assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext))
      by (rewrite length_skipn hlen; lia).
    rewrite (inst_iota_red σ p ci.(ci_npar) args br hskip hclbctx).
    rewrite inst_mkApps /=.
    eapply cumul_iota_rel.
    + exact isdecl.
    + specialize (iht _ _ hΔ hσ). rewrite !inst_mkApps map_app in iht. exact iht.
    + pose proof (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
                    (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)) as hr'.
      rewrite inst_mkApps map_app in hr'. exact hr'.
    + rewrite -epctx.
      cbn. rewrite inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ).
      1: exact (ihret _ _ wfpctx' hsubp).
      rewrite /predctx case_predicate_context_length //.
    + exact (csc_inst isdecl Hside hΔ hσ).
    + exact (cbt_inst isdecl wfp Hbrty hΔ hσ).
    + rewrite nth_error_map hnth //.
    + cbn. len.

  (* C21. cumul_iota_irrel: proved above as [cumul_iota_irrel_inst], kept out
     of line only because of its length. *)
  - exact cumul_iota_irrel_inst.

  (* C22. cumul_fix *)
  - intros Γ pb mfix idx args narg fn arg Targ T ht iht hunf hcstr hnth
      harg iharg hrel Δ σ hΔ hσ hΓ.
    rewrite !inst_mkApps /=.
    eapply cumul_fix.
    + specialize (iht _ _ hΔ hσ). now rewrite inst_mkApps in iht.
    + now eapply inst_unfold_fix.
    + now apply is_constructor_inst.
    + rewrite nth_error_map hnth //.
    + exact (iharg _ _ hΔ hσ).
    + exact (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).

  (* C23. cumul_cofix_case *)
  - intros Γ pb ip p mfix idx args narg fn brs T ht iht hunf Δ σ hΔ hσ hΓ.
    cbn. rewrite !inst_mkApps /=.
    eapply cumul_cofix_case.
    + specialize (iht _ _ hΔ hσ). cbn in iht. now rewrite inst_mkApps in iht.
    + now eapply inst_unfold_cofix.

  (* C24. cumul_cofix_proj *)
  - intros Γ pb pr mfix idx args narg fn T ht iht hunf Δ σ hΔ hσ hΓ.
    cbn. rewrite !inst_mkApps /=.
    eapply cumul_cofix_proj.
    + specialize (iht _ _ hΔ hσ). cbn in iht. now rewrite inst_mkApps in iht.
    + now eapply inst_unfold_cofix.

  (* C25. cumul_delta *)
  - intros Γ pb c decl body isdecl u ht iht hbody Δ σ hΔ hσ hΓ.
    assert (ety : (cst_type decl)@[u].[σ] = (cst_type decl)@[u]).
    { rewrite inst_closed0 //. rewrite closedn_subst_instance.
      eapply declared_constant_closed_type; eassumption. }
    assert (ebo : body@[u].[σ] = body@[u]).
    { rewrite inst_closed0 //. rewrite closedn_subst_instance.
      eapply declared_constant_closed_body; eassumption. }
    cbn. rewrite ety ebo. eapply cumul_delta; tea.
    specialize (iht _ _ hΔ hσ). cbn in iht. now rewrite ety in iht.

  (* C26. cumul_proj *)
  - intros Γ pb pr args u arg T ht iht hnth Δ σ hΔ hσ hΓ.
    cbn. rewrite !inst_mkApps /=.
    eapply cumul_proj.
    + specialize (iht _ _ hΔ hσ). cbn in iht. now rewrite inst_mkApps in iht.
    + rewrite nth_error_map hnth //.

  (* C27. cumul_PI *)
  - intros Γ pb t u A ht iht hu ihu hirr Δ σ hΔ hσ hΓ.
    eapply cumul_PI.
    + exact (iht _ _ hΔ hσ).
    + exact (ihu _ _ hΔ hσ).
    + exact (is_irrelevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hirr
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).

  (* C28. cumul_η_fun *)
  - intros Γ pb na t u A B X ht iht hu ihu c ic Δ σ hΔ hσ hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass na A.[σ]))
      by exact (lt_inst (j := j_vass na A) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    assert (hAB : is_open_term Γ (tProd na A B)) by exact (type_is_open_term ht).
    cbn in hAB. move/andP: hAB => [] hA hB.
    assert (hΓ' : is_closed_context (Γ ,, vass na A))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (elift : forall v, (lift0 1 v).[⇑ σ] = lift0 1 v.[σ]).
    { intro v. now sigma. }
    cbn. rewrite !inst_up_Up. eapply cumul_η_fun; tea.
    + specialize (iht _ _ hΔ hσ). cbn in iht. rewrite inst_up_Up in iht. exact iht.
    + specialize (ihu _ _ hΔ hσ). cbn in ihu. rewrite inst_up_Up in ihu. exact ihu.
    + specialize (ic _ _ wfext (well_subst_Up wfext hσ) hΓ').
      cbn in ic. rewrite !elift in ic. exact ic.

  (* C29. cumul_η_record *)
  - intros Γ pb t u pr mdecl idecl cdecl pdecl univ args isdecl ind ht iht hu ihu
      nargs build_record get_proj c ic Δ σ hΔ hσ hΓ.
    rewrite inst_mkApps /=.
    eapply cumul_η_record; tea.
    + specialize (iht _ _ hΔ hσ). rewrite inst_mkApps /= in iht. exact iht.
    + specialize (ihu _ _ hΔ hσ). rewrite inst_mkApps /= in ihu. exact ihu.
    + specialize (ic _ _ hΔ hσ hΓ).
      rewrite !inst_mkApps !map_app !map_mapi /= in ic. exact ic.
  Unshelve. all: exact wfΣ.
Qed.

(** ** The convenient corollaries *)

Lemma type_inst {Γ Δ σ t A} :
  wf_local Σ Δ ->
  Σ ;;; Δ ⊢ σ : Γ ->
  Σ ;;; Γ |- t : A ->
  Σ ;;; Δ |- t.[σ] : A.[σ].
Proof using wfΣ.
  intros hΔ hσ h. exact (fst typing_cumulSpec0_inst _ _ _ h _ _ hΔ hσ).
Qed.

Lemma cumulSpec0_inst {Γ Δ σ pb t u A} :
  wf_local Σ Δ ->
  Σ ;;; Δ ⊢ σ : Γ ->
  is_closed_context Γ ->
  @cumulSpec0 cf typing Σ Γ pb t u A ->
  @cumulSpec0 cf typing Σ Δ pb t.[σ] u.[σ] A.[σ].
Proof using wfΣ.
  intros hΔ hσ hΓ h. exact (snd typing_cumulSpec0_inst _ _ _ _ _ h _ _ hΔ hσ hΓ).
Qed.

End InstTyping.
