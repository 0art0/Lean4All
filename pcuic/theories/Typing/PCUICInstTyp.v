(* Distributed under the terms of the MIT license. *)
(** Simultaneous instantiation of typing and typed conversion. The induction
   uses [well_subst] to type substituted variables and tracks context
   closedness for the syntactic lemmas. The irrelevant-iota case is factored
   into [conv_iota_irrel_inst]. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICNatLiteralConversionSyntax.
From MetaRocq.PCUIC Require Import PCUICStringShape.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases PCUICInduction
  PCUICLiftSubst PCUICUnivSubst
  (* [PCUICReduction] is NOT imported: the untyped reduction theory is not part
     of this branch, and nothing here needs it. *)
  PCUICTyping PCUICGlobalEnv PCUICClosed PCUICEquality
  PCUICRenameDef PCUICInstDef
  PCUICSigmaCalculus PCUICOnFreeVars PCUICOnFreeVarsConv PCUICGuardSpecification PCUICFixObligationSubst
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnvConv PCUICWeakeningEnvTyp PCUICClosedConv PCUICClosedTyp
  PCUICRenameConv PCUICInstConv PCUICOnFreeVarsSpec
  PCUICRenameTyp PCUICWeakeningConv PCUICWeakeningTyp.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Set Equations With UIP.

Open Scope sigma_scope.
Set Keyed Unification.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(* ========================================================================= *)
(** * The four [well_subst] lemmas deferred by [Conversion/PCUICInstConv.v]   *)
(* ========================================================================= *)

Section WellSubst.
Context `{cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.

Lemma well_subst_Up {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Δ σ na sA A} :
  wf_local Σ (Δ ,, vass na sA A.[σ]) ->
  Σ ⨾ Δ ⊢s σ : Γ ->
  Σ ⨾ Δ ,, vass na sA A.[σ] ⊢s ⇑ σ : Γ ,, vass na sA A.
Proof using Type gcc positivity_stable.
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
      * eapply inst_ext. rw ren_lift_renaming.
        now sigma.
  - eapply usubst_Up; eauto; intuition auto with *.
Qed.

Lemma well_subst_Up' {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Δ σ na sA t A} :
  wf_local Σ (Δ ,, vdef na sA t.[σ] A.[σ]) ->
  Σ ⨾ Δ ⊢s σ : Γ ->
  Σ ⨾ Δ ,, vdef na sA t.[σ] A.[σ] ⊢s ⇑ σ : Γ ,, vdef na sA t A.
Proof using Type gcc positivity_stable.
  intros wf h. split.
  - intros [|n] decl e.
    * simpl in *. inversion e. subst. clear e. simpl.
      rw lift_rename. rw rename_inst.
      autorewrite with sigma.
      eapply meta_conv.
      + econstructor; auto; reflexivity.
      + rw lift0_inst /=.
        now autorewrite with sigma.
    * cbn -[rshiftk] in *.
      specialize (h.1 _ _ e).
      sigma. sigma in h. intro.
      eapply meta_conv.
      + epose proof (weakening_rename_typing (Γ' := []) (Γ'' := [_]) wf X).
        simpl in X0.
        sigma in X0. eapply X0.
      + eapply inst_ext. rw ren_lift_renaming.
        now sigma.
  - eapply usubst_Up'; eauto; intuition auto with *.
Qed.

Lemma well_subst_app {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Δ σ Δ'} :
  wf_local Σ (Δ ,,, inst_context σ Δ') ->
  Σ ⨾ Δ ⊢s σ : Γ ->
  Σ ⨾ Δ ,,, inst_context σ Δ' ⊢s ⇑^#|Δ'| σ : Γ ,,, Δ'.
Proof using Type gcc positivity_stable.
  induction Δ' as [|[na [b|] ty] Δ']; simpl => hwf hsub.
  - eapply well_subst_ext; eauto.
    now rw Upn_0.
  - rw inst_context_snoc.
    eapply well_subst_ext.
    2:now rw Upn_S. simpl.
    apply well_subst_Up'.
    * rw inst_context_snoc in hwf.
      apply hwf.
    * rw inst_context_snoc in hwf.
      depelim hwf. apply IHΔ' => //.
  - rw inst_context_snoc.
    eapply well_subst_ext.
    2:now rw Upn_S. simpl.
    apply well_subst_Up.
    * rw inst_context_snoc in hwf.
      apply hwf.
    * rw inst_context_snoc in hwf.
      depelim hwf. apply IHΔ' => //.
Qed.

Lemma well_subst_app_up {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Δ σ Δ'} :
  wf_local Σ (Δ ,,, inst_context σ Δ') ->
  Σ ⨾ Δ ⊢s σ : Γ ->
  Σ ⨾ Δ ,,, inst_context σ Δ' ⊢s up #|Δ'| σ : Γ ,,, Δ'.
Proof using Type gcc positivity_stable.
  intros wf Hσ.
  eapply well_subst_ext.
  2:now rw up_Upn.
  now apply well_subst_app.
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
  cbn in *. rw alli_app in Hclosed. toProp Hclosed.
  destruct Hclosed as [H Hclosed].
  rw mapi_rec_app. rw List.distr_rev.
  rw IHl; eauto.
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
    f_equal. rw closedP_shiftnP in Hbody.
    rewrite <- Upn_Upn.
    rw shiftnP_add in Hbody.
    apply inst_on_free_vars; eauto.
  - rw closedP_shiftnP in Htype.
    rw shiftnP_add in Htype. rewrite <- Upn_Upn.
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

End Instantiation.

(* ========================================================================= *)
(** * Instantiation for typing and for typed conversion                      *)
(* ========================================================================= *)

Section InstTyping.

Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The two motives.  [inst_conv_pred] carries [is_closed_context Γ] for the
    same reason [PCUICRenameTyp]'s [rename_conv_pred] does. *)

Definition inst_typing_pred (Γ : context) (t A : term) : Type :=
  forall Δ σ, wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ -> Σ ⨾ Δ ⊢ t.[σ] : A.[σ].

Definition inst_conv_pred (Γ : context)  (t u A : term) : Type :=
  forall Δ σ, wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ -> is_closed_context Γ ->
    @convSpec0 cf gc typing Σ Δ  t.[σ] u.[σ] A.[σ].

Lemma wf_local_app_inst_P Γ Ξ :
  All_local_rel (lift_typing1 inst_typing_pred) Γ Ξ ->
  forall Δ σ,
  wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ ->
  wf_local Σ (Δ ,,, inst_context σ Ξ).
Proof using wfΣ gc gcc positivity_stable.
  intros X Δ σ hΔ hσ.
  induction X using All_local_rel_ind1.
  1: assumption.
  rw inst_context_snoc /=. apply All_local_env_snoc; auto.
  eapply lift_typing_map with (j := j_decl_s _ (Some _)) => //.
  eapply lift_typing_impl; [exact X|].
  intros t T HT. eapply HT.
  - assumption.
  - now eapply well_subst_app.
Qed.

(** The instantiation instance of [lt_conj_map]. *)
Lemma lt_inst {Γ j Δ σ} :
  lift_typing1 (fun Γ' t T => ((Σ ⨾ Γ' ⊢ t : T) × inst_typing_pred Γ' t T)%type) Γ j ->
  wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ ->
  lift_typing0 (typing Σ Δ) (judgment_map (inst σ) j).
Proof using wfΣ gc.
  intros X hΔ hσ.
  exact (lt_conj_map Σ _ (Δ := Δ) X (fun t T _ HT => HT _ _ hΔ hσ) (fun _ => eq_refl)).
Qed.

(** [wf_local] for an instantiated context extension, straight from the premise
    the induction principle hands over. *)
Lemma wfl_inst {Γ Ξ Δ σ} :
  All_local_env
    (lift_typing1 (fun Γ' t T => ((Σ ⨾ Γ' ⊢ t : T) × inst_typing_pred Γ' t T)%type))
    (Γ ,,, Ξ) ->
  wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ ->
  wf_local Σ (Δ ,,, inst_context σ Ξ).
Proof using wfΣ gc gcc positivity_stable.
  intros X hΔ hσ.
  eapply (wf_local_app_inst_P Γ Ξ); [|exact hΔ|exact hσ].
  refine (snd (All_local_env_app_inv (Γ := Γ) (Γ' := Ξ) _)).
  refine (wfl_conj_impl Σ _ X _). intros ? ? ? _ h; exact h.
Qed.

(** The eta expansion of a record is a constructor NODE whose arguments are the
    parameters and the projections of the value, so a substitution reaches
    exactly those. *)
Lemma inst_record_eta σ ind mdecl idecl cdecl u args x :
  (record_eta ind mdecl idecl cdecl u args x).[σ]
  = record_eta ind mdecl idecl cdecl u (map (inst σ) args) x.[σ].
Proof using Type.
  rw /record_eta /record_projections /= map_app map_mapi //.
Qed.

(* The arguments of a spine are ANNOTATIONS, and a substitution maps each field
   of one; what the guard condition looks at is the argument field. *)
Lemma map_aa_arg_inst σ (args : list app_annot) :
  map aa_arg (map (map_annot_shift inst up σ) args)
  = map (inst σ) (map aa_arg args).
Proof using Type.
  rw !map_map_compose. now apply map_ext.
Qed.

(** A constructor node's type is a FUNCTION of the node's arguments, so a
    substitution commutes with it: the declared indices are closed under the
    telescope those arguments fill, so the substitution reaches the arguments
    alone. *)
Lemma inst_cstr_node_type {ind i mdecl idecl cdecl u args} σ :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  #|args| = context_assumptions (cstr_telescope ind mdecl cdecl u) ->
  (cstr_node_type ind mdecl cdecl u args).[σ]
  = cstr_node_type ind mdecl cdecl u (map (inst σ) args).
Proof using wfΣ gc.
  intros declc hlen.
  assert (cltel : closed_ctx (cstr_telescope ind mdecl cdecl u)).
  { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
    - rw closedn_subst_instance_context.
      exact (declared_inductive_closed_params declc).
    - rw closedn_subst_instance_context. len.
      exact (declared_constructor_closed_args declc). }
  rw /cstr_node_type /=. f_equal.
  rw map_app. f_equal.
  - now rw firstn_map.
  - rw /cstr_node_indices !map_map_compose.
    generalize (declared_constructor_closed_indices declc).
    apply forallb_map_spec => t clt.
    rw inst_subst0 map_rev. f_equal.
    rw List.length_rev hlen.
    apply inst_closed.
    rw -(Nat.add_0_l (context_assumptions (cstr_telescope ind mdecl cdecl u))).
    rw -(Nat.add_0_l 0) (closedn_expand_lets_eq 0 _ 0) //.
    rw /cstr_telescope. len. rw closedn_subst_instance Nat.add_comm //.
Qed.

(** The motive of a match and the type of a match.  The latter applies the
    former to a COMPUTED spine, so instantiating it instantiates the motive,
    the telescope the spine walks and the arguments. *)
Lemma inst_case_motive {ci mdecl idecl p} σ :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p).[σ]
  = case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
      (inst_predicate σ p).
Proof using wfΣ gc.
  intros decli wfp.
  rw /case_motive inst_it_mkLambda_or_LetIn.
  rw (inst_case_predicate_context (Σ := Σ) decli wfp).
  rw (case_predicate_context_length (ci := ci) wfp).
  rw -inst_predicate_preturn //.
Qed.

Lemma inst_case_type {ci mdecl idecl p indices c} σ :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices c).[σ]
  = case_type (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
      (inst_predicate σ p) (map (inst σ) indices) c.[σ].
Proof using wfΣ gc.
  intros decli wfp.
  rw /case_type inst_mkApps inst_app_spine /=.
  rw (inst_case_motive (ci := ci) σ decli wfp).
  rw (inst_case_predicate_context (Σ := Σ) decli wfp) map_app //.
Qed.

(** ** Instantiating the two [tCase] side-condition records

    [type_Case], [conv_Case], [conv_iota_rel] and [conv_iota_irrel] all
    carry the same two records, so the work is done once here. *)

Abbreviation inst_conj :=
  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × inst_typing_pred Γ' t T)%type) (only parsing).

Lemma csc_inst {Γ ci p ps mdecl idecl indices Δ σ} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci
    (inst_predicate σ p) ps mdecl idecl (map (inst σ) indices)
    (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p)).
Proof using wfΣ gc gcc positivity_stable.
  intros isdecl Hside hΔ hσ.
  destruct Hside as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
    by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
  econstructor; tea.
  - now eapply inst_wf_predicate.
  - rw -epctx. exact (wfl_inst wfpctx hΔ hσ).
  - revert ind_inst.
    rw /= /id -map_app.
    (* the walk is against the DECLARED telescope of the node, which the
       substitution leaves alone because it is closed *)
    rw /ind_telescope.
    rw -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
    { pose proof (declared_inductive_closed_pars_indices isdecl).
      now rw closedn_subst_instance_context. }
    rw inst_context_telescope.
    rw inst_telescope_upn0.
    intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ hΔ hσ)
                      eq_refl (inst_telescope_cons σ)
                      (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
  - match goal with h : pindices p = indices |- _ => by rw /= h end.
Qed.

Lemma cbt_inst {Γ ci p ps mdecl idecl brs Δ σ} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
    brs ->
  wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci
    (inst_predicate σ p) ps mdecl idecl
    (case_motive
       (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
       (inst_predicate σ p))
    (map (inst_branch σ) brs).
Proof using wfΣ gc gcc positivity_stable.
  intros isdecl wfp Hbrty hΔ hσ.
  destruct Hbrty as [wfbrs Hbrs].
  assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
    by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
  econstructor.
  - now eapply inst_wf_branches.
  - eapply Forall2_All2 in wfbrs; [|exact (fun _ _ shape => shape)].
    eapply All2i_All2_mix_left in Hbrs; tea.
    eapply All2i_nth_hyp in Hbrs.
    eapply All2i_map_right, (All2i_impl Hbrs) => i cdecl br.
    set (brctxty := case_branch_type _ _ _ _ _ _ _ _).
    intros (Hnth & wfbr & eqbctx & IHbctx & (Hbod & IHbod) & Hbty & IHbty).
    assert (declc : declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl)
      by (split; tea).
    rw -(inst_closed_constructor_body mdecl cdecl σ).
    { eapply (declared_constructor_closed (c := (ci.(ci_ind), i))); tea. }
    split; auto.
    { simpl. rw -inst_cstr_branch_context //.
      1: eapply (declared_inductive_closed_params isdecl).
      rw (inst_context_ext (up (context_assumptions (ind_params mdecl)) σ) _ up_Upn _ _ eq_refl).
      rw inst_closedn_ctx //.
      eapply closed_cstr_branch_context. exact declc. }
    cbn -[case_branch_type case_predicate_context it_mkLambda_or_LetIn].
    rw case_branch_type_fst.
    rw -(inst_case_branch_context_gen (Σ := Σ) declc).
    1:{ len. now rw (wf_branch_length wfbr). }
    1:{ rw (wf_predicate_length_pars wfp).
        now rw (declared_minductive_ind_npars isdecl). }
    set (brctx' := inst_context σ _).
    assert (wfbrctx : wf_local Σ (Δ ,,, brctx')) by exact (wfl_inst IHbctx hΔ hσ).
    split => //.
    rw (inst_case_branch_type (Σ := Σ) σ ci i mdecl idecl p br cdecl
               declc wfp wfbr).
    split.
    { eapply IHbod; [exact wfbrctx|].
      rw /brctx' case_branch_type_fst.
      relativize #|bcontext br|; [eapply well_subst_app_up; tea|].
      rw case_branch_context_length //. }
    { eapply IHbty; [exact wfbrctx|].
      rw /brctx' case_branch_type_fst.
      relativize #|bcontext br|; [eapply well_subst_app_up; tea|].
      rw case_branch_context_length //. }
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

(** The [conv_branches] premise of [conv_Case].  As in [PCUICRenameTyp.v],
    it cannot go through [All3_map_all]: the third list of the [All3] holds the
    *types* of the branch bodies, which live in the branch contexts, so each is
    instantiated by a different [⇑^#|bcontext br| σ].  Hence the explicit
    [map2]. *)
Lemma conv_branches_inst {Γ p brs brs' typs Δ σ} :
  All (fun br =>
        ((All_local_env (lift_typing1 inst_conj) (Γ ,,, inst_case_branch_context p br))
         × on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext))%type) brs ->
  All3 (fun br br' ty =>
        (eq_context_upto_names br.(bcontext) br'.(bcontext)
         × ((Σ ⨾ Γ ,,, inst_case_branch_context p br ⊢
               br.(bbody) ≡ br'.(bbody) : ty)
            × inst_conv_pred (Γ ,,, inst_case_branch_context p br)
                br.(bbody) br'.(bbody) ty))%type)
       brs brs' typs ->
  wf_local Σ Δ -> Σ ⨾ Δ ⊢s σ : Γ ->
  conv_branches (fun Γ' t u A => Σ ⨾ Γ' ⊢ t ≡ u : A) Δ
    (inst_predicate σ p) (map (inst_branch σ) brs) (map (inst_branch σ) brs')
    (map2 (fun br ty => inst (⇑^#|br.(bcontext)| σ) ty) brs typs).
Proof using wfΣ gc gcc positivity_stable.
  intros hall h hΔ hσ.
  unfold conv_branches, conv_branch.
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
                    ⊢s ⇑^#|inst_case_branch_context p br| σ
                    : Γ ,,, inst_case_branch_context p br)
    by now apply well_subst_app.
  specialize (ihbod _ _ hwfb hsubb hclb).
  rw inst_case_branch_context_length in ihbod.
  split; [exact eqb|].
  rw (inst_case_branch_context_inst σ p br hbrof).
  cbn. rw -hlenb !inst_up_Upn. exact ihbod.
Qed.

(** Instantiate the case side conditions, then commute instantiation with
   [make_projections] and [iota_red]. The lift in projection motives keeps
   the substitution at the correct binder depth. *)
Lemma conv_iota_irrel_inst :
  forall Γ  ci mdecl idecl cdecl indices c p ps brs br s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    (forall s', is_allowed_ind_elimination idecl.(ind_kelim) s') ->
    constructor_fields_are_proofs cdecl = true ->
    (* the scrutinee's type is a fully applied NODE, not a spine *)
    Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
    inst_typing_pred Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    is_irrelevant (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T) Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps ->
    inst_typing_pred (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ' => All_local_env (lift_typing1 inst_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => inst_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
    inst_typing_pred Γ (case_type predctx p indices c) (tSort ps) ->
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    @convSpec0 cf gc typing Σ (Γ ,,, cbty.1)
      (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
    inst_conv_pred (Γ ,,, cbty.1)
      (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices) p.(puinst)
                        p.(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1
                        cbty.1) in
    inst_conv_pred Γ  (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
      (case_type predctx p indices c).
Proof.
  intros Γ  ci mdecl idecl cdecl indices c p ps brs br s predctx ptm isdecl hindrel helim hfields
    ht iht hirr hret ihret Hside Hbrty hres ihres hnthc hnthbr cbty hconv ihconv ci_br
    get_proj Δ σ hΔ hσ hΓ.
  pose proof Hside as Hside0.
  destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  (* openness of the parameters and indices, read off the type of the scrutinee,
     which is a fully applied NODE *)
  assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
  { pose proof (type_is_open_term ht) as h.
    move: h. cbn. trivial. }
  rw forallb_app in hpi. move/andP: hpi => [] hpars hindices.
  destruct (case_open_facts_typing hΓ isdecl hret (csc_strip_inst Hside)
              (cbt_strip_inst Hbrty) hpars)
    as [hpctx [hpreturn [hbrsf [hpctxof hpctxlen]]]].
  pose proof (nth_error_forallb hnthbr hbrsf) as hbr.
  move/andP: hbr => [] hbctx hbbody.
  assert (hclbctx : closedn_ctx #|p.(pparams)| br.(bcontext)).
  { rw closedn_ctx_on_free_vars.
    now rw test_context_k_closed_on_free_vars_ctx in hbctx. }
  (* the data of the 0-th branch *)
  pose proof Hbrty as Hbrty0.
  destruct Hbrty0 as [wf_brs brs_ty].
  eapply Forall2_All2 in wf_brs; [|exact (fun _ _ shape => shape)].
  eapply All2i_All2_mix_left in brs_ty; tea.
  pose proof (All2i_nth_error brs_ty hnthc hnthbr) as [hwfbr [halpha [hwfbrctx _]]].
  cbn [Nat.add] in hwfbrctx.
  assert (declc : declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl)
    by (split; tea).
  assert (hcbtylen : #|cbty.1| = #|br.(bcontext)|).
  { rw /cbty case_branch_type_fst. exact (case_branch_context_length hwfbr). }
  assert (hcbctxlen : #|cstr_branch_context ci.(ci_ind) mdecl cdecl| = #|cbty.1|).
  { rw hcbtylen. symmetry. exact (All2_length halpha). }
  assert (ecdecl : inst_constructor_body mdecl σ cdecl = cdecl).
  { apply inst_closed_constructor_body.
    eapply (declared_constructor_closed (c := (ci.(ci_ind), 0))); tea. }
  assert (epctx : inst_context σ predctx
                = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
    by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
  set (ptm' := case_motive
                 (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
                 (inst_predicate σ p)).
  assert (eptm : ptm.[σ] = ptm')
    by exact (inst_case_motive (ci := ci) σ isdecl wfp).
  set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl (inst_predicate σ p)
                  (inst_branch σ br) ptm' 0 cdecl).
  assert (ecbty : cbty' = map_pair (inst_context σ) (inst (up #|br.(bcontext)| σ)) cbty).
  { rw /cbty' -{1}ecdecl.
    exact (inst_case_branch_type (Σ := Σ) (wfΣ := wfΣ) σ ci 0 mdecl idecl p br cdecl
             declc wfp hwfbr). }
  (* the three components of the goal, each pushed through the substitution *)
  assert (egoal1 : (tCase ci p c brs).[σ]
                 = tCase ci (inst_predicate σ p) c.[σ] (map (inst_branch σ) brs))
    by reflexivity.
  (* the type of a match applies the motive to a COMPUTED spine *)
  assert (egoal3 : (case_type predctx p indices c).[σ]
                 = case_type (case_predicate_context ci.(ci_ind) mdecl idecl
                                (inst_predicate σ p))
                     (inst_predicate σ p) (map (inst σ) indices) c.[σ])
    by exact (inst_case_type (ci := ci) σ isdecl wfp).
  assert (hskip : #|skipn 0 (get_proj c)| = context_assumptions br.(bcontext)).
  { rw skipn_0 /get_proj.
    exact (make_projections_case_branch_length ci.(ci_ind) mdecl idecl cdecl p br ptm
             ci_br c halpha). }
  assert (egoal2 : (iota_red 0 p (get_proj c) br).[σ]
                 = iota_red 0 (inst_predicate σ p)
                     (List.rev (make_projections ci_br c.[σ]
                        (inst_predicate σ p).(pparams) (inst_predicate σ p).(pindices) (inst_predicate σ p).(puinst)
                        (inst_predicate σ p).(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty'.1 cbty'.1))
                     (inst_branch σ br)).
  { rw (inst_iota_red σ p 0 (get_proj c) br hskip hclbctx).
    f_equal.
    rw /get_proj map_rev.
    rw (inst_make_projections_ctx σ ci_br c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
               (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1 hcbctxlen).
    rw ecbty //. }
  (* the two substitutions the induction hypotheses are applied at *)
  assert (wfpctx' : wf_local Σ (Δ ,,, inst_context σ predctx))
    by exact (wfl_inst wfpctx hΔ hσ).
  assert (hsubp : Σ ;;; Δ ,,, inst_context σ predctx ⊢s ⇑^#|predctx| σ : Γ ,,, predctx)
    by now apply well_subst_app.
  assert (wfcbty' : wf_local Σ (Δ ,,, inst_context σ cbty.1))
    by exact (wfl_inst hwfbrctx hΔ hσ).
  assert (hsubcbty : Σ ;;; Δ ,,, inst_context σ cbty.1 ⊢s ⇑^#|cbty.1| σ : Γ ,,, cbty.1)
    by now apply well_subst_app.
  assert (hclcbty : is_closed_context (Γ ,,, cbty.1)).
  { pose proof (wfl_conj_impl Σ _ hwfbrctx (fun _ _ _ ht _ => ht)) as hwf.
    exact (wf_local_closed_context hwf). }
  assert (elift : (lift0 #|cbty.1| (case_type predctx p indices c)).[⇑^#|cbty.1| σ]
                = lift0 #|cbty.1| (case_type (case_predicate_context ci.(ci_ind) mdecl idecl
                                                (inst_predicate σ p))
                                     (inst_predicate σ p) (map (inst σ) indices) c.[σ])).
  { rw -egoal3.
    replace (⇑^#|cbty.1| σ) with (⇑^(#|cbty.1| + 0) σ) by now rw Nat.add_0_r.
    rw inst_lift. now rw (inst_ext _ _ (Upn_0 σ)). }
  rw egoal1 egoal2 egoal3.
  eapply conv_iota_irrel.
  + exact isdecl.
  + exact hindrel.
  + exact helim.
  + exact hfields.
  + specialize (iht _ _ hΔ hσ). rw /= map_app in iht. exact iht.
  + pose proof (is_irrelevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hirr
                  (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)) as hirr'.
    rw /= map_app in hirr'. exact hirr'.
  + rw -epctx.
    cbn. rw inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ).
    1: exact (ihret _ _ wfpctx' hsubp).
    rw /predctx case_predicate_context_length //.
  + exact (csc_inst isdecl Hside hΔ hσ).
  + exact (cbt_inst isdecl wfp Hbrty hΔ hσ).
  + rw -egoal3. exact (ihres _ _ hΔ hσ).
  + exact hnthc.
  + rw nth_error_map hnthbr //.
  + rw -/ptm' -/cbty' ecbty. cbn [map_pair fst snd].
    rw -hcbtylen.
    replace #|inst_context σ cbty.1| with #|cbty.1| by (now len).
    rw -elift inst_up_Upn.
    exact (ihconv _ _ wfcbty' hsubcbty hclcbty).
  Unshelve. all: exact wfΣ.
Qed.

(** The fixpoint and cofixpoint cases of [typing_convSpec0_inst] differ
    only in the rule, the guard lemma and the [wf_*fixpoint] lemma, which are
    the arguments of these two scripts. *)
Ltac inst_fix_context_premises Γ Δ σ hΔ hσ wfc mfix wffc hsubf :=
  assert (wffc : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix)))
    by exact (wfl_inst wfc hΔ hσ);
  assert (hsubf : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                    ⊢s up #|mfix| σ : Γ ,,, fix_context mfix)
    by (rw -(fix_context_length mfix);
        eapply (well_subst_app_up (Δ' := fix_context mfix)); tea).

Ltac inst_fix_bodies hbod wffc hsubf :=
  apply All_map; eapply All_impl; [exact hbod|];
  intros x Hx; unfold on_def_body in *;
  rw fix_context_length length_map /=; rw inst_fix_context_up;
  relativize (lift0 _ _);
  [ exact (lt_inst Hx wffc hsubf) | len; rw lift0_inst; now sigma ].

Ltac inst_fix_typing rule guard_inst wf_inst :=
  intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix Δ σ hΔ hσ;
  let wffc := fresh "wffc" in let hsubf := fresh "hsubf" in
  inst_fix_context_premises Γ Δ σ hΔ hσ wffixctx mfix wffc hsubf;
  cbn; eapply meta_conv; [eapply rule;
    [ exact hΔ
    | now eapply guard_inst
    | rw nth_error_map hdecl //
    | apply All_def_type_c_of; exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl))
    | apply All_def_body_c_of; inst_fix_bodies hmfixb wffc hsubf
    | now eapply wf_inst ]
  | reflexivity ].

Ltac inst_fix_conv rule guard_inst wf_inst :=
  intros Γ  mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
    wf1 wf2 hmf Δ σ hΔ hσ hΓ;
  assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hmf));
  assert (hdtype : All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) mfix)
    by (eapply All_impl; [exact hty1|]; intros d hd;
        destruct hd as [_ (s & hs & _)]; exact (subject_is_open_term hs.1));
  assert (hfc : is_closed_context (Γ ,,, fix_context mfix))
    by exact (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype);
  let wffc := fresh "wffc" in let hsubf := fresh "hsubf" in
  let wffc' := fresh "wffc'" in let hsubf' := fresh "hsubf'" in
  inst_fix_context_premises Γ Δ σ hΔ hσ wfc1 mfix wffc hsubf;
  inst_fix_context_premises Γ Δ σ hΔ hσ wfc2 mfix' wffc' hsubf';
  cbn; change ((dtype decl).[σ])
    with (dtype (map_def (inst σ) (inst (up #|mfix| σ)) decl));
  eapply rule;
  [ rw nth_error_map hnth //
  | exact hΔ
  | now eapply guard_inst
  | now eapply guard_inst
  | exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty1
             (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl))
  | inst_fix_bodies hbod1 wffc hsubf
  | exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty2
             (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl))
  | inst_fix_bodies hbod2 wffc' hsubf'
  | now eapply wf_inst
  | now eapply wf_inst
  | unfold conv_mfixpoint; apply All2_map;
    eapply All2_impl; [exact hmf|];
    (* a definition records the sort of its type, so the comparison shares
       that sort instead of quantifying one *)
    cbn; intros d d' [[cty icty] [[cbod icbod] [[hrarg] [[hname] [hsort]]]]];
    repeat split;
    [ exact (icty _ _ hΔ hσ hΓ)
    | rw hlen inst_fix_context_up;
      assert (hsubf2 : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                         ⊢s ⇑^#|fix_context mfix| σ : Γ ,,, fix_context mfix)
        by (now apply well_subst_app);
      specialize (icbod _ _ wffc hsubf2 hfc);
      rw fix_context_length in icbod;
      relativize (lift0 _ _); [rw !inst_up_Upn; exact icbod|];
      len; rw lift0_inst; now sigma
    | exact hrarg | exact hname | exact hsort ] ].

(** Instantiation commutes with the type of a primitive value. *)
Lemma inst_prim_type σ p c :
  (prim_type p c).[σ] = prim_type (map_prim (inst σ) p) c.
Proof. destruct p as [? []]; reflexivity. Qed.

Lemma typing_convSpec0_inst :
  (forall Γ t A, Σ ⨾ Γ ⊢ t : A -> inst_typing_pred Γ t A)
  × (forall Γ  t u A, @convSpec0 cf gc typing Σ Γ  t u A -> inst_conv_pred Γ  t u A).
Proof.
  apply (typing_convSpec0_ind Σ inst_typing_pred inst_conv_pred).

  (* ---------------------------------------------------------------- *)
  (* T1. type_Rel *)
  - intros Γ n decl wfΓ isdecl Δ σ hΔ hσ.
    cbn. eapply hσ.1. eassumption.

  (* T2. type_Sort *)
  - intros Γ s wfΓ hs Δ σ hΔ hσ.
    cbn. constructor; [apply wf_local_c_of_wf_local|]; assumption.

  (* T3. type_Prod *)
  - intros Γ na A B s1 s2 X hB ihB Δ σ hΔ hσ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] s1))
      by exact (lt_inst (j := j_vass_s na A s1) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na s1 A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    sigma. econstructor; tea.
    eapply ihB; [exact wfext|now eapply well_subst_Up].

  (* T4. type_Lambda: the node records the sorts of its domain and codomain,
     and the codomain is typed as well as the body *)
  - intros Γ na A t B s1 s2 X hB ihB ht iht Δ σ hΔ hσ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] s1))
      by exact (lt_inst (j := j_vass_s na A s1) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na s1 A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    sigma. econstructor; tea.
    + eapply ihB; [exact wfext|now eapply well_subst_Up].
    + eapply iht; [exact wfext|now eapply well_subst_Up].

  (* T5. type_LetIn: the let is typed by its zeta reduct, and the body's type
     is sorted beside the body, as the codomain is at T4 *)
  - intros Γ na b B t A s sA X hA ihA ht iht Δ σ hΔ hσ.
    assert (HA : lift_typing0 (typing Σ Δ)
                   (Judge (Some b.[σ]) B.[σ] (Some s) (Some na.(binder_relevance))))
      by exact (lt_inst (j := Judge (Some b) B (Some s) (Some na.(binder_relevance))) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vdef na s b.[σ] B.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    sigma. econstructor; tea.
    + eapply ihA; [exact wfext|now eapply well_subst_Up'].
    + eapply iht; [exact wfext|now eapply well_subst_Up'].

  (* T6. type_App.  The domain's premise is the BINDER's judgement, which is
     what rebuilds the context the codomain is typed in. *)
  - intros Γ t na A B sA sB u X hB ihB ht iht hu ihu Δ σ hΔ hσ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] sA))
      by exact (lt_inst (j := j_vass_s na A sA) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na sA A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rw subst10_inst.
    (* the codomain lives one binder down, where [inst] writes [up 1] and the
       rule writes [⇑] *)
    relativize (B.[up 1 σ]). 1: eapply type_App. 5: now rw up_Up.
    + exact HA.
    + specialize (ihB _ _ wfext (well_subst_Up wfext hσ)). cbn in ihB. exact ihB.
    + specialize (iht _ _ hΔ hσ). cbn in iht.
      eapply meta_conv; [exact iht|]. cbn. now rw up_Up.
    + now eapply ihu.

  (* T7. type_Const *)
  - intros Γ cst u decl wfΓ isdecl hcons Δ σ hΔ hσ.
    cbn. eapply meta_conv.
    + constructor; [apply wf_local_c_of_wf_local|..]; eassumption.
    + rw inst_closed0. 2: reflexivity.
      rw closedn_subst_instance.
      eapply declared_constant_closed_type; eassumption.

  (* T8. type_Ind.  A saturated node: its type is the declared SORT, which the
     substitution leaves alone, and the rule walks the node's arguments along
     the declaration's telescope, which is closed for the same reason. *)
  - intros Γ ind u args mdecl idecl wfΓ isdecl hcons ind_inst Δ σ hΔ hσ.
    cbn. econstructor; [exact hΔ|exact isdecl|exact hcons|].
    revert ind_inst. rw /ind_telescope.
    rw -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
    { pose proof (declared_inductive_closed_pars_indices isdecl).
      now rw closedn_subst_instance_context. }
    rw inst_context_telescope inst_telescope_upn0.
    intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ hΔ hσ)
                      eq_refl (inst_telescope_cons σ)
                      (fun a Ξ => inst_subst_telescope σ [a] Ξ)).

  (* T9. type_Construct.  The node's type is a function of its arguments, and
     the walk that fills the constructor's telescope is a premise. *)
  - intros Γ ind i u args mdecl idecl cdecl wfΓ isdecl hcons ctxi Δ σ hΔ hσ.
    assert (hlen : #|args| = context_assumptions (cstr_telescope ind mdecl cdecl u)).
    { rw (ctx_inst_length ctxi). now rw context_assumptions_rev. }
    rw (inst_cstr_node_type σ isdecl hlen). cbn.
    econstructor; [exact hΔ|exact isdecl|exact hcons|].
    revert ctxi.
    rw -{2}[cstr_telescope _ _ _ _](inst_closedn_ctx σ 0).
    { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
      - rw closedn_subst_instance_context.
        exact (declared_inductive_closed_params isdecl).
      - rw closedn_subst_instance_context. len.
        exact (declared_constructor_closed_args isdecl). }
    rw inst_context_telescope inst_telescope_upn0.
    intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ hΔ hσ)
                      eq_refl (inst_telescope_cons σ)
                      (fun a Ξ => inst_subst_telescope σ [a] Ξ)).

  (* T10. type_Case *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret Hc IHc
      Hside Hbrty Hres IHres Δ σ hΔ hσ.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
      by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (wfpctx' : wf_local Σ (Δ ,,, inst_context σ predctx))
      by exact (wfl_inst wfpctx hΔ hσ).
    assert (hsubp : Σ ;;; Δ ,,, inst_context σ predctx ⊢s ⇑^#|predctx| σ : Γ ,,, predctx)
      by now apply well_subst_app.
    simpl.
    (* the type of a match applies the motive to a COMPUTED spine *)
    rw /predctx (inst_case_type (ci := ci) σ isdecl wfp).
    rw -/predctx.
    eapply type_Case.
    + exact isdecl.
    + rw -epctx.
      cbn. rw inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ).
      1: exact (IHpret _ _ wfpctx' hsubp).
      rw /predctx case_predicate_context_length //.
    + specialize (IHc _ _ hΔ hσ). rw /= map_app in IHc. exact IHc.
    + apply case_side_conditions_c_of; exact (csc_inst isdecl Hside hΔ hσ).
    + apply case_branch_typing_c_of; exact (cbt_inst isdecl wfp Hbrty hΔ hσ).
    + rw -/predctx -(inst_case_type (ci := ci) σ isdecl wfp).
      exact (IHres _ _ hΔ hσ).

  (* T11. type_Proj *)
  - intros Γ pr c u mdecl idecl cdecl pdecl args sp isdecl cu hc ihc e hpars hs
      ihs hcompat Δ σ hΔ hσ.
    pose proof (isdecl0 := isdecl).
    (* the conclusion type commutes with the substitution; the rule's sort
       premise is transported by the same equation *)
    assert (e0 : (subst0 (c :: List.rev args) (proj_type pdecl)@[u]).[σ]
               = subst0 (c.[σ] :: List.rev (map (inst σ) args))
                   (proj_type pdecl)@[u]).
    { rw inst_subst0. cbn. rw map_rev. f_equal.
      rw inst_closed. 2: reflexivity.
      rw closedn_subst_instance.
      eapply declared_projection_closed_type in isdecl.
      rw List.length_rev. rw e. assumption. }
    cbn. eapply meta_conv.
    + econstructor.
      * eassumption.
      * (* the recorded instance is declared, and a substitution of terms does
           not touch it *)
        exact cu.
      * (* the scrutinee's type is a fully applied NODE *)
        exact (ihc _ _ hΔ hσ).
      * rw length_map. assumption.
      * (* the node's parameters, walked down the declared ones, which are
           closed and so are left alone by the substitution *)
        revert hpars.
        rw -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
        { rw closedn_subst_instance_context.
          exact (declared_inductive_closed_params (proj1 (proj1 isdecl0))). }
        rw inst_context_telescope inst_telescope_upn0.
        intro c0. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c0
                           (fun t T _ ht => ht _ _ hΔ hσ)
                           eq_refl (inst_telescope_cons σ)
                           (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
      * specialize (ihs _ _ hΔ hσ). cbn in ihs. rw e0 in ihs. exact ihs.
      * exact hcompat.
    + exact (eq_sym e0).

  (* T12. type_Fix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix hobs Δ σ hΔ hσ.
    assert (wffc : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix)))
      by exact (wfl_inst wffixctx hΔ hσ).
    assert (hsubf : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                      ⊢s up #|mfix| σ : Γ ,,, fix_context mfix).
    { rw -(fix_context_length mfix).
      eapply (well_subst_app_up (Δ' := fix_context mfix)); tea. }
    cbn. eapply meta_conv.
    + eapply type_Fix.
      * exact hΔ.
      * now eapply (guard_inst Fix _ (wfΣ := wfΣ)).
      * rw nth_error_map hdecl //.
      * apply All_def_type_c_of.
        exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
                 (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
      * apply All_def_body_c_of, All_map. eapply All_impl; [exact hmfixb|].
        intros x Hx. unfold on_def_body in *.
        rw fix_context_length length_map /=. rw inst_fix_context_up.
        relativize (lift0 _ _).
        1: exact (lt_inst Hx wffc hsubf).
        len. rw lift0_inst. now sigma.
      * now eapply inst_wf_fixpoint.
      * eapply (fix_obligations_All_inst Σ wfΣ Γ mfix σ guard hobs); [|obligations_typed].
        intros ob [[_ ih] [_ ihs]]. cbv beta delta [on_obligation]. rw ob_lambda_inst ob_pi_inst ob_pi_sort_inst.
        exact (ih _ _ hΔ hσ, ihs _ _ hΔ hσ).
    + reflexivity.

  (* T13. type_CoFix *)
  - inst_fix_typing type_CoFix cofix_guard_inst inst_wf_cofixpoint.

  (* T13b. type_Prim *)
  - intros Γ p prim_ty cdecl wfΓ hprim hdecl hinv hp Δ σ hΔ hσ.
    cbn. rw inst_prim_type. eapply type_Prim.
    + exact hΔ.
    + now rw prim_val_tag_map.
    + exact hdecl.
    + now rw prim_val_tag_map.
    + exact (prim_hyps_conj_map Σ _ (Δ := Δ) hp
               (fun t T _ ht => ht _ _ hΔ hσ) (fun s => eq_refl) (fun u hu => hu)).

  (* T14. type_Conv *)
  - intros Γ t A B s ht iht hB ihB cum icum Δ σ hΔ hσ.
    eapply type_Conv.
    + eapply iht; tea.
    + exact (ihB _ _ hΔ hσ).
    + exact (icum _ _ hΔ hσ (wf_local_closed_context (typing_wf_local ht))).

  (* T15-T17. the lift rules *)
  - intros Γ A s s' hA ihA hws hle Δ σ hΔ hσ.
    cbn. eapply type_Up; [exact (ihA _ _ hΔ hσ)|exact hws|exact hle].
  - intros Γ t A s s' ht iht hA ihA hws hle Δ σ hΔ hσ.
    cbn. eapply type_Raise; [exact (iht _ _ hΔ hσ)|exact (ihA _ _ hΔ hσ)|exact hws|exact hle].
  - intros Γ t A s s' ht iht hA ihA hws hle Δ σ hΔ hσ.
    eapply type_Lower; [exact (iht _ _ hΔ hσ)|exact (ihA _ _ hΔ hσ)|exact hws|exact hle].
  (* T18. type_UpA *)
  - intros Γ na sA sB A B s s' sT sU g wfΓ hg ihg hT ihT hc hrel hws hle hU ihU Δ σ hΔ hσ.
    have ihT' := ihT _ _ hΔ hσ. cbn [inst] in ihT'.
    have hc' : arity_concl (tProd na sA sB A B) = Some s := hc.
    have ihU' := ihU _ _ hΔ hσ. rw (inst_arity_up σ _ _ s' hc') in ihU'. cbn [inst] in ihU'.
    have ihg' := ihg _ _ hΔ hσ. cbn [inst] in ihg'.
    rw (inst_arity_up σ _ _ s' hc'). cbn [inst].
    eapply type_UpA; [exact ihg'|exact ihT'|now apply inst_arity_concl
      |exact (inst_arity_relevant σ (tProd na sA sB A B) hrel)|exact hws|exact hle|exact ihU'].

  (* ---------------------------------------------------------------- *)
  (* T18. type_Nat: term substitution leaves its closed payload unchanged. *)
  - intros Γ key value md view wfΓ found Δ σ hΔ hσ.
    cbn. eapply type_Nat with (view := view);[exact hΔ|exact found].

  (* T19. type_Str: substitution maps the expansion and keeps its shape. *)
  - intros Γ n p e wfΓ he ihe hg hea Δ σ hΔ hσ.
    rw string_type_inst.
    pose proof (ihe _ _ hΔ hσ) as h'. rw string_type_inst in h'.
    cbn [inst]. eapply type_Str;[exact h'|exact hg|exact (string_shape_inst σ n p e hea)].

  (* C1. conv_Trans *)
  - intros Γ  t u v A hclΓ c1 ic1 c2 ic2 Δ σ hΔ hσ hΓ.
    eapply conv_Trans.
    + exact (wf_local_closed_context (Σ := Σ) hΔ).
    + exact (ic1 _ _ hΔ hσ hΓ).
    + exact (ic2 _ _ hΔ hσ hΓ).

  (* C2. conv_Sym *)
  - intros Γ  t u A c ic Δ σ hΔ hσ hΓ.
    eapply conv_Sym. exact (ic _ _ hΔ hσ hΓ).

  (* C3. conv_Refl *)
  - intros Γ  t A ht iht Δ σ hΔ hσ hΓ.
    eapply conv_Refl. exact (iht _ _ hΔ hσ).

  (* C4. conv_Conv *)
  - intros Γ  t u A B s c1 ic1 hB ihB c2 ic2 Δ σ hΔ hσ hΓ.
    eapply conv_Conv.
    + exact (ic1 _ _ hΔ hσ hΓ).
    + exact (ihB _ _ hΔ hσ).
    + exact (ic2 _ _ hΔ hσ hΓ).

  (* C5. conv_Ind.  A saturated node: its type is the declared SORT, which the
     substitution leaves alone, and the rule compares the two argument lists
     along the declaration's telescope, which is closed. *)
  - intros Γ  i u u' args args' mdecl idecl wfΓ hdecl cu cu' hcmp hargs
      Δ σ hΔ hσ hΓ.
    cbn. eapply conv_Ind; tea.
    revert hargs. rw /ind_telescope.
    rw -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
    { pose proof (declared_inductive_closed_pars_indices hdecl).
      now rw closedn_subst_instance_context. }
    rw inst_context_telescope inst_telescope_upn0.
    intro c. exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                      (Q := fun Δ' => convSpec0 typing Σ Δ' )
                      c (fun t u0 A _ hc => hc _ _ hΔ hσ hΓ)
                      eq_refl (inst_telescope_cons σ)
                      (fun a Ξ => inst_subst_telescope σ [a] Ξ)).

  (* C6. conv_Construct.  Same, with the node's type a function of the LEFT
     argument list. *)
  - intros Γ  i k u u' args args' mdecl idecl cdecl wfΓ hdecl cu cu' hcmp hargs
      Δ σ hΔ hσ hΓ.
    assert (hlen : #|args| = context_assumptions (cstr_telescope i mdecl cdecl u)).
    { rw (conv_ctx_inst_length hargs). now rw context_assumptions_rev. }
    rw (inst_cstr_node_type σ hdecl hlen). cbn.
    eapply conv_Construct; tea.
    revert hargs.
    rw -{2}[cstr_telescope _ _ _ _](inst_closedn_ctx σ 0).
    { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
      - rw closedn_subst_instance_context.
        exact (declared_inductive_closed_params hdecl).
      - rw closedn_subst_instance_context. len.
        exact (declared_constructor_closed_args hdecl). }
    rw inst_context_telescope inst_telescope_upn0.
    intro c. exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                      (Q := fun Δ' => convSpec0 typing Σ Δ' )
                      c (fun t u0 A _ hc => hc _ _ hΔ hσ hΓ)
                      eq_refl (inst_telescope_cons σ)
                      (fun a Ξ => inst_subst_telescope σ [a] Ξ)).

  (* C7. conv_Sort *)
  - intros Γ  s s' wfΓ hs hs' hcmp Δ σ hΔ hσ hΓ.
    cbn. eapply conv_Sort; tea.

  (* C8. conv_Const *)
  - intros Γ  c decl u u' wfΓ hdecl cu cu' hcmp Δ σ hΔ hσ hΓ.
    assert (e : (cst_type decl)@[u].[σ] = (cst_type decl)@[u]).
    { rw inst_closed0 //. rw closedn_subst_instance.
      eapply declared_constant_closed_type; eassumption. }
    cbn. rw e. eapply conv_Const; tea.

  (* C9. conv_App.  Each field the node duplicates is compared, and the
     binder's judgement is what rebuilds the context the codomains live in. *)
  - intros Γ  na na' t t' u u' A A' B B' sA sA' sB sB' eqna esA wsA esB wsB X cA icA cB icB ct ict cu icu
      Δ σ hΔ hσ hΓ.
    destruct (convSpec0_is_open hΓ cA) as [hA [hA' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na sA A))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] sA))
      by exact (lt_inst (j := j_vass_s na A sA) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na sA A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rw subst10_inst !inst_up_Up. eapply conv_App; tea.
    + exact (icA _ _ hΔ hσ hΓ).
    + eapply icB; [exact wfext|now eapply well_subst_Up|exact hΓ'].
    + specialize (ict _ _ hΔ hσ hΓ). cbn in ict. rw inst_up_Up in ict. exact ict.
    + exact (icu _ _ hΔ hσ hΓ).

  (* C10. conv_Lambda *)
  - intros Γ  na na' ty ty' codom codom' s s' s2 s2' t t' eqna es ws es2 ws2 X cty icty ccod iccod
           ct ict Δ σ hΔ hσ hΓ.
    destruct (convSpec0_is_open hΓ cty) as [hty [hty' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na s ty))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na ty.[σ] s))
      by exact (lt_inst (j := j_vass_s na ty s) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na s ty.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rw !inst_up_Up. eapply conv_Lambda; tea.
    + exact (icty _ _ hΔ hσ hΓ).
    + eapply iccod; [exact wfext|now eapply well_subst_Up|exact hΓ'].
    + eapply ict; [exact wfext|now eapply well_subst_Up|exact hΓ'].

  (* C11. conv_Prod *)
  - intros Γ  na na' a a' b b' s1 s1' s2 s2' eqna es1 ws1 es2 ws2 X c1 ic1 c2 ic2 Δ σ hΔ hσ hΓ.
    destruct (convSpec0_is_open hΓ c1) as [ha [ha' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na s1 a))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na a.[σ] s1))
      by exact (lt_inst (j := j_vass_s na a s1) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na s1 a.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rw !inst_up_Up. eapply conv_Prod; tea.
    + exact (ic1 _ _ hΔ hσ hΓ).
    + eapply ic2; [exact wfext|now eapply well_subst_Up|exact hΓ'].

  (* C12. conv_LetIn *)
  - intros Γ  na na' t t' ty ty' codom codom' s s' s2 u u' eqna es ws X c1 ic1 c2 ic2
           hcod ihcod c3 ic3 Δ σ hΔ hσ hΓ.
    destruct (convSpec0_is_open hΓ c1) as [ht [ht' hty]].
    assert (hΓ' : is_closed_context (Γ ,, vdef na s t ty))
      by now apply on_free_vars_ctx_snoc_def.
    assert (HA : lift_typing0 (typing Σ Δ)
                   (Judge (Some t.[σ]) ty.[σ] (Some s) (Some na.(binder_relevance))))
      by exact (lt_inst (j := Judge (Some t) ty (Some s) (Some na.(binder_relevance))) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vdef na s t.[σ] ty.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rw subst10_inst !inst_up_Up. eapply conv_LetIn; tea.
    + exact (ic1 _ _ hΔ hσ hΓ).
    + exact (ic2 _ _ hΔ hσ hΓ).
    + (* the let's own type is COMPARED as well *)
      eapply ihcod; [exact wfext|now eapply well_subst_Up'|exact hΓ'].
    + eapply ic3; [exact wfext|now eapply well_subst_Up'|exact hΓ'].

  (* C13. conv_Case *)
  - intros Γ  ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' isdecl hsort
      hret ihret Hside Hbrty hres ihres hret' ihret' Hside' Hbrty'
      hp hcc ihcc hbrs hright ihrigh Δ σ hΔ hσ hΓ.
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
    destruct (convSpec0_is_open hΓ hcc) as [hcopen [hc'open hind]].
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { move: hind. cbn. trivial. }
    rw forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts_typing hΓ isdecl hret (csc_strip_inst Hside)
                (cbt_strip_inst Hbrty) hpars)
      as [hpctx [hpreturn [hbrsf [hpctxof2 hpctxlen]]]].
    assert (hpctxof : on_free_vars_ctx (closedP #|p.(pparams)| xpredT) p.(pcontext)).
    { now rw test_context_k_closed_on_free_vars_ctx in hpctx. }
    assert (Allbr : All (fun br =>
              ((All_local_env (lift_typing1
                  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × inst_typing_pred Γ' t T)%type))
                  (Γ ,,, inst_case_branch_context p br))
               × on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext))%type) brs).
    { eapply All_prod.
      - eapply All2i_All_right; [exact Hbrs|].
        intros i cdecl br (eqbctx & wfbrctx & _ & _).
        rw -(case_branch_context_eq (p := p) eqbctx).
        exact wfbrctx.
      - eapply All_impl; [exact (forallb_All_box _ _ hbrsf)|].
        intros br [h]. move/andP: h => [] h1 _.
        now rw test_context_k_closed_on_free_vars_ctx in h1. }
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (wfpctx' : wf_local Σ (Δ ,,, inst_context σ predctx))
      by exact (wfl_inst wfpctx hΔ hσ).
    assert (hsubp : Σ ;;; Δ ,,, inst_context σ predctx ⊢s ⇑^#|predctx| σ : Γ ,,, predctx)
      by now apply well_subst_app.
    (* the same two facts at the MIRROR predicate [p'] *)
    set (predctx2 := case_predicate_context ci.(ci_ind) mdecl idecl p') in *.
    assert (wfpctx2' : wf_local Σ (Δ ,,, inst_context σ predctx2))
      by exact (wfl_inst wfpctx2 hΔ hσ).
    assert (hsubp2 : Σ ;;; Δ ,,, inst_context σ predctx2 ⊢s ⇑^#|predctx2| σ
                       : Γ ,,, predctx2)
      by now apply well_subst_app.
    simpl.
    (* the type of a match applies the motive to a COMPUTED spine *)
    rw /predctx (inst_case_type (ci := ci) σ isdecl wfp).
    rw -/predctx.
    eapply conv_Case.
    + exact isdecl.
    + exact hsort.
    + rw -epctx.
      cbn. rw inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ).
      1: exact (ihret _ _ wfpctx' hsubp).
      rw /predctx case_predicate_context_length //.
    + exact (csc_inst isdecl Hside hΔ hσ).
    + exact (cbt_inst isdecl wfp Hbrty hΔ hσ).
    + rw -/predctx -(inst_case_type (ci := ci) σ isdecl wfp).
      exact (ihres _ _ hΔ hσ).
    + (* the [p'] mirror of the return type judgement *)
      rw -epctx2.
      cbn. rw inst_up_Upn. relativize (⇑^#|p'.(pcontext)| σ).
      1: exact (ihret' _ _ wfpctx2' hsubp2).
      rw /predctx2 case_predicate_context_length //.
    + exact (csc_inst isdecl Hside' hΔ hσ).
    + exact (cbt_inst isdecl wfp2 Hbrty' hΔ hσ).
    + (* conv_predicate *)
      destruct hp as [hpars3 [huniv [hpctxeq [hpret ihpret]]]].
      assert (hlenp : #|p.(pcontext)| = #|p'.(pcontext)|) by exact (All2_length hpctxeq).
      refine (_, (huniv, (hpctxeq, _))).
      * cbn. rw -!map_app.
        rw /ind_telescope.
        rw -[subst_instance _ _](inst_closedn_ctx σ 0).
        { pose proof (declared_inductive_closed_pars_indices isdecl).
          now rw closedn_subst_instance_context. }
        rw inst_context_telescope.
        rw inst_telescope_upn0.
        exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                 (Q := fun Δ' => convSpec0 typing Σ Δ' )
                 hpars3 (fun t u A _ hc => hc _ _ hΔ hσ hΓ)
                 eq_refl (inst_telescope_cons σ)
                 (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
      * assert (wficp : All_local_env (lift_typing1
                  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × inst_typing_pred Γ' t T)%type))
                  (Γ ,,, PCUICCases.inst_case_predicate_context p))
          by (rw -hpeq; exact wfpctx).
        assert (hcl2 : is_closed_context (Γ ,,, PCUICCases.inst_case_predicate_context p))
          by exact (wf_local_closed_context (Σ := Σ)
                      (wfl_conj_impl Σ _ wficp (fun _ _ _ ht _ => ht))).
        assert (wf2 : wf_local Σ
                  (Δ ,,, inst_context σ (PCUICCases.inst_case_predicate_context p)))
          by exact (wfl_inst wficp hΔ hσ).
        assert (hsub2 : Σ ;;; Δ ,,, inst_context σ (PCUICCases.inst_case_predicate_context p)
                          ⊢s ⇑^#|PCUICCases.inst_case_predicate_context p| σ
                          : Γ ,,, PCUICCases.inst_case_predicate_context p)
          by now apply well_subst_app.
        specialize (ihpret _ _ wf2 hsub2 hcl2).
        rw inst_case_predicate_context_length in ihpret.
        rw (inst_case_predicate_context_inst σ p hpctxof).
        cbn. rw -hlenp !inst_up_Upn. exact ihpret.
    + specialize (ihcc _ _ hΔ hσ hΓ). rw /= map_app in ihcc. exact ihcc.
    + (* conv_branches *)
      exact (conv_branches_inst Allbr hbrs hΔ hσ).
    + specialize (ihrigh _ _ hΔ hσ). cbn in ihrigh.
      rw (inst_case_type (ci := ci) σ isdecl wfp) in ihrigh.
      exact ihrigh.

  (* C14. conv_Proj *)
  - intros Γ  pr c c' u u' mdecl idecl cdecl pdecl args args' sp sp' isdecl
      esp wsp eui cu cu' hlen hps ihps hargs cc icc hcompat Δ σ hΔ hσ hΓ.
    cbn.
    assert (e : (subst0 (c :: List.rev args) (proj_type pdecl)@[u]).[σ]
              = subst0 (c.[σ] :: List.rev (map (inst σ) args)) (proj_type pdecl)@[u]).
    { rw inst_subst0. cbn. rw map_rev. f_equal.
      rw inst_closed. 2: reflexivity.
      rw closedn_subst_instance.
      eapply declared_projection_closed_type in isdecl.
      rw List.length_rev. rw hlen. assumption. }
    rw e. eapply conv_Proj; tea.
    + rw length_map. assumption.
    + (* the conclusion type's sort, transported exactly as the conclusion
         type itself is *)
      specialize (ihps _ _ hΔ hσ). rw e in ihps. exact ihps.
    + (* the node's parameters are duplicated data, walked along the declared
         parameters, which are closed *)
      revert hargs.
      rw -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
      { rw closedn_subst_instance_context.
        exact (declared_inductive_closed_params isdecl). }
      rw inst_context_telescope inst_telescope_upn0.
      intro c0. exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                         (Q := fun Δ' => convSpec0 typing Σ Δ' )
                         c0 (fun t u0 A _ hc => hc _ _ hΔ hσ hΓ)
                         eq_refl (inst_telescope_cons σ)
                         (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
    + exact (icc _ _ hΔ hσ hΓ).

  (* C15. conv_Fix *)
  - intros Γ  mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf hob1 hob2 Δ σ hΔ hσ hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hmf)).
    assert (hdtype : All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) mfix).
    { eapply All_impl; [exact hty1|]. intros d hd.
      destruct hd as [_ (s & hs & _)]. exact (subject_is_open_term hs.1). }
    assert (hfc : is_closed_context (Γ ,,, fix_context mfix))
      by exact (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype).
    assert (wffc : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix)))
      by exact (wfl_inst wfc1 hΔ hσ).
    assert (hsubf : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                      ⊢s up #|mfix| σ : Γ ,,, fix_context mfix).
    { rw -(fix_context_length mfix).
      eapply (well_subst_app_up (Δ' := fix_context mfix)); tea. }
    assert (wffc' : wf_local Σ (Δ ,,, inst_context σ (fix_context mfix')))
      by exact (wfl_inst wfc2 hΔ hσ).
    assert (hsubf' : Σ ;;; Δ ,,, inst_context σ (fix_context mfix')
                       ⊢s up #|mfix'| σ : Γ ,,, fix_context mfix').
    { rw -(fix_context_length mfix').
      eapply (well_subst_app_up (Δ' := fix_context mfix')); tea. }
    cbn. change ((dtype decl).[σ])
      with (dtype (map_def (inst σ) (inst (up #|mfix| σ)) decl)).
    eapply conv_Fix.
    + rw nth_error_map hnth //.
    + exact hΔ.
    + now eapply (guard_inst Fix _ (wfΣ := wfΣ)).
    + now eapply (guard_inst Fix _ (wfΣ := wfΣ)).
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty1
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod1|].
      intros x Hx. unfold on_def_body in *.
      rw fix_context_length length_map /=. rw inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lt_inst Hx wffc hsubf).
      len. rw lift0_inst. now sigma.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty2
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod2|].
      intros x Hx. unfold on_def_body in *.
      rw fix_context_length length_map /=. rw inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lt_inst Hx wffc' hsubf').
      len. rw lift0_inst. now sigma.
    + now eapply inst_wf_fixpoint.
    + now eapply inst_wf_fixpoint.
    + unfold conv_mfixpoint. apply All2_map.
      eapply All2_impl; [exact hmf|].
      (* a definition records the sort of its type, so the comparison shares
         that sort instead of quantifying one *)
      cbn. intros d d' [[cty icty] [[cbod icbod] [[hrarg] [[hname] [hsort]]]]].
      repeat split.
      * exact (icty _ _ hΔ hσ hΓ).
      * rw hlen inst_fix_context_up.
        assert (hsubf2 : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                           ⊢s ⇑^#|fix_context mfix| σ : Γ ,,, fix_context mfix)
          by now apply well_subst_app.
        specialize (icbod _ _ wffc hsubf2 hfc).
        rw fix_context_length in icbod.
        relativize (lift0 _ _); [rw !inst_up_Upn; exact icbod|].
        len. rw lift0_inst. now sigma.
      * exact hrarg.
      * exact hname.
      * exact hsort.
    + eapply (fix_obligations_All_inst Σ wfΣ Γ mfix σ g1 hob1); [|obligations_typed].
      intros ob [[_ ih] [_ ihs]]. cbv beta delta [on_obligation]. rw ob_lambda_inst ob_pi_inst ob_pi_sort_inst. exact (ih _ _ hΔ hσ, ihs _ _ hΔ hσ).
    + eapply (fix_obligations_All_inst Σ wfΣ Γ mfix' σ g2 hob2); [|obligations_typed].
      intros ob [[_ ih] [_ ihs]]. cbv beta delta [on_obligation]. rw ob_lambda_inst ob_pi_inst ob_pi_sort_inst. exact (ih _ _ hΔ hσ, ihs _ _ hΔ hσ).

  (* C16. conv_CoFix *)
  - inst_fix_conv conv_CoFix cofix_guard_inst inst_wf_cofixpoint.

  (* C16b. conv_Prim *)
  - intros Γ  p p' prim_ty cdecl wfΓ hprim hdecl hinv hp hp' hps Δ σ hΔ hσ hΓ.
    cbn. rw inst_prim_type. eapply conv_Prim.
    + exact hΔ.
    + now rw prim_val_tag_map.
    + exact hdecl.
    + now rw prim_val_tag_map.
    + exact (prim_hyps_conj_map Σ _ (Δ := Δ) hp
               (fun t T _ ht => ht _ _ hΔ hσ) (fun s => eq_refl) (fun u hu => hu)).
    + exact (prim_hyps_conj_map Σ _ (Δ := Δ) hp'
               (fun t T _ ht => ht _ _ hΔ hσ) (fun s => eq_refl) (fun u hu => hu)).
    + destruct hps as [i|fl|st|a a' hu [_ ihty] [_ ihdef] hvals].
      1-3: constructor.
      constructor.
      * exact hu.
      * exact (ihty _ _ hΔ hσ hΓ).
      * exact (ihdef _ _ hΔ hσ hΓ).
      * apply All2_map. eapply All2_impl; [exact hvals|].
        intros x y [_ ih]. exact (ih _ _ hΔ hσ hΓ).

  (* C17. conv_beta *)
  - intros Γ  na A t a B sA sB na' A' B' sA' sB' X hB ihB ht iht ha iha hl ihl Δ σ hΔ hσ hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] sA))
      by exact (lt_inst (j := j_vass_s na A sA) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na sA A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rw !subst10_inst !inst_up_Up. eapply conv_beta; tea.
    + eapply ihB; [exact wfext|now eapply well_subst_Up].
    + eapply iht; [exact wfext|now eapply well_subst_Up].
    + exact (iha _ _ hΔ hσ).
    + have h := ihl _ _ hΔ hσ. cbn in h. rw ?inst_up_Up in h. exact h.

  (* C18. conv_zeta *)
  - intros Γ  na A t a B sA sB X ht iht hB ihB Δ σ hΔ hσ hΓ.
    assert (HA : lift_typing0 (typing Σ Δ)
                   (Judge (Some a.[σ]) A.[σ] (Some sA) (Some na.(binder_relevance))))
      by exact (lt_inst (j := Judge (Some a) A (Some sA) (Some na.(binder_relevance))) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vdef na sA a.[σ] A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rw !subst10_inst !inst_up_Up. eapply conv_zeta; tea.
    + eapply iht; [exact wfext|now eapply well_subst_Up'].
    + eapply ihB; [exact wfext|now eapply well_subst_Up'].

  (* C19. conv_rel *)
  - intros Γ  i body decl wfΓ hnth hbody Δ σ hΔ hσ hΓ.
    destruct hσ as [tyσ usσ].
    specialize (usσ _ _ hnth) as h1.
    specialize (h1 _ hbody) as [[x' [decl' [hrel [hnth' [hbo htyp]]]]]|[hexp]].
    + (* the substitution sends [i] to a variable, which is let-bound in Δ *)
      destruct (decl_body decl') as [body'|] eqn:hdecl => //=.
      cbn in hbo. injection hbo as hb.
      assert (e1 : (lift0 (S i) decl.(decl_type)).[σ] = lift0 (S x') decl'.(decl_type)).
      { rw lift0_inst inst_assoc -htyp. now rw rename_inst lift0_inst. }
      assert (e2 : (lift0 (S i) body).[σ] = lift0 (S x') body').
      { rw lift0_inst inst_assoc -hb. now rw rename_inst lift0_inst. }
      cbn. rw hrel e1 e2.
      eapply conv_rel; tea.
    + (* the substitution expands the let-binding *)
      assert (e2 : (lift0 (S i) body).[σ] = (tRel i).[σ]).
      { cbn. rw hexp lift0_inst. now rw inst_assoc. }
      rw e2. eapply conv_Refl.
      specialize (tyσ _ _ hnth). cbn in tyσ |- *. exact tyσ.

  (* C20. conv_iota_rel *)
  - intros Γ  ci mdecl idecl cdecl cnum u args p ps brs br indices predctx ptm
      isdecl hui hindrel ht iht hrel hnthc ctxi enode hret ihret Hside Hbrty hres ihres hnth hlen
      Δ σ hΔ hσ hΓ.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
      by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { pose proof (type_is_open_term ht) as h.
      move: h. cbn. trivial. }
    rw forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts_typing hΓ isdecl hret (csc_strip_inst Hside)
                (cbt_strip_inst Hbrty) hpars)
      as [hpctx [hpreturn [hbrsf [hpctxof hpctxlen]]]].
    pose proof (nth_error_forallb hnth hbrsf) as hbr.
    move/andP: hbr => [] hbctx hbbody.
    assert (hclbctx : closedn_ctx #|p.(pparams)| br.(bcontext)).
    { rw closedn_ctx_on_free_vars.
      now rw test_context_k_closed_on_free_vars_ctx in hbctx. }
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (wfpctx' : wf_local Σ (Δ ,,, inst_context σ predctx))
      by exact (wfl_inst wfpctx hΔ hσ).
    assert (hsubp : Σ ;;; Δ ,,, inst_context σ predctx ⊢s ⇑^#|predctx| σ : Γ ,,, predctx)
      by now apply well_subst_app.
    assert (hlentel : #|args| = context_assumptions
                                  (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))).
    { rw (ctx_inst_length ctxi). now rw context_assumptions_rev. }
    assert (declc : declared_constructor Σ (ci.(ci_ind), cnum) mdecl idecl cdecl)
      by (split; tea).
    simpl.
    rw /predctx (inst_case_type (ci := ci) σ isdecl wfp).
    rw -/predctx.
    assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext))
      by (rw length_skipn hlen; lia).
    rw (inst_iota_red σ p ci.(ci_npar) args br hskip hclbctx).
    eapply conv_iota_rel.
    + exact isdecl.
    + exact hui.
    + exact hindrel.
    + specialize (iht _ _ hΔ hσ). rw /= map_app in iht. exact iht.
    + pose proof (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
                    (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)) as hr'.
      rw /= map_app in hr'. exact hr'.
    + exact hnthc.
    + (* the walk over the node's arguments, along a closed telescope *)
      revert ctxi.
      rw -{2}[cstr_telescope _ _ _ _](inst_closedn_ctx σ 0).
      { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
        - rw closedn_subst_instance_context.
          exact (declared_inductive_closed_params isdecl).
        - rw closedn_subst_instance_context. len.
          exact (declared_constructor_closed_args declc). }
      rw inst_context_telescope inst_telescope_upn0.
      intro c0. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c0 (fun t T _ ht' => ht' _ _ hΔ hσ)
                         eq_refl (inst_telescope_cons σ)
                         (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
    + (* the node's declared type IS the scrutinee's type, on both sides *)
      rw -(inst_cstr_node_type σ declc hlentel) enode /= map_app //.
    + rw -epctx.
      cbn. rw inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ).
      1: exact (ihret _ _ wfpctx' hsubp).
      rw /predctx case_predicate_context_length //.
    + exact (csc_inst isdecl Hside hΔ hσ).
    + exact (cbt_inst isdecl wfp Hbrty hΔ hσ).
    + specialize (ihres _ _ hΔ hσ).
      rw /predctx (inst_case_type (ci := ci) σ isdecl wfp) in ihres.
      exact ihres.
    + rw nth_error_map hnth //.
    + cbn. len.

  (* C21. conv_iota_irrel: proved above as [conv_iota_irrel_inst], kept out
     of line only because of its length. *)
  - exact conv_iota_irrel_inst.

  (* C22. conv_fix *)
  - intros Γ  mfix idx args narg fn arg Targ T ht iht hunf hcstr hnth
      harg iharg hrel Δ σ hΔ hσ hΓ.
    rw !inst_mkApps /=.
    eapply conv_fix.
    + specialize (iht _ _ hΔ hσ). now rw inst_mkApps in iht.
    + now eapply inst_unfold_fix.
    + rw map_aa_arg_inst. now apply is_constructor_inst.
    + rw nth_error_map hnth //.
    + exact (iharg _ _ hΔ hσ).
    + exact (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).

  (* C23. conv_cofix_proj *)
  - intros Γ  pr u pars sp mfix idx args narg fn T ht iht hred ihred hunf
      Δ σ hΔ hσ hΓ.
    rw /= !inst_mkApps /=.
    eapply conv_cofix_proj.
    + specialize (iht _ _ hΔ hσ). cbn in iht. now rw inst_mkApps in iht.
    + specialize (ihred _ _ hΔ hσ). cbn in ihred. now rw inst_mkApps in ihred.
    + now eapply inst_unfold_cofix.

  (* C24. conv_delta *)
  - intros Γ  c decl body isdecl u ht iht hbody Δ σ hΔ hσ hΓ.
    assert (ety : (cst_type decl)@[u].[σ] = (cst_type decl)@[u]).
    { rw inst_closed0 //. rw closedn_subst_instance.
      eapply declared_constant_closed_type; eassumption. }
    assert (ebo : body@[u].[σ] = body@[u]).
    { rw inst_closed0 //. rw closedn_subst_instance.
      eapply declared_constant_closed_body; eassumption. }
    cbn. rw ety ebo. eapply conv_delta; tea.
    specialize (iht _ _ hΔ hσ). cbn in iht. now rw ety in iht.

  (* C25. conv_proj.  As at [conv_iota_rel]: the scrutinee is a constructor
     NODE, the walk over its arguments is a premise, and so is the equation that
     the node's declared type is the type the projection reads. *)
  - intros Γ  pr u pars sp mdecl idecl cdecl pdecl args u' arg T ht iht harg iharg hnth
      declp ctxi enode Δ σ hΔ hσ hΓ.
    assert (hlentel : #|args| = context_assumptions
                                  (cstr_telescope pr.(proj_ind) mdecl cdecl u)).
    { rw (ctx_inst_length ctxi). now rw context_assumptions_rev. }
    cbn. eapply conv_proj.
    + specialize (iht _ _ hΔ hσ). cbn in iht. exact iht.
    + exact (iharg _ _ hΔ hσ).
    + rw nth_error_map hnth //.
    + exact declp.
    + revert ctxi.
      rw -{2}[cstr_telescope _ _ _ _](inst_closedn_ctx σ 0).
      { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
        - rw closedn_subst_instance_context.
          exact (declared_inductive_closed_params declp).
        - rw closedn_subst_instance_context. len.
          exact (declared_constructor_closed_args declp). }
      rw inst_context_telescope inst_telescope_upn0.
      intro c0. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c0 (fun t T' _ ht' => ht' _ _ hΔ hσ)
                         eq_refl (inst_telescope_cons σ)
                         (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
    + rw -(inst_cstr_node_type σ declp hlentel) enode //.

  (* C26. conv_quot_lift.  Both sides are typed as wholes; the reduct's head
     is the argument of a node of the redex, which the substitution moves with
     the node. *)
  - intros Γ  lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
      hlift hkind hmk hmkkind hnode hfa hm3 hq ihq hrel ht iht hu ihu Δ σ hΔ hσ hΓ.
    rw !inst_mkApps.
    eapply conv_quot_lift with (n4 := map_annot_shift inst up σ n4)
      (m3 := map_annot_shift inst up σ m3);
      [exact hlift|exact hkind|exact hmk|exact hmkkind| | | | | | |].
    + cbn. rw hnode inst_mkApps //.
    + cbn. rw hfa //.
    + exact hm3.
    + exact (ihq _ _ hΔ hσ).
    + exact (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
           (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
    + specialize (iht _ _ hΔ hσ). now rw inst_mkApps in iht.
    + specialize (ihu _ _ hΔ hσ). now rw inst_mkApps in ihu.

  (* C27. conv_quot_ind *)
  - intros Γ  ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
      hind hkind hmk hmkkind hnode hfa hq ihq hrel ht iht hu ihu Δ σ hΔ hσ hΓ.
    rw !inst_mkApps.
    eapply conv_quot_ind with (n4 := map_annot_shift inst up σ n4);
      [exact hind|exact hkind|exact hmk|exact hmkkind| | | | | |].
    + cbn. rw hnode inst_mkApps //.
    + cbn. rw hfa //.
    + exact (ihq _ _ hΔ hσ).
    + exact (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
           (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).
    + specialize (iht _ _ hΔ hσ). now rw inst_mkApps in iht.
    + specialize (ihu _ _ hΔ hσ). now rw inst_mkApps in ihu.

  (* C28. conv_PI *)
  - intros Γ  t u A ht iht hu ihu hirr Δ σ hΔ hσ hΓ.
    eapply conv_PI.
    + exact (iht _ _ hΔ hσ).
    + exact (ihu _ _ hΔ hσ).
    + exact (is_irrelevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hirr
               (fun t T _ ht => ht _ _ hΔ hσ) (fun _ => eq_refl)).

  (* C29. conv_η_fun.  The eta expansion is an application NODE, so the
     annotation it carries is lifted along with the two sides. *)
  - intros Γ  na t u A B sA sB X hB ihB ht iht hu ihu c ic Δ σ hΔ hσ hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] sA))
      by exact (lt_inst (j := j_vass_s na A sA) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na sA A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    assert (hΓ' : is_closed_context (Γ ,, vass na sA A)).
    { pose proof (type_is_open_term ht) as hAB. cbn in hAB.
      move/andP: hAB => [] hAo hBo.
      now apply on_free_vars_ctx_snoc_ass. }
    assert (elift : forall v, (lift0 1 v).[⇑ σ] = lift0 1 v.[σ]).
    { intro v. now sigma. }
    assert (ecod : (lift 1 1 B).[⇑ (⇑ σ)] = lift 1 1 B.[⇑ σ]).
    { now sigma. }
    cbn. rw !inst_up_Up. eapply conv_η_fun; tea.
    + eapply ihB; [exact wfext|now eapply well_subst_Up].
    + specialize (iht _ _ hΔ hσ). cbn in iht. rw inst_up_Up in iht. exact iht.
    + specialize (ihu _ _ hΔ hσ). cbn in ihu. rw inst_up_Up in ihu. exact ihu.
    + specialize (ic _ _ wfext (well_subst_Up wfext hσ) hΓ').
      cbn in ic. rw !inst_up_Up in ic. rw !elift ecod in ic. exact ic.

  (* C30. conv_η_record.  The expansion is a constructor NODE: the parameters
     and the projections of the two sides are its arguments. *)
  - intros Γ  t u ind mdecl idecl cdecl univ args isdecl heta ht iht hu ihu
      c ic Δ σ hΔ hσ hΓ.
    cbn. eapply conv_η_record; tea.
    + exact (iht _ _ hΔ hσ).
    + exact (ihu _ _ hΔ hσ).
    + specialize (ic _ _ hΔ hσ hΓ).
      rw !inst_record_eta in ic. exact ic.

  (* C31-C36. the lift rules *)
  - intros Γ  t u A s s' c ic hA ihA hws hle Δ σ hΔ hσ hΓ.
    cbn. eapply conv_Raise; [exact (ic _ _ hΔ hσ hΓ)|exact (ihA _ _ hΔ hσ)|exact hws|exact hle].
  - intros Γ  t u A s s' c ic hA ihA hws hle Δ σ hΔ hσ hΓ.
    eapply conv_Lower; [exact (ic _ _ hΔ hσ hΓ)|exact (ihA _ _ hΔ hσ)|exact hws|exact hle].
  - intros Γ  A A' s s' t t' w1 w2 w3 w4 e1 e2 l1 l2 c ic Δ σ hΔ hσ hΓ.
    cbn. eapply conv_Up; tea. exact (ic _ _ hΔ hσ hΓ).
  - intros Γ  A s s' hA ihA hws hc Δ σ hΔ hσ hΓ.
    cbn. eapply conv_up_refl; tea. exact (ihA _ _ hΔ hσ).
  - intros Γ  A s s' s'' hA ihA w1 w2 l1 l2 Δ σ hΔ hσ hΓ.
    cbn. eapply conv_up_up; tea. exact (ihA _ _ hΔ hσ).
  - intros Γ  na A B sA sB s' X hB ihB hws hle Δ σ hΔ hσ hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] sA))
      by exact (lt_inst (j := j_vass_s na A sA) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na sA A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    cbn. rw !inst_up_Up. eapply conv_up_Prod; tea.
    eapply ihB; [exact wfext|now eapply well_subst_Up].
  - intros Γ  na A B s1 s1' s2 X hB ihB hB' ihB' w1 w2 l Δ σ hΔ hσ hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] s1))
      by exact (lt_inst (j := j_vass_s na A s1) X hΔ hσ).
    pose proof (lift_typing_vass_up (Σ := Σ) HA w1 l) as HA'.
    assert (wfext : wf_local Σ (Δ ,, vass na s1 A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    assert (wfext' : wf_local Σ (Δ ,, vass na s1' (tUp s1 s1' A.[σ])))
      by (constructor; [exact hΔ|exact HA']).
    cbn. rw !inst_up_Up. eapply conv_up_dom; [exact HA| | |exact w1|exact w2|exact l].
    + eapply ihB; [exact wfext|now eapply well_subst_Up].
    + eapply ihB'; [exact wfext'|].
      change (tUp s1 s1' A.[σ]) with (tUp s1 s1' A).[σ].
      change (tUp s1 s1' A.[σ]) with (tUp s1 s1' A).[σ] in wfext'.
      now eapply well_subst_Up.
  (* C38. conv_case_up: instantiation commutes with [lift_predicate]. *)
  - intros Γ  ci p c brs s' T hw hl ht iht hu ihu Δ σ hΔ hσ hΓ.
    specialize (iht _ _ hΔ hσ). specialize (ihu _ _ hΔ hσ). cbn in iht, ihu |- *.
    change (inst_predicate σ (lift_predicate p s')) with (lift_predicate (inst_predicate σ p) s') in iht |- *.
    eapply conv_case_up; [exact hw|exact hl|exact iht|exact ihu].

  (* C39-C40. the block type lift rules *)
  - intros Γ  mfix mfix' idx T ht iht hu ihu hm Δ σ hΔ hσ hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hm)).
    cbn. eapply conv_fix_up; [exact (iht _ _ hΔ hσ)|exact (ihu _ _ hΔ hσ)|].
    unfold conv_mfixpoint_up in *. apply All2_map.
    eapply All2_impl; [exact hm|].
    cbn. intros d d' [[cty icty] [hbod [hrarg [hname hsort]]]].
    repeat split.
    * exact (icty _ _ hΔ hσ hΓ).
    * rw (unbox hbod) hlen. reflexivity.
    * exact (unbox hrarg).
    * exact (unbox hname).
    * exact (unbox hsort).
  - intros Γ  mfix mfix' idx T ht iht hu ihu hm Δ σ hΔ hσ hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hm)).
    cbn. eapply conv_cofix_up; [exact (iht _ _ hΔ hσ)|exact (ihu _ _ hΔ hσ)|].
    unfold conv_mfixpoint_up in *. apply All2_map.
    eapply All2_impl; [exact hm|].
    cbn. intros d d' [[cty icty] [hbod [hrarg [hname hsort]]]].
    repeat split.
    * exact (icty _ _ hΔ hσ hΓ).
    * rw (unbox hbod) hlen. reflexivity.
    * exact (unbox hrarg).
    * exact (unbox hname).
    * exact (unbox hsort).

  (* C41. conv_UpA *)
  - intros Γ T T' s' t' g g' sU ht iht hu ihu cT icT hs cg icg Δ σ hΔ hσ hΓ.
    destruct (typing_tUpA_arity ht) as [s hc].
    have iht' := iht _ _ hΔ hσ. rw (inst_arity_up σ _ _ s' hc) in iht'. cbn [inst] in iht'.
    have ihu' := ihu _ _ hΔ hσ. rw (inst_arity_up σ _ _ s' hc) in ihu'. cbn [inst] in ihu'.
    have icT' := icT _ _ hΔ hσ hΓ. cbn [inst] in icT'.
    have icg' := icg _ _ hΔ hσ hΓ.
    rw (inst_arity_up σ _ _ s' hc). cbn [inst].
    eapply conv_UpA; [exact iht'|exact ihu'|exact icT'|exact hs|exact icg'].
  (* C42. conv_upA_beta *)
  - intros Γ na sA sB A B na' sA' sB' A' B' s s' g a X hB ihB ha iha hc hh ihh hr ihr Δ σ hΔ hσ hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na A.[σ] sA))
      by exact (lt_inst (j := j_vass_s na A sA) X hΔ hσ).
    assert (wfext : wf_local Σ (Δ ,, vass na sA A.[σ]))
      by (constructor; [exact hΔ|exact HA]).
    have hc0 : arity_concl (B' {0 := a}) = Some s by now apply subst_arity_concl.
    have ihr' := ihr _ _ hΔ hσ. rw (inst_up_at σ _ _ s' _ hc0) in ihr'.
    rw !subst10_inst in ihr'. cbn [inst] in ihr'. rw ?inst_up_Up in ihr'.
    have ihh' := ihh _ _ hΔ hσ. cbn [inst] in ihh'. rw ?inst_up_Up in ihh'.
    rw (inst_up_at σ _ _ s' _ hc0) !subst10_inst. cbn [inst]. rw !inst_up_Up.
    eapply conv_upA_beta.
    + exact HA.
    + eapply ihB; [exact wfext|now eapply well_subst_Up].
    + exact (iha _ _ hΔ hσ).
    + now apply inst_arity_concl.
    + exact ihh'.
    + exact ihr'.
  (* C43. conv_up_Ind.  Both nodes are saturated, so the two walks are
     instantiated as in [type_Ind]; a substitution commutes with the lifts of
     [up_shape]. *)
  - intros Γ i u u' args args' mdecl idecl v s' wfΓ hdecl hv hm cu cu' hcmp ha ha'
      hsh hws hle heq Δ σ hΔ hσ hΓ.
    cbn. eapply conv_up_Ind; tea.
    + revert ha. rw /ind_telescope.
      rw -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
      { pose proof (declared_inductive_closed_pars_indices hdecl).
        now rw closedn_subst_instance_context. }
      rw inst_context_telescope inst_telescope_upn0.
      intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ hΔ hσ)
                        eq_refl (inst_telescope_cons σ)
                        (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
    + revert ha'. rw /ind_telescope.
      rw -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
      { pose proof (declared_inductive_closed_pars_indices hdecl).
        now rw closedn_subst_instance_context. }
      rw inst_context_telescope inst_telescope_upn0.
      intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ hΔ hσ)
                        eq_refl (inst_telescope_cons σ)
                        (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
    + apply All2_map. eapply All2_impl; [exact hsh|].
      intros x y []; cbn; constructor.
  (* C44. conv_Construct_irr.  The two typings by induction, the walk as
     for [conv_Construct]. *)
  - intros Γ i k u u' pars pars' fields fields' mdecl idecl cdecl v T wfΓ hdecl hv
      cu cu' hcmp hl hl' ht iht ht' iht' ha Δ σ hΔ hσ hΓ.
    have ih1 := iht _ _ hΔ hσ. have ih2 := iht' _ _ hΔ hσ.
    cbn [inst] in ih1, ih2 |- *. rw !map_app in ih1, ih2 |- *.
    eapply conv_Construct_irr; [exact hΔ|exact hdecl|exact hv|exact cu|exact cu'
      |exact hcmp|now len|now len|exact ih1|exact ih2|].
    rw -!map_app. revert ha.
    rw -{2}[cstr_telescope _ _ _ _](inst_closedn_ctx σ 0).
    { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
      - rw closedn_subst_instance_context.
        exact (declared_inductive_closed_params hdecl).
      - rw closedn_subst_instance_context. len.
        exact (declared_constructor_closed_args hdecl). }
    rw inst_context_telescope inst_telescope_upn0.
    intro c. exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                      (Q := fun Δ' => convSpec0 typing Σ Δ' )
                      c (fun t u0 A _ hc => hc _ _ hΔ hσ hΓ)
                      eq_refl (inst_telescope_cons σ)
                      (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
  - intros Γ ind value T ht iht hv ihv Δ σ hΔ hσ hΓ.
    cbn. rw inst_nat_literal_view.
    eapply conv_nat_view;[exact (iht _ _ hΔ hσ)|].
    pose proof (ihv _ _ hΔ hσ) as viewed.
    now rw inst_nat_literal_view in viewed.
  - intros Γ n p e T hs ihs he ihe Δ σ hΔ hσ hΓ.
    pose proof (ihs _ _ hΔ hσ) as h1. pose proof (ihe _ _ hΔ hσ) as h2.
    cbn [inst] in h1 |- *. eapply conv_str_view;[exact h1|exact h2].
  Unshelve. all: exact wfΣ.
Qed.

(** ** The convenient corollaries *)

Lemma type_inst {Γ Δ σ t A} :
  wf_local Σ Δ ->
  Σ ⨾ Δ ⊢s σ : Γ ->
  Σ ⨾ Γ ⊢ t : A ->
  Σ ⨾ Δ ⊢ t.[σ] : A.[σ].
Proof using wfΣ gc gcc positivity_stable.
  intros hΔ hσ h. exact (fst typing_convSpec0_inst _ _ _ h _ _ hΔ hσ).
Qed.

Lemma convSpec0_inst {Γ Δ σ  t u A} :
  wf_local Σ Δ ->
  Σ ⨾ Δ ⊢s σ : Γ ->
  is_closed_context Γ ->
  @convSpec0 cf gc typing Σ Γ  t u A ->
  @convSpec0 cf gc typing Σ Δ  t.[σ] u.[σ] A.[σ].
Proof using wfΣ gc gcc positivity_stable.
  intros hΔ hσ hΓ h. exact (snd typing_convSpec0_inst _ _ _ _ h _ _ hΔ hσ hΓ).
Qed.

End InstTyping.

End AbstractPositivity.

Set Equations With UIP.
Set Keyed Unification.
Set Default Goal Selector "!".

Open Scope sigma_scope.
