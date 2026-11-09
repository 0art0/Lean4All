(* Distributed under the terms of the MIT license. *)
(** Replacing the temporary, non-eliminable arity view by its completed block. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
  PCUICTyping PCUICCumulativitySpec PCUICCumulSize PCUICGuardSpecification
  PCUICReflect PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnfinishedInductives.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Set Default Goal Selector "!".
Implicit Types (cf : checker_flags).

Inductive completes : global_env -> global_env -> Type :=
| completes_intro Σ kn md :
    declared_minductive Σ kn md ->
    lookup_env Σ kn = Some (InductiveDecl md) ->
    md.(ind_bodies) <> [] ->
    (forall other, declared_minductive Σ kn other -> other = md) ->
    completes (add_global_decl Σ (kn, InductiveDecl (arities_decl md))) Σ.

Lemma completes_inductive Σ Σ' ind md id : completes Σ Σ' ->
  declared_inductive Σ ind md id ->
  ∑ md' id', declared_inductive Σ' ind md' id' ×
    md.(ind_params) = md'.(ind_params) ×
    md.(ind_universes) = md'.(ind_universes) ×
    id.(ind_indices) = id'.(ind_indices) × id.(ind_sort) = id'.(ind_sort) ×
    (* [arities_body] copies the declared relevance across, so a rule that
       reads it, [cumul_iota_rel], keeps it here. *)
    id.(ind_relevance) = id'.(ind_relevance).
Proof.
  intros [Σ0 kn md0 hm hl hn unique] [hd hi].
  (* Compare names, not complete declarations: the latter's equality test
     depends on proof irrelevance for universe-set invariants. *)
  destruct (eq_dec kn (inductive_mind ind)) as [same|different].
  - subst kn.
    assert (details : exists body,
      nth_error md0.(ind_bodies) ind.(inductive_ind) = Some body /\
      md.(ind_params) = md0.(ind_params) /\
      md.(ind_universes) = md0.(ind_universes) /\
      id.(ind_indices) = body.(ind_indices) /\
      id.(ind_sort) = body.(ind_sort) /\
      id.(ind_relevance) = body.(ind_relevance)).
    { destruct hd as [same|present].
      - injection same as same. subst md. cbn in hi. rw nth_error_map in hi.
        destruct (nth_error md0.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:found;
          cbn in hi; [|discriminate]. injection hi as <-.
        exists body. repeat split; assumption || reflexivity.
      - specialize (unique md present). subst md.
        exists id. repeat split; assumption || reflexivity. }
    destruct (nth_error md0.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:found.
    + exists md0, body. repeat split; try assumption.
      all: destruct details as [body' [found' facts]];
        injection found' as <-; tauto.
    + exfalso. destruct details as [body [found' _]]. discriminate.
  - exists md, id. repeat split; try reflexivity; [|exact hi].
    destruct hd as [same|present]; [|exact present].
    injection same as same _. contradiction.

Qed.

Lemma completes_inductive_allowed Σ Σ' ind md id : completes Σ Σ' ->
  declared_inductive Σ ind md id -> id.(ind_kelim) <> None ->
  declared_inductive Σ' ind md id.
Proof.
  intros [Σ0 kn md0 hm hl hne unique] [[he|hd] hi] hn.
  - injection he as he he'. subst kn md. cbn in hi.
    rw nth_error_map in hi.
    destruct (nth_error (ind_bodies md0) (inductive_ind ind)); cbn in hi;
      [|discriminate hi]. injection hi as <-. contradiction hn. reflexivity.
  - split; assumption.
Qed.

Lemma completes_constructor Σ Σ' ref md id cd : completes Σ Σ' ->
  declared_constructor Σ ref md id cd -> declared_constructor Σ' ref md id cd.
Proof.
  intros [Σ0 kn md0 hm hl hne unique] [[[he|hd] hi] hc].
  - injection he as he he'. subst kn md. cbn in hi.
    rw nth_error_map in hi.
    destruct (nth_error (ind_bodies md0) (inductive_ind ref.1)); cbn in hi;
      [|discriminate hi]. injection hi as <-. cbn in hc.
    destruct ref.2; discriminate hc.
  - repeat split; assumption.
Qed.

Lemma completes_projection Σ Σ' ref md id cd pd : completes Σ Σ' ->
  declared_projection Σ ref md id cd pd -> declared_projection Σ' ref md id cd pd.
Proof.
  intros h [hc hp]. split; [eapply completes_constructor; eassumption|exact hp].
Qed.

Lemma completes_constant Σ Σ' c d : completes Σ Σ' ->
  declared_constant Σ c d -> declared_constant Σ' c d.
Proof. intros [] [he|hd]; [discriminate he|exact hd]. Qed.

Lemma completes_check_recursivity_kind Σ Σ' ind k : completes Σ Σ' ->
  check_recursivity_kind (lookup_env Σ) ind k ->
  check_recursivity_kind (lookup_env Σ') ind k.
Proof.
  intros []. unfold check_recursivity_kind, lookup_env. cbn.
  case: eqb_spec => hkn.
  - cbn. destruct (ind_bodies md); [contradiction|]. cbn. now rw andb_false_r.
  - trivial.
Qed.

Lemma completes_wf_fixpoint {cf : checker_flags} Σ Σ' (φ : universes_decl) mfix :
  completes Σ Σ' -> wf_fixpoint ((Σ,φ) : global_env_ext) mfix -> wf_fixpoint ((Σ',φ) : global_env_ext) mfix.
Proof.
  intros hc. unfold wf_fixpoint, wf_fixpoint_gen.
  move/andb_and => [] -> /=.
  destruct map_option_out as [[|ind inds]|]; auto.
  move/andb_and => [] /andb_and [-> hk] hp /=.
  rw (completes_check_recursivity_kind _ _ _ _ hc hk) /=.
  destruct hc. move: hk hp.
  unfold check_recursivity_kind, check_no_projections, lookup_env. cbn.
  case: eqb_spec => hkn.
  - cbn. destruct (ind_bodies md); [contradiction|]. cbn. now rw andb_false_r.
  - auto.
Qed.

Lemma completes_wf_cofixpoint {cf : checker_flags} Σ Σ' (φ : universes_decl) mfix :
  completes Σ Σ' -> wf_cofixpoint ((Σ,φ) : global_env_ext) mfix -> wf_cofixpoint ((Σ',φ) : global_env_ext) mfix.
Proof.
  intros hc. unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct map_option_out as [[|ind inds]|]; auto.
  move/andb_and => [->] /=.
  now apply (completes_check_recursivity_kind _ _ _ _ hc).
Qed.

Definition complete_ty {cf} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) (t T : term) : Type :=
  forall Σ', completes Σ.1 Σ' -> (Σ', Σ.2) ;;; Γ |- t : T.

Definition complete_cu {cf} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) (pb : conv_pb)
  (t u A : term) : Type :=
  forall Σ', completes Σ.1 Σ' -> @cumulSpec0 cf gc typing (Σ', Σ.2) Γ pb t u A.

(** The conjoined relations at which [typing_cumulSpec0_ind] hands over the
    nested premises. *)
Abbreviation TPc Σ :=
  (fun Δ t T => ((Σ ;;; Δ |- t : T) × complete_ty Σ Δ t T)%type).
Abbreviation TPcΣ Σ :=
  (fun (_ : global_env_ext) Δ t T =>
     ((Σ ;;; Δ |- t : T) × complete_ty Σ Δ t T)%type).
Abbreviation CPc Σ pb :=
  (fun Δ t u A => ((@cumulSpec0 _ _ typing Σ Δ pb t u A)
                   × complete_cu Σ Δ pb t u A)%type).

(** ** Un-conjoining helpers.

    Each nested premise arrives at the conjoined relation and has to be pushed
    back down to the plain relation over [Σ']. *)
Section Helpers.
  Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
  Context (Σ0 : global_env) (φ : universes_decl).
  Local Abbreviation Σ := ((Σ0, φ) : global_env_ext).
  Context (Σ' : global_env) (ext : completes Σ0 Σ').
  Local Abbreviation Σx := ((Σ', φ) : global_env_ext).

  Lemma lt_cp Γ j : lift_typing1 (TPc Σ) Γ j -> lift_typing typing Σx Γ j.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. apply lift_typing_impl with (1 := H).
    intros ?? [_ IH]. now apply IH.
  Qed.

  Lemma wfl_cp Γ : All_local_env (lift_typing1 (TPc Σ)) Γ -> wf_local Σx Γ.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. eapply All_local_env_impl; tea. intros ???. now apply lt_cp.
  Qed.

  Lemma odt_cp Γ mfix :
    All (on_def_type (lift_typing1 (TPc Σ)) Γ) mfix ->
    All (on_def_type (lift_typing typing Σx) Γ) mfix.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. eapply All_impl; tea. intros ??. now apply lt_cp.
  Qed.

  Lemma odb_cp types Γ mfix :
    All (on_def_body (lift_typing1 (TPc Σ)) types Γ) mfix ->
    All (on_def_body (lift_typing typing Σx) types Γ) mfix.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. eapply All_impl; tea. intros ??. now apply lt_cp.
  Qed.

  Lemma ctxi_cp Γ args Δ :
    ctx_inst (TPcΣ Σ Σ) Γ args Δ -> ctx_inst (typing Σx) Γ args Δ.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. eapply ctx_inst_impl; tea. intros ?? [_ IH]. now apply IH.
  Qed.

  Lemma csc_cp Γ ci p ps mdecl idecl indices predctx :
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 (TPc Σ)) Δ)
      (TPcΣ Σ) Σ Γ ci p ps mdecl idecl indices predctx ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σx Γ ci p ps
      mdecl idecl indices predctx.
  Proof using cf gc Σ0 φ Σ' ext.
    intros []. econstructor; tea.
    - destruct ext; assumption.
    - now apply wfl_cp.
    - now apply ctxi_cp.
  Qed.

  Lemma cbt_cp Γ ci p ps mdecl idecl ptm brs :
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 (TPc Σ)) Δ)
      (TPcΣ Σ) Σ Γ ci p ps mdecl idecl ptm brs ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σx Γ ci p ps
      mdecl idecl ptm brs.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [wf_brs brs_ty]. econstructor; tea.
    eapply All2i_impl; tea. cbn.
    intros i cdecl br [Hctx [Hwf [[_ Hbod] [_ Hty]]]].
    split; [exact Hctx|].
    split; [now apply wfl_cp|].
    split; auto.
  Qed.

  Lemma prim_cp Γ p :
    primitive_typing_hyps (TPcΣ Σ) Σ Γ p -> primitive_typing_hyps typing Σx Γ p.
  Proof using cf gc Σ0 φ Σ' ext.
    intro h. destruct h as [i|f|s|a wfl [_ hty] [_ hdef] hvalue].
    1-3: constructor.
    constructor.
    - destruct ext; assumption.
    - now apply hty.
    - now apply hdef.
    - eapply All_impl; tea. now intros ? [_ IH].
  Qed.

  Lemma isrel_cp Γ A : is_relevant (TPcΣ Σ) Σ Γ A -> is_relevant typing Σx Γ A.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma isirrel_cp Γ A : is_irrelevant (TPcΣ Σ) Σ Γ A -> is_irrelevant typing Σx Γ A.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma all3_cp Γ l1 l2 l3 :
    All3 (CPc Σ Conv Γ) l1 l2 l3 ->
    All3 (fun t u A => @cumulSpec0 cf gc typing Σx Γ Conv t u A) l1 l2 l3.
  Proof using cf gc Σ0 φ Σ' ext.
    induction 1; constructor; auto. now destruct r as [_ IH].
  Qed.

  Lemma cumul_ctx_inst_cp Γ inst inst' Δ :
    cumul_ctx_inst (CPc Σ Conv) Γ inst inst' Δ ->
    cumul_ctx_inst (fun Γ t u A => @cumulSpec0 cf gc typing Σx Γ Conv t u A)
      Γ inst inst' Δ.
  Proof using cf gc Σ0 φ Σ' ext.
    intro h. refine (cumul_ctx_inst_impl h _).
    intros t u A [_ ih]. exact (ih Σ' ext).
  Qed.

  (* The walk that [cumul_predicate] and [cumul_Proj] use is now the same
     [cumul_ctx_inst_cp] as the one the two saturated congruences use: their
     lists are plain terms, since the scrutinee's type is a saturated node, so
     the separate spine version is gone. *)

  Lemma cumpred_cp Γ p p' ptel ps :
    cumul_predicate (CPc Σ Conv) (compare_universe Σ Conv) Γ p p' ptel ps ->
    cumul_predicate (fun Γ t u A => @cumulSpec0 cf gc typing Σx Γ Conv t u A)
      (compare_universe Σx Conv) Γ p p' ptel ps.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [Hpars [[Huniv] [Hctx [_ Hret]]]].
    refine (_ , (_ , (Hctx , _))).
    - now apply cumul_ctx_inst_cp.
    - constructor. eapply cmp_universe_instance_impl; tea.
      destruct ext; intros x y h; exact h.
    - now apply Hret.
  Qed.

  Lemma cumbrs_cp Γ p brs brs' typs :
    cumul_branches (CPc Σ Conv) Γ p brs brs' typs ->
    cumul_branches (fun Γ t u A => @cumulSpec0 cf gc typing Σx Γ Conv t u A)
      Γ p brs brs' typs.
  Proof using cf gc Σ0 φ Σ' ext.
    unfold cumul_branches, cumul_branch.
    induction 1; constructor; auto.
    destruct r as [Hctx [_ IH]]. split; auto.
  Qed.

  Lemma csort_cp pb s s' : compare_sort Σ pb s s' -> compare_sort Σx pb s s'.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.

  Lemma lsort_cp s s' : leq_sort (global_ext_constraints Σ) s s' ->
    leq_sort (global_ext_constraints Σx) s s'.
  Proof using cf Σ0 φ Σ' ext. exact (csort_cp Cumul s s'). Qed.

  (** As in [PCUICCumulSize.all2_mfix_conj]: the element predicate mentions
      [fix_context mfix], the very list the [All2] ranges over, so the
      induction has to be run with that context as a separate parameter. *)
  Lemma all2_mfix_cp Γ Δ (mfix mfix' : mfixpoint) :
    All2 (fun d d' =>
      (CPc Σ Conv Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (CPc Σ Conv (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (compare_sort Σ Conv d.(dsort) d'.(dsort))) mfix mfix' ->
    All2 (fun d d' =>
      (@cumulSpec0 cf gc typing Σx Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (@cumulSpec0 cf gc typing Σx (Γ ,,, Δ) Conv d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (compare_sort Σx Conv d.(dsort) d'.(dsort))) mfix mfix'.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [[_ Hbod] [Hrarg [Hname Hsort]]]].
      refine (_ , (_ , (Hrarg , (Hname , box (csort_cp Conv _ _ (unbox Hsort)))))).
      + now apply Hty.
      + now apply Hbod.
    - exact IH.
  Qed.

  Lemma cummfix_cp Γ (mfix mfix' : mfixpoint) :
    cumul_mfixpoint (CPc Σ Conv) (compare_sort Σ Conv) Γ mfix mfix' ->
    cumul_mfixpoint (fun Γ t u A => @cumulSpec0 cf gc typing Σx Γ Conv t u A)
      (compare_sort Σx Conv) Γ mfix mfix'.
  Proof using cf gc Σ0 φ Σ' ext.
    exact (all2_mfix_cp Γ (fix_context mfix) mfix mfix').
  Qed.

  Lemma cummfix_up_cp Γ (mfix mfix' : mfixpoint) :
    cumul_mfixpoint_up (CPc Σ Conv) (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
    cumul_mfixpoint_up (fun Γ t u A => @cumulSpec0 cf gc typing Σx Γ Conv t u A)
      (leq_sort (global_ext_constraints Σx)) Γ mfix mfix'.
  Proof using cf gc Σ0 φ Σ' ext.
    unfold cumul_mfixpoint_up.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [Hbody [Hrarg [Hname Hsort]]]].
      refine (_ , (Hbody , (Hrarg , (Hname , box (lsort_cp _ _ (unbox Hsort)))))).
      now apply Hty.
    - exact IH.
  Qed.

  (** Side conditions that mention the global environment only through the
      universe graph or through a lookup. *)
  Lemma wfsort_cp s : wf_sort Σ s -> wf_sort Σx s.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.

  Lemma wfuniv_cp u : wf_universe Σ u -> wf_universe Σx u.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.

  Lemma cie_cp ctrs u :
    consistent_instance_ext Σ ctrs u -> consistent_instance_ext Σx ctrs u.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.

  Lemma cumprims_cp Γ p p' :
    cumul_prims (CPc Σ Conv) (compare_universe Σ Conv) Γ p p' ->
    cumul_prims (fun Γ t u A => @cumulSpec0 cf gc typing Σx Γ Conv t u A)
      (compare_universe Σx Conv) Γ p p'.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [i|f|st|a a' hu [_ hty] [_ hdef] hvals].
    1-3: constructor.
    constructor.
    - destruct ext; trivial.
    - now apply hty.
    - now apply hdef.
    - eapply All2_impl; tea. now intros ? ? [_ IH].
  Qed.

  Lemma cui_cp u u' :
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cmp_universe_instance (compare_universe Σx Conv) u u'.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.



  Lemma wffix_cp mfix : wf_fixpoint Σ mfix -> wf_fixpoint Σx mfix.
  Proof using cf Σ0 φ Σ' ext. apply (completes_wf_fixpoint Σ0 Σ' φ); tea. Qed.

  Lemma wfcofix_cp mfix : wf_cofixpoint Σ mfix -> wf_cofixpoint Σx mfix.
  Proof using cf Σ0 φ Σ' ext. apply (completes_wf_cofixpoint Σ0 Σ' φ); tea. Qed.

  Lemma fixg_cp Γ mfix : fix_guard Σ Γ mfix -> fix_guard Σx Γ mfix.
  Proof using cf gc gcc Σ0 φ Σ' ext positivity_stable. destruct ext; exact (fix_guard_complete (Σ, φ) kn md Γ mfix d). Qed.

  Lemma obs_cp Γ mfix : fix_guard Σ Γ mfix ->
    All (fun ob => TPc Σ Γ (ob_lambda ob) (ob_pi ob) × TPc Σ Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix) ->
    All (fun ob => (Σx ;;; Γ |- ob_lambda ob : ob_pi ob) × (Σx ;;; Γ |- ob_pi ob : tSort (ob_pi_sort ob))) (guard_obligations Σx mfix).
  Proof using cf gc gcc Σ0 φ Σ' ext.
    destruct ext. intros hg H.
    eapply (PCUICGuardObligations.fix_obligations_All_arities (Σ, φ) kn md Γ mfix d hg).
    eapply All_impl; [exact H|]. intros ob [[_ IH1] [_ IH2]]. split; [now apply IH1|now apply IH2].
  Qed.

  Lemma cofixg_cp Γ mfix : cofix_guard Σ Γ mfix -> cofix_guard Σx Γ mfix.
  Proof using cf gc gcc Σ0 φ Σ' ext positivity_stable. destruct ext; exact (cofix_guard_complete (Σ, φ) kn md Γ mfix d). Qed.

  Lemma dconst_cp c decl : declared_constant Σ c decl -> declared_constant Σx c decl.
  Proof using cf Σ0 φ Σ' ext. intro; eapply completes_constant; tea. Qed.


  Lemma dctor_cp ref mdecl idecl cdecl :
    declared_constructor Σ ref mdecl idecl cdecl ->
    declared_constructor Σx ref mdecl idecl cdecl.
  Proof using cf Σ0 φ Σ' ext. intro; eapply completes_constructor; tea. Qed.

  Lemma dproj_cp ref mdecl idecl cdecl pdecl :
    declared_projection Σ ref mdecl idecl cdecl pdecl ->
    declared_projection Σx ref mdecl idecl cdecl pdecl.
  Proof using cf Σ0 φ Σ' ext. intro; eapply completes_projection; tea. Qed.

  Lemma primc_cp t k : primitive_constant Σ t = Some k -> primitive_constant Σx t = Some k.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.

  Lemma dcase_cp Γ ci p ps md id indices predctx wfl ty :
    declared_inductive Σ ci.(ci_ind) md id ->
    case_side_conditions wfl ty Σ Γ ci p ps md id indices predctx ->
    declared_inductive Σx ci.(ci_ind) md id.
  Proof using cf Σ0 φ Σ' ext.
    intros hd hc. eapply completes_inductive_allowed; [exact ext|exact hd|].
    now eapply case_side_conditions_not_unfinished.
  Qed.
End Helpers.

Create HintDb cp.
#[local] Hint Resolve lt_cp wfl_cp odt_cp odb_cp ctxi_cp csc_cp cbt_cp
  prim_cp isrel_cp isirrel_cp all3_cp cumul_ctx_inst_cp
  cumpred_cp cumbrs_cp cummfix_cp cummfix_up_cp cumprims_cp
  wfsort_cp wfuniv_cp cie_cp csort_cp lsort_cp cui_cp
  wffix_cp wfcofix_cp fixg_cp cofixg_cp obs_cp
  dcase_cp dconst_cp dctor_cp dproj_cp primc_cp : cp.

(** Specialize recursive transport hypotheses at the completed environment. *)
Ltac spec_ih :=
  repeat match goal with
  | H : forall Σ'' : global_env, completes _ Σ'' -> _ |- _ =>
      specialize (H _ ltac:(eassumption))
  end.

Theorem completion_all {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ0 : global_env) (φ : universes_decl) :
  (forall Γ t T, (Σ0, φ) ;;; Γ |- t : T -> complete_ty (Σ0, φ) Γ t T)
  × (forall Γ pb t u A, @cumulSpec0 cf gc typing (Σ0, φ) Γ pb t u A ->
       complete_cu (Σ0, φ) Γ pb t u A).
Proof.
  apply typing_cumulSpec0_ind; unfold complete_ty, complete_cu.
  all: intros; spec_ih.
  (* --- the 14 typing constructors ------------------------------------ *)
  - eapply type_Rel; eauto with cp.
  - eapply type_Sort; eauto with cp.
  - eapply type_Prod; eauto with cp.
  - eapply type_Lambda; eauto with cp.
  - eapply type_LetIn; eauto with cp.
  - eapply type_App; eauto with cp.
  - eapply type_Const; eauto with cp.
  - match goal with
    | hd : declared_inductive _ _ _ _ |- _ =>
      destruct (completes_inductive _ _ _ _ _ ltac:(eassumption) hd)
        as [md' [id' [hd' [hp [hu [hi [hs hrel]]]]]]]
    end.
    rw hs. eapply type_Ind; eauto with cp.
    + rw -hu. eauto with cp.
    + unfold ind_telescope. rw -hp -hi. eauto with cp.
  - eapply type_Construct; eauto with cp.
  - eapply type_Case; eauto with cp.
  - eapply type_Proj; eauto with cp.
  - eapply type_Fix; eauto with cp.
  - eapply type_CoFix; eauto with cp.
  - eapply type_Prim; eauto with cp.
  - eapply type_Conv; eauto with cp.
  - eapply type_Up; eauto with cp.
  - eapply type_Raise; eauto with cp.
  - eapply type_Lower; eauto with cp.
  (* --- the 30 cumulSpec0 constructors --------------------------------- *)
  - eapply cumul_Trans; eauto with cp.
  - eapply cumul_Sym; eauto with cp.
  - eapply cumul_Refl; eauto with cp.
  - eapply cumul_Cumul; eauto with cp.
  - match goal with
    | hd : declared_inductive _ _ _ _ |- _ =>
      destruct (completes_inductive _ _ _ _ _ ltac:(eassumption) hd)
        as [md' [id' [hd' [hp [hu [hi [hs hrel]]]]]]]
    end.
    rw hs. eapply cumul_Ind; eauto with cp.
    + rw -hu. eauto with cp.
    + rw -hu. eauto with cp.
    + unfold ind_telescope. rw -hp -hi. eauto with cp.
  - eapply cumul_Construct; eauto with cp.
  - eapply cumul_Sort; eauto with cp.
  - eapply cumul_Const; eauto with cp.
  - eapply cumul_App; eauto with cp.
  - eapply cumul_Lambda; eauto with cp.
  - eapply cumul_Prod; eauto with cp.
  - eapply cumul_LetIn; eauto with cp.
  - eapply cumul_Case; eauto with cp.
  - eapply cumul_Proj; eauto with cp.
  - eapply cumul_Fix; eauto with cp.
  - eapply cumul_CoFix; eauto with cp.
  - eapply cumul_Prim; eauto with cp.
  - eapply cumul_beta; eauto with cp.
  - eapply cumul_zeta; eauto with cp.
  - eapply cumul_rel; eauto with cp.
  (* the declared relevance is an equation on [idecl], carried across
     unchanged *)
  - eapply cumul_iota_rel; eauto with cp.
  - eapply cumul_iota_irrel; eauto with cp.
  - eapply cumul_fix; eauto with cp.
  (* The two iota rules carry the side conditions [dcase_cp] reads to see
     that the block is finished, so their declaration crosses by itself. *)
  - eapply cumul_cofix_proj; eauto with cp.
  - eapply cumul_delta; eauto with cp.
  - eapply cumul_proj; eauto with cp.
  - eapply cumul_quot_lift; eauto with cp.
  - eapply cumul_quot_ind; eauto with cp.
  - eapply cumul_PI; eauto with cp.
  - eapply cumul_η_fun; eauto with cp.
  - eapply cumul_η_record; eauto with cp.
  - eapply cumul_Raise; eauto with cp.
  - eapply cumul_Lower; eauto with cp.
  - eapply cumul_Up; eauto with cp.
  - eapply cumul_up_refl; eauto with cp.
  - eapply cumul_up_up; eauto with cp.
  - eapply cumul_up_Prod; eauto with cp.
  - eapply cumul_up_dom; eauto with cp.
  - eapply cumul_case_up; eauto with cp.
  - eapply cumul_fix_up; eauto with cp.
  - eapply cumul_cofix_up; eauto with cp.
Qed.


Lemma typing_complete {cf} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {kn md Γ t T} :
  wf Σ -> declared_minductive Σ kn md -> md.(ind_bodies) <> [] ->
  arities_env Σ kn md ;;; Γ |- t : T -> Σ ;;; Γ |- t : T.
Proof.
  intros hw hd hn ht.
  pose proof (hl := hd).
  unshelve eapply declared_minductive_to_gen in hl; tea.
  assert (unique : forall other, declared_minductive Σ kn other -> other = md).
  { intros other present.
    pose proof (declared_minductive_to_gen (wfΣ := hw) present) as lookup.
    unfold declared_minductive_gen in lookup, hl. rewrite hl in lookup. now injection lookup. }
  destruct Σ as [Σ φ].
  exact ((completion_all _ _).1 _ _ _ ht Σ (completes_intro _ _ _ hd hl hn unique)).
Qed.

Lemma cumul_complete {cf} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {kn md Γ pb t u T} :
  wf Σ -> declared_minductive Σ kn md -> md.(ind_bodies) <> [] ->
  cumulSpec0 typing (arities_env Σ kn md) Γ pb t u T ->
  cumulSpec0 typing Σ Γ pb t u T.
Proof.
  intros hw hd hn ht.
  pose proof (hl := hd).
  unshelve eapply declared_minductive_to_gen in hl; tea.
  assert (unique : forall other, declared_minductive Σ kn other -> other = md).
  { intros other present.
    pose proof (declared_minductive_to_gen (wfΣ := hw) present) as lookup.
    unfold declared_minductive_gen in lookup, hl. rewrite hl in lookup. now injection lookup. }
  destruct Σ as [Σ φ].
  exact ((completion_all _ _).2 _ _ _ _ _ ht Σ (completes_intro _ _ _ hd hl hn unique)).
Qed.

End AbstractPositivity.

Set Default Goal Selector "!".

Ltac spec_ih :=
  repeat match goal with
  | H : forall Σ'' : global_env, completes _ Σ'' -> _ |- _ =>
      specialize (H _ ltac:(eassumption))
  end.

Abbreviation TPc Σ :=
  (fun Δ t T => ((Σ ;;; Δ |- t : T) × complete_ty Σ Δ t T)%type).
Abbreviation TPcΣ Σ :=
  (fun (_ : global_env_ext) Δ t T =>
     ((Σ ;;; Δ |- t : T) × complete_ty Σ Δ t T)%type).
Abbreviation CPc Σ pb :=
  (fun Δ t u A => ((@cumulSpec0 _ _ typing Σ Δ pb t u A)
                   × complete_cu Σ Δ pb t u A)%type).
Create HintDb cp.
