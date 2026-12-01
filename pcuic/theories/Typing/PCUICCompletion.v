(* Distributed under the terms of the MIT license. *)
(** Replacing the temporary, non-eliminable arity view by its completed block. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
  PCUICTyping PCUICCumulativitySpec PCUICCumulSize PCUICGuardSpecification
  PCUICNatLiteralShape PCUICReflect PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnfinishedInductives.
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
       reads it, [conv_iota_rel], keeps it here. *)
    id.(ind_relevance) = id'.(ind_relevance) ×
    (* [arities_decl] declares no variance, so a variance read by
       [conv_up_Ind] is the completed block's. *)
    (forall v, md.(ind_variance) = Some v -> md'.(ind_variance) = Some v).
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
      id.(ind_relevance) = body.(ind_relevance) /\
      (forall v, md.(ind_variance) = Some v -> md0.(ind_variance) = Some v)).
    { destruct hd as [same|present].
      - injection same as same. subst md. cbn in hi. rw nth_error_map in hi.
        destruct (nth_error md0.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:found;
          cbn in hi; [|discriminate]. injection hi as <-.
        exists body. do 6 (split; [assumption || reflexivity|]).
        intros v hv. discriminate hv.
      - specialize (unique md present). subst md.
        exists id. do 6 (split; [assumption || reflexivity|]).
        intros v hv. exact hv. }
    destruct (nth_error md0.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:found.
    + exists md0, body. repeat split; try assumption.
      all: destruct details as [body' [found' facts]];
        injection found' as <-; tauto.
    + exfalso. destruct details as [body [found' _]]. discriminate.
  - exists md, id. repeat split; try reflexivity; try (intros v hv; exact hv); [|exact hi].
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

Lemma completes_inductive_variance Σ Σ' ind md id v : completes Σ Σ' ->
  declared_inductive Σ ind md id -> md.(ind_variance) = Some v ->
  declared_inductive Σ' ind md id.
Proof.
  intros [Σ0 kn md0 hm hl hne unique] [[he|hd] hi] hv.
  - injection he as he he'. subst kn md. cbn in hv. discriminate hv.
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

(** A temporary arity cannot be the completed family of a literal. *)
Lemma completes_literal_lookup Σ Σ' key md
 (view : literal_nat_rule_view key md) :
 completes Σ Σ' -> lookup_env Σ key = Some (InductiveDecl md) ->
 lookup_env Σ' key = Some (InductiveDecl md).
Proof.
 intros [original name block present found nonempty unique] lookup.
 unfold lookup_env,add_global_decl in lookup.
 cbn [declarations lookup_global fst snd] in lookup.
 destruct (eqb_spec key name) as [same|different].
 - subst name. injection lookup as <-.
   exfalso. exact (literal_rule_arities_rejected _ _ view).
 - exact lookup.
Qed.

Lemma completes_string_registered Σ Σ' n : completes Σ Σ' ->
  string_registered Σ n -> string_registered Σ' n.
Proof.
  intros [original name block present found nonempty unique] h.
  unfold string_registered in *. destruct (andb_prop _ _ h) as [hu hb].
  apply andb_true_intro; split; [exact hu|].
  eapply forallb_impl; [|exact hb]. intros k _.
  unfold registered_inductive, lookup_env, add_global_decl.
  cbn [declarations lookup_global fst snd].
  destruct (eqb_spec k.(inductive_mind) name) as [e|_]; intros hk; [|exact hk].
  rewrite e. unfold lookup_env in found. rewrite found.
  cbn [arities_decl ind_bodies] in hk. rewrite nth_error_map in hk.
  destruct nth_error; [reflexivity|discriminate].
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
  forall Σ', completes Σ.1 Σ' -> (Σ', Σ.2) ⨾ Γ ⊢ t : T.

Definition complete_cu {cf} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
  (t u A : term) : Type :=
  forall Σ', completes Σ.1 Σ' -> @convSpec0 cf gc typing (Σ', Σ.2) Γ  t u A.

(** The conjoined relations at which [typing_convSpec0_ind] hands over the
    nested premises. *)
Abbreviation TPc Σ :=
  (fun Δ t T => ((Σ ;;; Δ |- t : T) × complete_ty Σ Δ t T)%type).
Abbreviation TPcΣ Σ :=
  (fun (_ : global_env_ext) Δ t T =>
     ((Σ ;;; Δ |- t : T) × complete_ty Σ Δ t T)%type).
Abbreviation CPc Σ  :=
  (fun Δ t u A => ((@convSpec0 _ _ typing Σ Δ  t u A)
                   × complete_cu Σ Δ  t u A)%type).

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
    All3 (CPc Σ  Γ) l1 l2 l3 ->
    All3 (fun t u A => @convSpec0 cf gc typing Σx Γ  t u A) l1 l2 l3.
  Proof using cf gc Σ0 φ Σ' ext.
    induction 1; constructor; auto. now destruct r as [_ IH].
  Qed.

  Lemma conv_ctx_inst_cp Γ inst inst' Δ :
    conv_ctx_inst (CPc Σ ) Γ inst inst' Δ ->
    conv_ctx_inst (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      Γ inst inst' Δ.
  Proof using cf gc Σ0 φ Σ' ext.
    intro h. refine (conv_ctx_inst_impl h _).
    intros t u A [_ ih]. exact (ih Σ' ext).
  Qed.

  (* The walk that [conv_predicate] and [conv_Proj] use is now the same
     [conv_ctx_inst_cp] as the one the two saturated congruences use: their
     lists are plain terms, since the scrutinee's type is a saturated node, so
     the separate spine version is gone. *)

  Lemma conv_predicate_cp Γ p p' ptel ps :
    conv_predicate (CPc Σ ) (eq_universe Σ ) Γ p p' ptel ps ->
    conv_predicate (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (eq_universe Σx ) Γ p p' ptel ps.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [Hpars [[Huniv] [Hctx [_ Hret]]]].
    refine (_ , (_ , (Hctx , _))).
    - now apply conv_ctx_inst_cp.
    - constructor. eapply cmp_universe_instance_impl; tea.
      destruct ext; intros x y h; exact h.
    - now apply Hret.
  Qed.

  Lemma conv_branches_cp Γ p brs brs' typs :
    conv_branches (CPc Σ ) Γ p brs brs' typs ->
    conv_branches (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      Γ p brs brs' typs.
  Proof using cf gc Σ0 φ Σ' ext.
    unfold conv_branches, conv_branch.
    induction 1; constructor; auto.
    destruct r as [Hctx [_ IH]]. split; auto.
  Qed.

  Lemma csort_cp  s s' : eq_sort Σ  s s' -> eq_sort Σx  s s'.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.

  Lemma lsort_cp s s' : leq_sort (global_ext_constraints Σ) s s' ->
    leq_sort (global_ext_constraints Σx) s s'.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.

  (** As in [PCUICCumulSize.all2_mfix_conj]: the element predicate mentions
      [fix_context mfix], the very list the [All2] ranges over, so the
      induction has to be run with that context as a separate parameter. *)
  Lemma all2_mfix_cp Γ Δ (mfix mfix' : mfixpoint) :
    All2 (fun d d' =>
      (CPc Σ  Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (CPc Σ  (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (eq_sort Σ  d.(dsort) d'.(dsort))) mfix mfix' ->
    All2 (fun d d' =>
      (@convSpec0 cf gc typing Σx Γ  d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (@convSpec0 cf gc typing Σx (Γ ,,, Δ)  d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (eq_sort Σx  d.(dsort) d'.(dsort))) mfix mfix'.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [[_ Hbod] [Hrarg [Hname Hsort]]]].
      refine (_ , (_ , (Hrarg , (Hname , box (csort_cp  _ _ (unbox Hsort)))))).
      + now apply Hty.
      + now apply Hbod.
    - exact IH.
  Qed.

  Lemma conv_mfixpoint_cp Γ (mfix mfix' : mfixpoint) :
    conv_mfixpoint (CPc Σ ) (eq_sort Σ ) Γ mfix mfix' ->
    conv_mfixpoint (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (eq_sort Σx ) Γ mfix mfix'.
  Proof using cf gc Σ0 φ Σ' ext.
    exact (all2_mfix_cp Γ (fix_context mfix) mfix mfix').
  Qed.

  Lemma conv_mfixpoint_up_cp Γ (mfix mfix' : mfixpoint) :
    conv_mfixpoint_up (CPc Σ ) (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
    conv_mfixpoint_up (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (leq_sort (global_ext_constraints Σx)) Γ mfix mfix'.
  Proof using cf gc Σ0 φ Σ' ext.
    unfold conv_mfixpoint_up.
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

  Lemma conv_prims_cp Γ p p' :
    conv_prims (CPc Σ ) (eq_universe Σ ) Γ p p' ->
    conv_prims (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (eq_universe Σx ) Γ p p'.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [i|f|st|a a' hu [_ hty] [_ hdef] hvals].
    1-3: constructor.
    constructor.
    - destruct ext; trivial.
    - now apply hty.
    - now apply hdef.
    - eapply All2_impl; tea. now intros ? ? [_ IH].
  Qed.

  Lemma cuiv_cp v u u' :
    cmp_universe_instance_variance (eq_universe Σ ) v u u' ->
    cmp_universe_instance_variance (eq_universe Σx ) v u u'.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.

  Lemma cui_cp u u' :
    cmp_universe_instance (eq_universe Σ ) u u' ->
    cmp_universe_instance (eq_universe Σx ) u u'.
  Proof using cf Σ0 φ Σ' ext. destruct ext; trivial. Qed.



  Lemma wffix_cp mfix : wf_fixpoint Σ mfix -> wf_fixpoint Σx mfix.
  Proof using cf Σ0 φ Σ' ext. apply (completes_wf_fixpoint Σ0 Σ' φ); tea. Qed.

  Lemma wfcofix_cp mfix : wf_cofixpoint Σ mfix -> wf_cofixpoint Σx mfix.
  Proof using cf Σ0 φ Σ' ext. apply (completes_wf_cofixpoint Σ0 Σ' φ); tea. Qed.

  Lemma fixg_cp Γ mfix : fix_guard Σ Γ mfix -> fix_guard Σx Γ mfix.
  Proof using cf gc gcc Σ0 φ Σ' ext positivity_stable. destruct ext; exact (fix_guard_complete (Σ, φ) kn md Γ mfix d). Qed.

  Lemma obs_cp Γ mfix : fix_guard Σ Γ mfix ->
    All (fun ob => TPc Σ Γ (ob_lambda ob) (ob_pi ob) × TPc Σ Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix) ->
    All (fun ob => (Σx ⨾ Γ ⊢ ob_lambda ob : ob_pi ob) × (Σx ⨾ Γ ⊢ ob_pi ob : tSort (ob_pi_sort ob))) (guard_obligations Σx mfix).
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
  prim_cp isrel_cp isirrel_cp all3_cp conv_ctx_inst_cp
  conv_predicate_cp conv_branches_cp conv_mfixpoint_cp conv_mfixpoint_up_cp conv_prims_cp
  wfsort_cp wfuniv_cp cie_cp csort_cp lsort_cp cui_cp cuiv_cp
  wffix_cp wfcofix_cp fixg_cp   cofixg_cp obs_cp
  dcase_cp dconst_cp dctor_cp dproj_cp primc_cp : cp.

(** Specialize recursive transport hypotheses at the completed environment. *)
Ltac spec_ih :=
  repeat match goal with
  | H : forall Σ'' : global_env, completes _ Σ'' -> _ |- _ =>
      specialize (H _ ltac:(eassumption))
  end.

Theorem completion_all {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ0 : global_env) (φ : universes_decl) :
  (forall Γ t T, (Σ0, φ) ⨾ Γ ⊢ t : T -> complete_ty (Σ0, φ) Γ t T)
  × (forall Γ  t u A, @convSpec0 cf gc typing (Σ0, φ) Γ  t u A ->
       complete_cu (Σ0, φ) Γ  t u A).
Proof.
  apply typing_convSpec0_ind; unfold complete_ty, complete_cu.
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
  - eapply type_UpA; eauto with cp.
  - eapply type_Nat with (view := view);[eauto with cp|].
    eapply completes_literal_lookup;[exact view|eassumption|exact H].
  - eapply type_Str; [eauto with cp| |eauto with cp].
    eapply completes_string_registered; eassumption.
  (* --- the 30 convSpec0 constructors --------------------------------- *)
  - eapply conv_Trans; eauto with cp.
  - eapply conv_Sym; eauto with cp.
  - eapply conv_Refl; eauto with cp.
  - eapply conv_Conv; eauto with cp.
  - match goal with
    | hd : declared_inductive _ _ _ _ |- _ =>
      destruct (completes_inductive _ _ _ _ _ ltac:(eassumption) hd)
        as [md' [id' [hd' [hp [hu [hi [hs hrel]]]]]]]
    end.
    rw hs. eapply conv_Ind; eauto with cp.
    + rw -hu. eauto with cp.
    + rw -hu. eauto with cp.
    + unfold ind_telescope. rw -hp -hi. eauto with cp.
  - eapply conv_Construct; eauto with cp.
  - eapply conv_Sort; eauto with cp.
  - eapply conv_Const; eauto with cp.
  - eapply conv_App; eauto with cp.
  - eapply conv_Lambda; eauto with cp.
  - eapply conv_Prod; eauto with cp.
  - eapply conv_LetIn; eauto with cp.
  - eapply conv_Case; eauto with cp.
  - eapply conv_Proj; eauto with cp.
  - eapply conv_Fix; eauto with cp.
  - eapply conv_CoFix; eauto with cp.
  - eapply conv_Prim; eauto with cp.
  - eapply conv_beta; eauto with cp.
  - eapply conv_zeta; eauto with cp.
  - eapply conv_rel; eauto with cp.
  (* the declared relevance is an equation on [idecl], carried across
     unchanged *)
  - eapply conv_iota_rel; eauto with cp.
  - eapply conv_iota_irrel; eauto with cp.
  - eapply conv_fix; eauto with cp.
  (* The two iota rules carry the side conditions [dcase_cp] reads to see
     that the block is finished, so their declaration crosses by itself. *)
  - eapply conv_cofix_proj; eauto with cp.
  - eapply conv_delta; eauto with cp.
  - eapply conv_proj; eauto with cp.
  - eapply conv_quot_lift; eauto with cp.
  - eapply conv_quot_ind; eauto with cp.
  - eapply conv_PI; eauto with cp.
  - eapply conv_η_fun; eauto with cp.
  - eapply conv_η_record; eauto with cp.
  - eapply conv_Raise; eauto with cp.
  - eapply conv_Lower; eauto with cp.
  - eapply conv_Up; eauto with cp.
  - eapply conv_up_refl; eauto with cp.
  - eapply conv_up_up; eauto with cp.
  - eapply conv_up_Prod; eauto with cp.
  - eapply conv_up_dom; eauto with cp.
  - eapply conv_case_up; eauto with cp.
  - eapply conv_fix_up; eauto with cp.
  - eapply conv_cofix_up; eauto with cp.
  - eapply conv_UpA; eauto with cp.
  - eapply conv_upA_beta; eauto with cp.
  - eapply conv_up_Ind; eauto with cp.
    eapply completes_inductive_variance; eassumption.
  - eapply conv_Construct_irr; eauto with cp.
  - eapply conv_nat_view; eauto with cp.
  - eapply conv_str_view; eauto with cp.

Qed.


Lemma typing_complete {cf} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {kn md Γ t T} :
  wf Σ -> declared_minductive Σ kn md -> md.(ind_bodies) <> [] ->
  arities_env Σ kn md ⨾ Γ ⊢ t : T -> Σ ⨾ Γ ⊢ t : T.
Proof.
  intros hw hd hn ht.
  pose proof (hl := hd).
  unshelve eapply declared_minductive_to_gen in hl; tea.
  assert (unique : forall other, declared_minductive Σ kn other -> other = md).
  { intros other present.
    pose proof (declared_minductive_to_gen (wfΣ := hw) present) as lookup.
    unfold declared_minductive_gen in lookup, hl. rw hl in lookup. now injection lookup. }
  destruct Σ as [Σ φ].
  exact ((completion_all _ _).1 _ _ _ ht Σ (completes_intro _ _ _ hd hl hn unique)).
Qed.

Lemma conv_complete {cf} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {kn md Γ  t u T} :
  wf Σ -> declared_minductive Σ kn md -> md.(ind_bodies) <> [] ->
  arities_env Σ kn md ⨾ Γ ⊢ t ≡ u : T ->
  Σ ⨾ Γ ⊢ t ≡ u : T.
Proof.
  intros hw hd hn ht.
  pose proof (hl := hd).
  unshelve eapply declared_minductive_to_gen in hl; tea.
  assert (unique : forall other, declared_minductive Σ kn other -> other = md).
  { intros other present.
    pose proof (declared_minductive_to_gen (wfΣ := hw) present) as lookup.
    unfold declared_minductive_gen in lookup, hl. rw hl in lookup. now injection lookup. }
  destruct Σ as [Σ φ].
  exact ((completion_all _ _).2 _ _ _ _ ht Σ (completes_intro _ _ _ hd hl hn unique)).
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
Abbreviation CPc Σ  :=
  (fun Δ t u A => ((@convSpec0 _ _ typing Σ Δ  t u A)
                   × complete_cu Σ Δ  t u A)%type).
Create HintDb cp.
