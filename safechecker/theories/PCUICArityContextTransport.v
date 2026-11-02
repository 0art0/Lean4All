(* Distributed under the terms of the MIT license. *)
(** Transport of converted arity contexts to declaration checking environments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWeakeningEnv PCUICUnivSubst PCUICUnivSubstitutionConv
  PCUICLiftSubst PCUICClosed PCUICClosedTyp PCUICOnFreeVars PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp
  PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp PCUICWeakeningTyp.
From MetaRocq.SafeChecker Require Import TemplateTelescopeCompleteness.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma arities_recursivity_check m kind :
  m.(ind_bodies) <> [] ->
  ReflectEq.eqb (arities_decl m).(ind_finite) kind &&
    forallb (fun body => is_allowed_ind_elimination body.(ind_kelim) sSProp)
      (arities_decl m).(ind_bodies) = false.
Proof.
  intros nonempty. unfold arities_decl. cbn.
  destruct m.(ind_bodies); [contradiction|]. cbn. now rw andb_false_r.
Qed.

Lemma arities_no_projections_check m :
  forallb (fun body => negb (eta_record body)) (arities_decl m).(ind_bodies) = true.
Proof.
  unfold arities_decl. cbn. induction m.(ind_bodies); cbn; auto.
Qed.

Lemma arities_recursivity_check_agreement {Σ kn m m'}
    (nonempty : m.(ind_bodies) <> []) (nonempty' : m'.(ind_bodies) <> []) ind kind :
  check_recursivity_kind (lookup_env (arities_env Σ kn m)) ind kind =
  check_recursivity_kind (lookup_env (arities_env Σ kn m')) ind kind.
Proof.
  unfold check_recursivity_kind, lookup_env, arities_env, add_global_decl. cbn.
  destruct (eqb ind kn); [|reflexivity].
  exact (eq_trans (arities_recursivity_check m kind nonempty)
    (eq_sym (arities_recursivity_check m' kind nonempty'))).
Qed.

Lemma arities_no_projections_agreement {Σ kn m m'} ind :
  check_no_projections (lookup_env (arities_env Σ kn m)) ind =
  check_no_projections (lookup_env (arities_env Σ kn m')) ind.
Proof.
  unfold check_no_projections, lookup_env, arities_env, add_global_decl. cbn.
  destruct (eqb ind kn); [|reflexivity].
  exact (eq_trans (arities_no_projections_check m) (eq_sym (arities_no_projections_check m'))).
Qed.

Lemma arities_wf_fixpoint_agreement {Σ kn m m'}
    (nonempty : m.(ind_bodies) <> []) (nonempty' : m'.(ind_bodies) <> []) ds :
  wf_fixpoint (arities_env Σ kn m) ds = wf_fixpoint (arities_env Σ kn m') ds.
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen.
  destruct map_option_out as [[|ind inds]|]; try reflexivity.
  rw (arities_recursivity_check_agreement nonempty nonempty')
    (arities_no_projections_agreement (Σ := Σ) (kn := kn) (m := m) (m' := m') ind). reflexivity.
Qed.

Lemma arities_wf_cofixpoint_agreement {Σ kn m m'}
    (nonempty : m.(ind_bodies) <> []) (nonempty' : m'.(ind_bodies) <> []) ds :
  wf_cofixpoint (arities_env Σ kn m) ds = wf_cofixpoint (arities_env Σ kn m') ds.
Proof.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct map_option_out as [[|ind inds]|]; try reflexivity.
  rw (arities_recursivity_check_agreement nonempty nonempty'). reflexivity.
Qed.

Lemma conv_ctx_extend_environment {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    {Σ' : global_env} {Γ Δ}
    (w : wf Σ') (extension : extends Σ.1 Σ')
    (related : conv_ctx Σ Γ Δ) :
  conv_ctx (Σ', Σ.2) Γ Δ.
Proof.
  eapply All2_fold_impl; [exact related|]. intros Ξ Ξ' d d' declarations.
  destruct declarations as [na na' T T' sd sd' names sorts [domains sorted]
    |na na' b T b' T' sd sd' names sorts [bodies body_typed] [domains sorted]].
  - eapply all_decls_alpha_vass; [exact names| |].
    + exact (subrel_extends_cmp Conv Σ.1 Σ' Σ.2 extension _ _ sorts).
    + split.
      * exact (weakening_env_cumulSpec0 Σ _ _ _ _ _ domains Σ' w extension).
      * exact (weakening_env_typing Σ _ _ _ sorted Σ' w extension).
  - eapply all_decls_alpha_vdef; [exact names| | |].
    + exact (subrel_extends_cmp Conv Σ.1 Σ' Σ.2 extension _ _ sorts).
    + split.
      * exact (weakening_env_cumulSpec0 Σ _ _ _ _ _ bodies Σ' w extension).
      * exact (weakening_env_typing Σ _ _ _ body_typed Σ' w extension).
    + split.
      * exact (weakening_env_cumulSpec0 Σ _ _ _ _ _ domains Σ' w extension).
      * exact (weakening_env_typing Σ _ _ _ sorted Σ' w extension).
Qed.

Lemma cumul_ind_converted_telescope {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) {Γ pb ind u u' args args' md body source_telescope}
    (base : wf_local Σ Γ)
    (declared : declared_inductive Σ ind md body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (consistent' : consistent_instance_ext Σ md.(ind_universes) u')
    (instances : cmp_universe_instance (compare_universe Σ Conv) u u')
    (source : wf_local Σ (Γ ,,, source_telescope))
    (target : wf_local Σ (Γ ,,, ind_telescope md body u))
    (related : conv_ctx Σ (Γ ,,, ind_telescope md body u) (Γ ,,, source_telescope))
    (arguments : cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
      Γ args args' (List.rev source_telescope)) :
  cumulSpec0 typing Σ Γ pb (tInd ind u args) (tInd ind u' args')
    (tSort body.(ind_sort)@[u]).
Proof.
  eapply cumul_Ind; try eassumption.
  eapply (cumul_ctx_inst_telescope_conversion w base
    (Ξ := List.rev source_telescope) (Ξ' := List.rev (ind_telescope md body u)));
    try eassumption; rw !List.rev_involutive; assumption.
Qed.

Lemma conv_ctx_instantiate {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf_ext_wk Σ) {u univs Γ Δ}
    (consistent : consistent_instance_ext (Σ.1, univs) Σ.2 u)
    (related : conv_ctx Σ Γ Δ) :
  conv_ctx (Σ.1, univs) Γ@[u] Δ@[u].
Proof.
  pose proof (constraints := consistent_instance_valid_constraints Σ.1 Σ.2 u univs w consistent).
  induction related as [|d d' Γ Δ related ih declarations].
  - constructor.
  - rw !subst_instance_context_cons. constructor; [exact ih|].
    destruct declarations as [na na' T T' sd sd' names sorts [domains sorted]
      |na na' b T b' T' sd sd' names sorts [bodies body_typed] [domains sorted]];
      unfold subst_instance, subst_instance_decl, map_decl_su; cbn.
    + eapply all_decls_alpha_vass; [exact names| |].
      * exact (compare_sort_subst_instance Conv _ _ u constraints _ _ sorts).
      * split.
        -- exact (cumulSpec0_subst_instance (wfΣ := w) consistent domains).
        -- exact (typing_subst_instance (wfΣ := w) consistent sorted).
    + eapply all_decls_alpha_vdef; [exact names| | |].
      * exact (compare_sort_subst_instance Conv _ _ u constraints _ _ sorts).
      * split.
        -- exact (cumulSpec0_subst_instance (wfΣ := w) consistent bodies).
        -- exact (typing_subst_instance (wfΣ := w) consistent body_typed).
      * split.
        -- exact (cumulSpec0_subst_instance (wfΣ := w) consistent domains).
        -- exact (typing_subst_instance (wfΣ := w) consistent sorted).
Qed.

(** A closed declaration telescope can be used under any local context. *)
Lemma conv_ctx_weaken_outer {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) {Γ Ξ Ξ'} (base : wf_local Σ Γ)
    (related : conv_ctx Σ Ξ Ξ') :
  conv_ctx Σ (Γ ,,, lift_context #|Γ| 0 Ξ) (Γ ,,, lift_context #|Γ| 0 Ξ').
Proof.
  induction related as [|d d' Ξ Ξ' related ih declarations].
  - exact (cumul_ctx_pb_refl base).
  - pose proof (lengths := All2_fold_length related).
    rw !lift_context_snoc0 !Nat.add_0_r -lengths.
    constructor; [exact ih|].
    destruct declarations as [na na' T T' sd sd' names sorts [domains sorted]
      |na na' b T b' T' sd sd' names sorts [bodies body_typed] [domains sorted]];
      cbn [lift_decl map_decl].
    + eapply all_decls_alpha_vass; [exact names|exact sorts|]. split.
      * pose proof (weakening_cumulSpec0 (wfΣ := w) (Γ := []) (Γ' := Ξ) (Γ'' := Γ)
          ltac:(now rw app_context_nil_l)
          ltac:(rw app_context_nil_l; exact (wf_local_closed_context (typing_wf_local sorted)))
          ltac:(rw app_context_nil_l; exact domains)) as moved.
        rw !app_context_nil_l in moved. exact moved.
      * pose proof (weakening_typing (wfΣ := w) (Γ := []) (Γ' := Ξ) (Γ'' := Γ)
          ltac:(now rw app_context_nil_l)
          ltac:(rw app_context_nil_l; exact sorted)) as moved.
        rw !app_context_nil_l in moved. exact moved.
    + eapply all_decls_alpha_vdef; [exact names|exact sorts| |].
      * split.
        -- pose proof (weakening_cumulSpec0 (wfΣ := w) (Γ := []) (Γ' := Ξ) (Γ'' := Γ)
            ltac:(now rw app_context_nil_l)
            ltac:(rw app_context_nil_l; exact (wf_local_closed_context (typing_wf_local sorted)))
            ltac:(rw app_context_nil_l; exact bodies)) as moved.
           rw !app_context_nil_l in moved. exact moved.
        -- pose proof (weakening_typing (wfΣ := w) (Γ := []) (Γ' := Ξ) (Γ'' := Γ)
            ltac:(now rw app_context_nil_l)
            ltac:(rw app_context_nil_l; exact body_typed)) as moved.
           rw !app_context_nil_l in moved. exact moved.
      * split.
        -- pose proof (weakening_cumulSpec0 (wfΣ := w) (Γ := []) (Γ' := Ξ) (Γ'' := Γ)
            ltac:(now rw app_context_nil_l)
            ltac:(rw app_context_nil_l; exact (wf_local_closed_context (typing_wf_local sorted)))
            ltac:(rw app_context_nil_l; exact domains)) as moved.
           rw !app_context_nil_l in moved. exact moved.
        -- pose proof (weakening_typing (wfΣ := w) (Γ := []) (Γ' := Ξ) (Γ'' := Γ)
            ltac:(now rw app_context_nil_l)
            ltac:(rw app_context_nil_l; exact sorted)) as moved.
           rw !app_context_nil_l in moved. exact moved.
Qed.

Lemma conv_ctx_closed_under_context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) {Γ Ξ Ξ'} (base : wf_local Σ Γ)
    (source : wf_local Σ Ξ) (target : wf_local Σ Ξ')
    (related : conv_ctx Σ Ξ Ξ') :
  conv_ctx Σ (Γ ,,, Ξ) (Γ ,,, Ξ').
Proof.
  pose proof (lifted := conv_ctx_weaken_outer w base related).
  assert (closed_source : closedn_ctx 0 Ξ).
  { rw closedn_ctx_on_free_vars. exact (wf_local_closed_context source). }
  assert (closed_target : closedn_ctx 0 Ξ').
  { rw closedn_ctx_on_free_vars. exact (wf_local_closed_context target). }
  rw (closed_ctx_lift #|Γ| 0 Ξ closed_source)
    (closed_ctx_lift #|Γ| 0 Ξ' closed_target) in lifted.
  exact lifted.
Qed.

Lemma closed_context_under_context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) {Γ Ξ} (base : wf_local Σ Γ) (telescope : wf_local Σ Ξ) :
  wf_local Σ (Γ ,,, Ξ).
Proof.
  pose proof (weakening_wf_local (wfΣ := w) (Γ := []) (Γ' := Ξ) (Γ'' := Γ)
    ltac:(rw app_context_nil_l; exact telescope)
    ltac:(rw app_context_nil_l; exact base)) as moved.
  rw app_context_nil_l in moved.
  assert (closed : closedn_ctx 0 Ξ).
  { rw closedn_ctx_on_free_vars. exact (wf_local_closed_context telescope). }
  now rw (closed_ctx_lift #|Γ| 0 Ξ closed) in moved.
Qed.

(** Retyping a saturated inductive head only needs the converted telescope
    and the recursive typing certificates for its arguments. *)
Lemma type_ind_converted_telescope {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (w : wf Σ) {Γ ind u args md body source_telescope}
    (base : wf_local Σ Γ)
    (declared : declared_inductive Σ ind md body)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (source : wf_local Σ (Γ ,,, source_telescope))
    (target : wf_local Σ (Γ ,,, ind_telescope md body u))
    (related : conv_ctx Σ (Γ ,,, ind_telescope md body u) (Γ ,,, source_telescope))
    (arguments : ctx_inst (typing Σ) Γ args (List.rev source_telescope)) :
  typing Σ Γ (tInd ind u args) (tSort body.(ind_sort)@[u]).
Proof.
  eapply type_Ind; [exact base|exact declared|exact consistent|].
  eapply (ctx_inst_telescope_conversion w base
    (Ξ := List.rev source_telescope) (Ξ' := List.rev (ind_telescope md body u)));
    try eassumption; rw !List.rev_involutive; assumption.
Qed.
