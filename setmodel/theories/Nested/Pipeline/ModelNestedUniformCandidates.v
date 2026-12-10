(* Distributed under the terms of the MIT license. *)
(** Uniform-prefix restrictions retain the candidate invariance and universe
    bounds required by the existing staged typing/conversion soundness theorem. *)
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICContextSubst PCUICGuardSpecification PCUICLiftSubst PCUICUnivSubst PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedModeledOpening NestedUniformInstantiation.
From MetaRocq.PCUIC Require Import PCUICAnnotatedSmash PCUICComparisonPositivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import ModelNestedUniformLocality.
Section NoStability.
Import ssreflect ssrbool.
(** Rebase note: upstream states [typing_context_fresh_absent] under a
    [PositivityStable] instance it does not use, and the production instance
    needs [GuardCheckerCorrect], which this section does not assume.  The
    copies below are the same proofs without that unused instance. *)
Lemma ctx_inst_fresh_absent_nostab {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {Σ : global_env_ext}
    kn Γ args Δ (fresh : fresh_global kn Σ.1.(declarations))
    (inputs : ctx_inst (Prop_conj typing
      (fun Σ Γ t T => fresh_global kn Σ.1.(declarations) -> no_ind_occ kn t) Σ) Γ args Δ) :
  forallb (no_ind_occ kn) args.
Proof.
  induction inputs as [|na s A a args Δ [typed absent] inputs ih|na s b A args Δ inputs ih];
    cbn; [reflexivity| |exact ih].
  now rw (absent fresh) ih.
Qed.

Lemma typing_fresh_absence_nostab {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} kn :
  env_prop (fun Σ Γ t T => fresh_global kn Σ.1.(declarations) -> no_ind_occ kn t)
    (fun Σ Γ j => fresh_global kn Σ.1.(declarations) -> lift_wfb_term (no_ind_occ kn) j)
    (fun Σ Γ => fresh_global kn Σ.1.(declarations) -> test_context (no_ind_occ kn) Γ).
Proof.
  apply typing_ind_env; intros * wfΣ Γ wfΓ *; intros;
    unfold lift_wfb_term in *; cbn in *;
    repeat match goal with
    | h : fresh_global kn ?decls -> _, fresh : fresh_global kn ?decls |- _ =>
      specialize (h fresh)
    end; try solve [intuition auto].
  - destruct X as (term_conj & s & [typed_ty absent_ty] & conditions).
    specialize (absent_ty H). apply/andP. split; [|exact absent_ty].
    destruct j_term as [tm|]; cbn in term_conj |- *; [exact (term_conj.2 H)|reflexivity].
  - eapply local_env_fresh_absent; eassumption.
  - rtoProp. intuition auto.
  - apply/andP. split.
    + eapply fresh_inductive_name; eassumption.
    + eapply ctx_inst_fresh_absent_nostab; eassumption.
  - apply/andP. split.
    + eapply fresh_inductive_name; [eassumption|exact isdecl.p1].
    + eapply ctx_inst_fresh_absent_nostab; eassumption.
  - pose proof (arguments := ctx_inst_fresh_absent_nostab kn Γ _ _ H14 X2).
    rw forallb_app in arguments. move/andP: arguments=> [parameters indices_absent].
    assert (branches : forallb (fun br => no_ind_occ kn br.(bbody)) brs).
    { apply All_forallb. eapply All2i_All_right; [exact X4|].
      intros idx cd br [alpha [context [[typed_body absent_body] typed_result]]].
      exact (absent_body H14). }
    rw parameters H11 indices_absent branches H7 H3.
    now rw (fresh_inductive_name kn ci mdecl idecl H14 isdecl).
  - rw H1.
    now rw (fresh_inductive_name kn p.(proj_ind) mdecl idecl H5 isdecl.p1.p1).
  - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
    specialize (a0 H3); specialize (b H3); cbn in a0, b;
    move/andP: b=> [body ty]; unfold test_def; apply/andP; split; assumption.
  - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
    specialize (a0 H3); specialize (b H3); cbn in a0, b;
    move/andP: b=> [body ty]; unfold test_def; apply/andP; split; assumption.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    depelim X0. rw (hty H3) (hdef H3) !andb_true_r.
    apply All_forallb. eapply All_impl; [exact hvalue|].
    intros x absent. exact (absent H3).
  - apply/negP; intro same.
    apply eqb_eq in same; subst key.
    match goal with
    | h : fresh_global kn _ |- _ =>
      apply fresh_global_iff_lookup_global_None in h
    end.
    unfold lookup_env in *; congruence.
  - (* a literal names declared blocks only *)
    match goal with hr : is_true (string_registered _ _) |- _ => destruct (andb_prop _ _ hr) as [_ hb] end.
    apply/andP; split; [|assumption].
    have hf : forallb (fun k => ~~ (kn == k)) (string_names_blocks n).
    { rewrite string_names_blocks_inductives forallb_map.
      eapply forallb_impl; [|exact hb]. intros k _ hk. apply/negP; intro same.
      apply eqb_eq in same.
      match goal with h : fresh_global kn _ |- _ => have hn := h end.
      apply fresh_global_iff_lookup_global_None in hn.
      unfold registered_inductive, lookup_env in hk. rewrite -same hn in hk. discriminate. }
    cbn [string_names_blocks forallb] in hf. exact hf.
Qed.


Theorem typing_context_fresh_absent_nostab {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {Σ : global_env_ext}
    kn Γ (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (local : wf_local Σ Γ) : test_context (no_ind_occ kn) Γ.
Proof.
  exact (env_prop_wf_local (typing_fresh_absence_nostab kn) Σ w Γ local fresh).
Qed.
End NoStability.

Module ModelNestedUniformCandidates (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedUniformLocality.ModelNestedUniformLocality Z C.
Import L.
Set Default Goal Selector "!".
Definition uniform_candidate n (prefix : list ZFSet) (R : vfam) : vfam :=
 fun w j args x => firstn n args ≡ prefix ∧ R w j args x.
Lemma uniform_candidate_invariant n prefix R : vfam_inv R -> vfam_inv (uniform_candidate n prefix R).
Proof. intros inv w w' same j args x [slice member]. split; [exact slice|exact (inv w w' same j args x member)]. Qed.
Lemma uniform_candidate_below n prefix R : vfam_le (uniform_candidate n prefix R) R.
Proof. intros w j args x [_ member]. exact member. Qed.
Lemma uniform_candidate_fibre n prefix R w bnd j args :
 fib bnd (uniform_candidate n prefix R w) j args ≡
 ZFcomp (fib bnd (R w) j args) (fun _ => firstn n args ≡ prefix).
Proof.
 apply ZFext; intros x h; apply ZFincomp in h; apply ZFincomp.
 - destruct h as [bound [slice member]]. split; [apply ZFincomp; split; assumption|exact slice].
 - destruct h as [member slice]. apply ZFincomp in member. destruct member as [bound member].
   split; [exact bound|split; assumption].
Qed.
Lemma uniform_candidate_fibre_small n prefix R w bnd j args k :
 fib bnd (R w) j args ∈ 𝕍 k -> fib bnd (uniform_candidate n prefix R w) j args ∈ 𝕍 k.
Proof.
 intro small. refine (transpS (fun X => X ∈ 𝕍 k) (sym (uniform_candidate_fibre n prefix R w bnd j args)) _).
 apply setComp_sorting. exact small.
Qed.
Lemma uniform_candidate_fibre_prefix n prefix R w bnd j args
 (count : n = #|prefix|) :
 fib bnd (R w) j (prefix ++ args) ≡ fib bnd (uniform_candidate n prefix R w) j (prefix ++ args).
Proof.
 apply ZFext; intros x h; apply ZFincomp in h; apply ZFincomp.
 - destruct h as [bound member]. split; [exact bound|]. split; [|exact member].
   rw (firstn_app_left _ _ _ count). reflexivity.
 - destruct h as [bound [_ member]]. split; assumption.
Qed.
Lemma uniform_candidate_head rest kn md n prefix R j u w args (count : n = #|prefix|) :
 (gAr rest kn md R).(g_ind) (mkInd kn j) u w (prefix ++ args) ≡
 (gAr rest kn md (uniform_candidate n prefix R)).(g_ind) (mkInd kn j) u w (prefix ++ args).
Proof. cbn [gAr gV g_ind]. rw eqb_refl. apply uniform_candidate_fibre_prefix. exact count. Qed.
(** Bounds for all candidates below a modeled family follow from subset
    smallness; they are not new assumptions on each restricted candidate. *)
Lemma uniform_candidate_subset_fibre R S w bnd j args (below : vfam_le R S) :
 fib bnd (R w) j args ≡ ZFcomp (fib bnd (S w) j args) (fun x => R w j args x).
Proof.
 apply ZFext; intros x h; apply ZFincomp in h; apply ZFincomp.
 - destruct h as [bound member]. split; [|exact member].
   apply ZFincomp. split; [exact bound|exact (below w j args x member)].
 - destruct h as [bound member]. apply ZFincomp in bound. destruct bound as [bound _]. split; assumption.
Qed.
Lemma uniform_candidate_subset_small R S w bnd j args k (below : vfam_le R S) :
 fib bnd (S w) j args ∈ 𝕍 k -> fib bnd (R w) j args ∈ 𝕍 k.
Proof.
 intro small. refine (transpS (fun X => X ∈ 𝕍 k) (sym (uniform_candidate_subset_fibre R S w bnd j args below)) _).
 apply setComp_sorting. exact small.
Qed.
(** Parameter definitions are interpreted in their original telescope. This
    bridge does not require quoting arbitrary semantic values as constants. *)
Lemma uniform_expanded_source_fits g v md body kn k cd actual substitution E values indices :
 nth_error body.(ind_ctors) k = Some cd -> context_subst md.(ind_params) actual substitution ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 wfm (fun _ => true) #|md.(ind_params)|
   (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)) ->
 nested_constructor_observation g v (subst_env g v (List.rev actual) 0 E)
   (nested_constructor_source kn md body cd) values (map (interp g v E) actual ++ indices) ↔
 ctor_fits g v md body (map (interp g v E) actual) indices k values.
Proof.
 intros found substituted params_scoped source_scoped.
 set (raw := it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)).
 assert (shape : nested_constructor_telescope (mkInd kn 0) raw)
   by (apply nested_constructor_telescope_products; constructor).
 assert (expanded_shape : nested_constructor_telescope (mkInd kn 0) (expand_lets md.(ind_params) raw)).
 { unfold expand_lets, expand_lets_k. apply nested_constructor_telescope_subst. apply nested_constructor_telescope_lift. exact shape. }
 assert (count : #|map (interp g v E) actual| = context_assumptions md.(ind_params)).
 { rw length_map. exact (context_subst_length2 substituted). }
 assert (agreement : forall i, i < #|md.(ind_params)| ->
   subst_env g v substitution 0 E i ≡ penv g v md (map (interp g v E) actual) i).
 { intros i hi. unfold subst_env. cbn. rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l i)) Nat.sub_0_r.
   rw (proj2 (Nat.ltb_lt i #|substitution|) ltac:(rw -(context_subst_length substituted); exact hi)).
   refine (trans (context_subst_tenv g v _ _ _ substituted E i hi) _).
   apply (sndS (tclosed_sem g v (fun _ => true) 0 (List.rev md.(ind_params)) E junk _
     params_scoped (fun j hj => match Nat.nlt_0_r j hj with end))).
   now rw List.length_rev Nat.add_0_r. }
 have raw_sub := nested_observation_substitution g v (mkInd kn 0) raw shape substitution 0 E values
   (map (interp g v E) actual ++ indices).
 have expanded_sub := nested_observation_substitution g v (mkInd kn 0) _ expanded_shape (List.rev actual) 0 E values
   (map (interp g v E) actual ++ indices).
 have equal_sources := context_subst_subst_expand_lets actual substitution md.(ind_params) raw 0 substituted.
 rw -equal_sources in expanded_sub.
 have fits := nested_observation_source_fits g v md body k cd kn 0
   (map (interp g v E) actual) values indices found count.
 split; intro ready.
 - apply (fstS fits). eapply nested_observation_bounded; [exact source_scoped|exact agreement|].
   exact (fstS raw_sub (sndS expanded_sub ready)).
 - apply (fstS expanded_sub), (sndS raw_sub). eapply nested_observation_bounded;
     [exact source_scoped| |exact (sndS fits ready)].
   intros i hi. exact (sym (agreement i hi)).
Qed.
Section Checked.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest (φ : universes_decl)
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro))
 (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md).
Let base := mk_global_env univs rest retro.
Let stage := mk_global_env univs ((kn,InductiveDecl (arities_decl md))::rest) retro.
Let Σ := (stage,φ).
Lemma uniform_checked_parameters R S w : tagree (gAr rest kn md R) w (gAr rest kn md S) w (ptel md).
Proof.
 apply (tagree_tclosed (declared_name base) _ _ w 0).
 - exact (genv_agree_trans _ _ _ _
    (genv_agree_sym _ _ _ (gV_agree_rest' univs retro kn md (arities_decl md) rest R fresh))
    (gV_agree_rest' univs retro kn md (arities_decl md) rest S fresh)).
 - exact (bo_params _ _ _ (block_ok_arities univs retro kn md rest wfbase modeled legal checked)).
Qed.
Lemma uniform_checked_parameter_fit R S w args :
 pars_fit (gAr rest kn md R) md w args -> pars_fit (gAr rest kn md S) md w args.
Proof.
 intros [length_ok parameters]. split; [exact length_ok|].
 exact (tsat_agree _ _ _ _ _ _ _ _ (uniform_checked_parameters R S w) (fun i => eqS_refl _) parameters).
Qed.
Lemma uniform_checked_parameters_absent :
 Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
   (smash_context [] md.(ind_params)).
Proof.
 assert (local : wf_local (base,md.(ind_universes)) (smash_context [] md.(ind_params))).
 { have source := onParams checked.
   pose proof (annotated_wf_smash (Σ:=(base,md.(ind_universes))) (wfΣ:=wfbase)
     (Γ:=[]) (Δ:=md.(ind_params)) ltac:(rw /app_context app_nil_r; exact source)) as smashed.
   rw /app_context !app_nil_r in smashed. exact smashed. }
 have absent := typing_context_fresh_absent_nostab (Σ:=(base,md.(ind_universes))) kn _ wfbase fresh local.
 revert absent. generalize (smash_context [] md.(ind_params)) as Γ. intro Γ.
 induction Γ as [|d Γ IH]; cbn; intro absent; [constructor|].
 apply andb_prop in absent as [tail head]. apply andb_prop in head as [body type].
 constructor; [split; assumption|exact (IH tail)].
Qed.
Section Candidate.
Context (R : vfam) (invariant : vfam_inv R)
 (small : forall u v j body args,
   consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
   nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit (gAr rest kn md R) md (subst_instance_valuation u v) args ->
   fib (bbnd md (subst_instance_valuation u v)) (R (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort))).
Theorem uniform_candidate_staged_sound n prefix :
 (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Σ (gAr rest kn md (uniform_candidate n prefix R)) Γ t T) ×
 (forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A ->
   Pcm Σ (gAr rest kn md (uniform_candidate n prefix R)) Γ  t u A).
Proof.
 destruct (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked)
   as [valid modeled_stage].
 apply (arities_rec_sound univs retro kn md rest φ (uniform_candidate n prefix R)
   wfbase fresh modeled modeled_stage (uniform_candidate_invariant n prefix R invariant)
   (fix_blocks_of_checks Σ _ (kernel_fix_checks_ok _))).
 intros u v j body args consistent valuation selected informative fit.
 apply uniform_candidate_fibre_small. apply (small u v j body args consistent valuation selected informative).
 exact (uniform_checked_parameter_fit _ R _ args fit).
Qed.
Theorem uniform_original_staged_sound :
 (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Σ (gAr rest kn md R) Γ t T) ×
 (forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> Pcm Σ (gAr rest kn md R) Γ  t u A).
Proof.
 destruct (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked)
   as [valid modeled_stage].
 exact (arities_rec_sound univs retro kn md rest φ R wfbase fresh modeled modeled_stage invariant
   (fix_blocks_of_checks Σ _ (kernel_fix_checks_ok _)) small).
Qed.
Context (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Theorem uniform_checked_source_locality j marker u n variables Γ source target T
 (abstraction : comparison_abstract_nested_constructor (convSpec0 typing) Σ (mkInd kn j) marker u n
   (map tRel variables) Γ source target)
 (typed : Σ ⨾ Γ ⊢ source : T) (shape : nested_constructor_telescope (mkInd kn j) source)
 (fresh_marker : fresh_global marker.(inductive_mind) stage.(declarations))
 (different : kn <> marker.(inductive_mind))
 (count : n = #|variables|)
 (original_context : Forall (fun d => no_ind_occ kn d.(decl_type) /\
   option_default (no_ind_occ kn) d.(decl_body) true) Γ)
 v E values result (hv : satisfies v (global_ext_constraints Σ))
 (hE : sat_ctx (gAr rest kn md R) v E Γ) :
 nested_constructor_observation (gAr rest kn md R) v E source values (map E variables ++ result) ↔
 nested_constructor_observation (gAr rest kn md (uniform_candidate n (map E variables) R))
   v E source values (map E variables ++ result).
Proof.
 pose (restricted := uniform_candidate n (map E variables) R).
 have outside := gV_agree (block_base (genv_of rest) kn (arities_decl md)) kn md R restricted.
 have original_sound := uniform_original_staged_sound.
 have restricted_sound := uniform_candidate_staged_sound n (map E variables).
 have valid := (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked).1.
 assert (formals : All (no_ind_occ kn) (map tRel variables)).
 { clear. induction variables; cbn; constructor; auto. }
 assert (context_restricted : sat_ctx (gAr rest kn md restricted) v E Γ).
 { exact (uniform_context_agree (gAr rest kn md R) (gAr rest kn md restricted) kn (fun _ _ _ => eqS_refl _) outside v Γ original_context E hE). }
 assert (parameters : forall w, map (interp (gAr rest kn md R) w E) (map tRel variables) = map E variables).
 { intro w. rw map_map. reflexivity. }
 assert (slice : forall w args,
   (gAr rest kn md R).(g_ind) (mkInd kn j) u w
     (map (interp (gAr rest kn md R) w E) (map tRel variables) ++ args) ≡
   (gAr rest kn md restricted).(g_ind) (mkInd kn j) u w
     (map (interp (gAr rest kn md R) w E) (map tRel variables) ++ args)).
 { intros w args. rw parameters. apply uniform_candidate_head. now rw length_map. }
 have observed := uniform_source_observation (cf:=cf) (Σ:=Σ) valid hInj hHeads
   (gAr rest kn md R) (gAr rest kn md restricted) original_sound.2 restricted_sound.2
   (mkInd kn j) marker u n fresh_marker different (fun _ _ _ => eqS_refl _) outside
   (map tRel variables) Γ source target T abstraction typed shape formals
   v E values result hv hE context_restricted slice.
 now rw parameters in observed.
Qed.
End Candidate.
Section BelowModeled.
Context (L R : vfam) (invariant : vfam_inv R) (below : vfam_le R L)
 (small : forall u v j body args,
   consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
   nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit (gAr rest kn md L) md (subst_instance_valuation u v) args ->
   fib (bbnd md (subst_instance_valuation u v)) (L (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort))).
Lemma uniform_below_fibre_small u v j body args :
 consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
 nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
 pars_fit (gAr rest kn md R) md (subst_instance_valuation u v) args ->
 fib (bbnd md (subst_instance_valuation u v)) (R (subst_instance_valuation u v)) j args ∈
   𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros consistent valuation selected informative fitted.
 apply (uniform_candidate_subset_small R L _ _ _ _ _ below).
 apply (small u v j body args consistent valuation selected informative).
 exact (uniform_checked_parameter_fit R L _ args fitted).
Qed.
Theorem uniform_below_staged_sound n prefix :
 (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Σ (gAr rest kn md (uniform_candidate n prefix R)) Γ t T) ×
 (forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A ->
   Pcm Σ (gAr rest kn md (uniform_candidate n prefix R)) Γ  t u A).
Proof. exact (uniform_candidate_staged_sound R invariant uniform_below_fibre_small n prefix). Qed.
End BelowModeled.
Lemma uniform_source_checked_parameters (completed : bool) R S w : tagree (gAr_source completed rest kn md R) w (gAr_source completed rest kn md S) w (ptel md).
Proof.
 apply (tagree_tclosed (declared_name base) _ _ w 0).
 - exact (genv_agree_trans _ _ _ _
    (genv_agree_sym _ _ _ (gV_agree_rest' univs retro kn md (if completed then md else arities_decl md) rest R fresh))
    (gV_agree_rest' univs retro kn md (if completed then md else arities_decl md) rest S fresh)).
 - exact (bo_params _ _ _ (block_ok_arities univs retro kn md rest wfbase modeled legal checked)).
Qed.
Lemma uniform_source_checked_parameter_fit (completed : bool) R S w args :
 pars_fit (gAr_source completed rest kn md R) md w args -> pars_fit (gAr_source completed rest kn md S) md w args.
Proof.
 intros [length_ok parameters]. split; [exact length_ok|].
 exact (tsat_agree _ _ _ _ _ _ _ _ (uniform_source_checked_parameters (completed : bool) R S w) (fun i => eqS_refl _) parameters).
Qed.
Section SourceCandidate.
Context (completed : bool).
Context (R : vfam) (invariant : vfam_inv R)
 (small : forall u v j body args,
   consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
   nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit (gAr_source completed rest kn md R) md (subst_instance_valuation u v) args ->
   fib (bbnd md (subst_instance_valuation u v)) (R (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort))).
Theorem uniform_source_candidate_staged_sound n prefix :
 (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Σ (gAr_source completed rest kn md (uniform_candidate n prefix R)) Γ t T) ×
 (forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A ->
   Pcm Σ (gAr_source completed rest kn md (uniform_candidate n prefix R)) Γ  t u A).
Proof.
 destruct (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked)
   as [valid modeled_stage].
 apply (arities_rec_sound_source completed univs retro kn md rest φ (uniform_candidate n prefix R)
   wfbase fresh modeled modeled_stage (uniform_candidate_invariant n prefix R invariant)
   (fix_blocks_of_checks Σ _ (kernel_fix_checks_ok _))).
 intros u v j body args consistent valuation selected informative fit.
 apply uniform_candidate_fibre_small. apply (small u v j body args consistent valuation selected informative).
 exact (uniform_source_checked_parameter_fit completed _ R _ args fit).
Qed.
Theorem uniform_source_original_staged_sound :
 (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Σ (gAr_source completed rest kn md R) Γ t T) ×
 (forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> Pcm Σ (gAr_source completed rest kn md R) Γ  t u A).
Proof.
 destruct (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked)
   as [valid modeled_stage].
 exact (arities_rec_sound_source completed univs retro kn md rest φ R wfbase fresh modeled modeled_stage invariant
   (fix_blocks_of_checks Σ _ (kernel_fix_checks_ok _)) small).
Qed.
End SourceCandidate.
Section SourceBelowModeled.
Context (completed : bool).
Context (L R : vfam) (invariant : vfam_inv R) (below : vfam_le R L)
 (small : forall u v j body args,
   consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
   nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit (gAr_source completed rest kn md L) md (subst_instance_valuation u v) args ->
   fib (bbnd md (subst_instance_valuation u v)) (L (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort))).
Lemma uniform_source_below_fibre_small u v j body args :
 consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
 nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
 pars_fit (gAr_source completed rest kn md R) md (subst_instance_valuation u v) args ->
 fib (bbnd md (subst_instance_valuation u v)) (R (subst_instance_valuation u v)) j args ∈
   𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros consistent valuation selected informative fitted.
 apply (uniform_candidate_subset_small R L _ _ _ _ _ below).
 apply (small u v j body args consistent valuation selected informative).
 exact (uniform_source_checked_parameter_fit completed R L _ args fitted).
Qed.
Theorem uniform_source_below_staged_sound n prefix :
 (forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Σ (gAr_source completed rest kn md (uniform_candidate n prefix R)) Γ t T) ×
 (forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A ->
   Pcm Σ (gAr_source completed rest kn md (uniform_candidate n prefix R)) Γ  t u A).
Proof. exact (uniform_source_candidate_staged_sound completed R invariant uniform_source_below_fibre_small n prefix). Qed.
End SourceBelowModeled.
End Checked.
End ModelNestedUniformCandidates.
