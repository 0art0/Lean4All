(* Distributed under the terms of the MIT license. *)
(** Positivity normalization is interpreted through typed conversion. No
    semantic equation is assumed for an arbitrary untyped reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICOnFreeVars PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedObservedFamily ModelGlobal ModelRelBlock NestedCapturePruning NestedCaptureZeta NestedGenericMaterialCaptures NestedUnaryObservations NestedGenericHeadCaptures
 NestedExpansionNumbering NestedGenericCopyCaptures NestedHeadTranslation.
From Stdlib Require Import ssreflect ssrbool Lia.
Module ModelNestedTypedReduction (Import Z : IZFU) (Import C : ChoiceOp Z).
(** Keep supported-container bounds in the same semantic environment structure
    as source interpretation; separate functor instantiations have distinct records. *)
Include ModelRelBlock.ModelRelBlock Z C.
Import L.
Module Observed := ModelNestedObservedFamily.ModelNestedObservedFamily Z.
Set Default Goal Selector "!".
(** The unit interpretation is derived from the checked block, before any
    completed recursive model or generated declaration is available. *)
Definition nested_unit_family : vfam := fun _ _ _ x => x ≡ ∅.
Lemma nested_unit_family_invariant : vfam_inv nested_unit_family.
Proof. intros v v' _ j args x member. exact member. Qed.
Lemma nested_unit_fibre_small bnd v j args n :
 fib bnd (nested_unit_family v) j args ∈ 𝕍 n.
Proof.
 apply sub_oneS_in_univ. intros x member.
 apply ZFincomp in member. apply in_oneS. exact (sndS member).
Qed.
(** Model-facing indices computed for the compiler's nonrecursive unary
    leaves, at the actual source universe instance and argument prefix. *)
Section GenericLeafObservations.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 copy (origin : generic_copy_origin Σ owner md copy)
 (view : unary_observation_view (gco_body _ _ _ _ origin)).
Definition nested_generic_observation_parameters g v E :=
 map (interp g v E) (firstn (gco_block _ _ _ _ origin).(ind_npars) copy.(nncopy_arguments)).
Definition nested_generic_observation_index g v E :=
 unary_observation g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   view copy.(nncopy_instance) v (nested_generic_observation_parameters g v E).
Lemma nested_generic_observation_parameter_count g v E :
 #|nested_generic_observation_parameters g v E| = (gco_block _ _ _ _ origin).(ind_npars).
Proof.
 unfold nested_generic_observation_parameters. rw length_map.
 apply firstn_length_le. exact (gco_enough _ _ _ _ origin).
Qed.
Theorem nested_generic_leaf_source_values g v E x :
 generic_material_leaf_observation Σ owner md copy origin = Some view ->
 x ∈ ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (nested_generic_observation_parameters g v E) ↔
 (∃ a ∈ nested_generic_observation_index g v E, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 intro computed. apply unary_observation_values.
 apply nested_generic_observation_parameter_count.
Qed.
Theorem nested_generic_leaf_source_factorization g v E g' v' E' :
 generic_material_leaf_observation Σ owner md copy origin = Some view ->
 nested_generic_observation_index g v E ≡ nested_generic_observation_index g' v' E' ->
 ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (nested_generic_observation_parameters g v E) ≡
 ind_sem g' (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v' (nested_generic_observation_parameters g' v' E').
Proof.
 intros computed same. apply (unary_observation_factorization
  g _ _ view _ _ _ g' _ _ view); [| |exact same];
 apply nested_generic_observation_parameter_count.
Qed.
(** For a projection field, the compiler's observation is determined by
    the projected parameter, even when other parameters contain recursion. *)
Theorem nested_generic_projection_index g v E p pu parameters sort i :
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 nested_generic_observation_index g v E ≡
 dnth p.(proj_arg)
   (psnd (penv g (subst_instance_valuation copy.(nncopy_instance) v)
     (gco_block _ _ _ _ origin) (nested_generic_observation_parameters g v E) i)).
Proof.
 intros shape informative. unfold nested_generic_observation_index.
 exact (unary_projection_observation g _ _ view _ _ _ p pu parameters sort i shape informative).
Qed.

(** For an assumption-only parameter telescope, the observed parameter is
    the corresponding actual argument, with de Bruijn order accounted for. *)
Theorem nested_generic_projection_index_argument g v E p pu parameters sort i :
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 Forall (fun d : context_decl => d.(decl_body) = None)
   (gco_block _ _ _ _ origin).(ind_params) ->
 i < (gco_block _ _ _ _ origin).(ind_npars) ->
 nested_generic_observation_index g v E ≡
 dnth p.(proj_arg) (psnd (interp g v E
   (nth i (List.rev (firstn (gco_block _ _ _ _ origin).(ind_npars)
     copy.(nncopy_arguments))) (tRel 0)))).
Proof.
 intros shape informative assumptions bound.
 refine (trans (nested_generic_projection_index g v E p pu parameters sort i shape informative) _).
 apply fequal. apply fequal. unfold penv, ptel, nested_generic_observation_parameters.
 set (Δ := (gco_block _ _ _ _ origin).(ind_params)).
 set (n := (gco_block _ _ _ _ origin).(ind_npars)).
 change (i < n) in bound.
 assert (hn : n = #|Δ|).
 { unfold n, Δ. rw (gco_parameters _ _ _ _ origin).
   now apply context_assumptions_ass. }
 assert (enough : n <= #|nncopy_arguments copy|) by exact (gco_enough _ _ _ _ origin).
 assert (hf : #|firstn n (nncopy_arguments copy)| = n) by (apply firstn_length_le; exact enough).
 assert (hl : #|map (interp g v E) (firstn n (nncopy_arguments copy))| = #|List.rev Δ|).
 { now rw length_map List.length_rev hf. }
 refine (trans (tenv_ass g (subst_instance_valuation (nncopy_instance copy) v)
   (List.rev Δ) junk (map (interp g v E) (firstn n (nncopy_arguments copy))) i
   (Forall_rev assumptions) hl) _).
 assert (hb : i < #|List.rev Δ|) by (rw List.length_rev; lia).
 unfold ctx_env. rw (proj2 (Nat.ltb_lt _ _) hb).
 rw -map_rev.
 rw (nth_indep _ _ (interp g v E (tRel 0))).
 - now rw length_map List.length_rev hf.
 - now rw map_nth.
Qed.

(** The projected index is bounded by the checked source record's first
    field; no independent bound on the recursive payload is required. *)
Theorem nested_generic_projection_index_bounded g v E p pu parameters sort i
 container record (record_view : first_sort_observation_view record) instance pv :
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false -> p.(proj_arg) = 0 ->
 #|pv| = container.(ind_npars) ->
 penv g (subst_instance_valuation copy.(nncopy_instance) v)
   (gco_block _ _ _ _ origin) (nested_generic_observation_parameters g v E) i
   ∈ ind_sem g container record instance v pv ->
 nested_generic_observation_index g v E ∈
   interp_sort (subst_instance_valuation instance v) (fsov_sort _ record_view).
Proof.
 intros shape informative arg count member.
 pose proof (nested_generic_projection_index g v E p pu parameters sort i shape informative) as observed.
 rw arg in observed.
 exact (transpS (fun x => x ∈ interp_sort (subst_instance_valuation instance v)
   (fsov_sort _ record_view)) (sym observed)
   (first_sort_projection_bound g container record record_view instance v pv _ count member)).
Qed.

Theorem nested_generic_leaf_auxiliary_realization g v E n :
 generic_material_leaf_observation Σ owner md copy origin = Some view ->
 nested_generic_observation_index g v E ∈ 𝕍 n ->
 ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (nested_generic_observation_parameters g v E) ≡
 Observed.observed_family n (nested_generic_observation_index g v E).
Proof.
 intros computed small. apply ZFext; intros x member.
 - apply (sndS (Observed.observed_family_values _ _ _)). split; [exact small|].
   exact (fstS (nested_generic_leaf_source_values g v E x computed) member).
 - apply (sndS (nested_generic_leaf_source_values g v E x computed)).
   exact (sndS (fstS (Observed.observed_family_values _ _ _) member)).
Qed.
Theorem nested_generic_leaf_source_small g v E n :
 generic_material_leaf_observation Σ owner md copy origin = Some view ->
 nested_generic_observation_index g v E ∈ 𝕍 n ->
 ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (nested_generic_observation_parameters g v E) ∈ 𝕍 n.
Proof.
 intros computed small. refine (transpS (fun family => family ∈ 𝕍 n)
   (sym (nested_generic_leaf_auxiliary_realization g v E n computed small)) _).
 exact (Observed.observed_family_small n _ small).
Qed.
Theorem nested_generic_leaf_source_elimination g v E (B : ZFSet -> ZFSet) branch :
 generic_material_leaf_observation Σ owner md copy origin = Some view ->
 (forall a, a ∈ nested_generic_observation_index g v E -> branch a ∈ B ⟨tag 0;enc [a]⟩) ->
 forall value, value ∈ ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (nested_generic_observation_parameters g v E) ->
 unary_observation_case g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   view copy.(nncopy_instance) v (nested_generic_observation_parameters g v E) branch value ∈ B value.
Proof.
 intros computed. apply unary_observation_elimination.
 apply nested_generic_observation_parameter_count.
Qed.
End GenericLeafObservations.

Section CheckedUnitArity.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest
 (wfbase : wf (mk_global_env univs rest retro))
 (fresh : fresh_global kn rest) (modeled : env_model (mk_global_env univs rest retro))
 (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing)
   (mk_global_env univs rest retro,md.(ind_universes)) kn md).
Let base := mk_global_env univs rest retro.
Let stage := mk_global_env univs ((kn,InductiveDecl (arities_decl md))::rest) retro.
Definition nested_checked_unit_genv := gAr rest kn md nested_unit_family.
Theorem nested_checked_arity_stage : wf stage × env_model stage.
Proof.
 split.
 - exact (wf_arities_env (unbox wfbase.1) wfbase.2 fresh legal checked).
 - apply (env_model_cons univs retro kn (InductiveDecl (arities_decl md)) rest
     base wfbase eq_refl fresh modeled).
   split; [left; apply variant_arities|].
   exact (block_ok_arities univs retro kn md rest wfbase modeled legal checked).
Qed.
Theorem nested_checked_unit_arity_sound φ :
 (forall Γ t T, typing (stage,φ) Γ t T -> Pty (stage,φ) nested_checked_unit_genv Γ t T) ×
 (forall Γ  t u A, convSpec0 typing (stage,φ) Γ  t u A ->
   Pcm (stage,φ) nested_checked_unit_genv Γ  t u A).
Proof.
 apply (arities_rec_sound univs retro kn md rest φ nested_unit_family
   wfbase fresh modeled nested_checked_arity_stage.2 nested_unit_family_invariant
   (fix_blocks_of_checks _ _ (kernel_fix_checks_ok _))).
 intros. apply nested_unit_fibre_small.
Qed.
Theorem nested_checked_unit_telescope_small φ Γ Δ sorts n v E :
 sorts_local_ctx (lift_typing typing) (stage,φ) Γ Δ sorts ->
 satisfies v (global_ext_constraints (stage,φ)) ->
 (forall s, In s sorts -> forall X, X ∈ interp_sort v s -> X ∈ 𝕍 n) ->
 sat_ctx nested_checked_unit_genv v E Γ ->
 tset nested_checked_unit_genv v (List.rev Δ) E ∈ 𝕍 n.
Proof.
 intros fields hv bounds assignment. apply tset_in_univ, tall_tsmall.
 exact (sorts_ctx_tall (stage,φ) nested_checked_unit_genv
   (nested_checked_unit_arity_sound φ).1 (fun X => X ∈ 𝕍 n)
   Γ Δ sorts fields v hv bounds E assignment).
Qed.
(** Scoping of a checked constructor follows from the source typing
    derivation; it is independent of any completed recursive interpretation. *)
Theorem nested_checked_parameter_scoped :
 tclosed (fun _ => true) 0 (ptel md).
Proof.
 set (base_sound := (sound_in base md.(ind_universes) base modeled wfbase eq_refl).1).
 exact (tclosed_impl _ _ _ _ (fun c h => eq_refl)
   (wfl_tclosed (base,md.(ind_universes)) (genv_of rest) base_sound _ (onParams checked))).
Qed.

Theorem nested_checked_constructor_scoped j body k ctor
 (found : nth_error md.(ind_bodies) j = Some body)
 (constructor_found : nth_error body.(ind_ctors) k = Some ctor) :
 tclosed (fun _ => true) 0 (ptel md) /\
 tclosed (fun _ => true) #|md.(ind_params)| (ctel ctor) /\
 forallb (wfm (fun _ => true) (#|ctel ctor| + #|md.(ind_params)|)) ctor.(cstr_indices).
Proof.
 pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives checked) found) as valid_body.
 destruct (All2_nth_error_Some _ _ (onConstructors valid_body) constructor_found)
   as [sorts [sorts_found valid_constructor]].
 set (stage_sound := (nested_checked_unit_arity_sound md.(ind_universes)).1).
 split.
 - exact nested_checked_parameter_scoped.
 - split.
   + exact (tclosed_impl _ _ _ _ (fun c h => eq_refl) (sorts_tclosed (stage,md.(ind_universes)) nested_checked_unit_genv stage_sound _ _ _ (on_cargs valid_constructor))).
   + eapply (ctx_inst_forallb _ _ _ _ (on_cindices valid_constructor)).
     intros t U judgment. destruct (stage_sound _ _ _ judgment.1) as [closed _].
     rw app_context_length in closed.
     unfold ctel. rw List.length_rev.
     exact (wfm_impl _ _ _ _ (fun c h => eq_refl) closed).
Qed.

(** Source sort bounds discharge the telescope bound; neither a generated
    telescope-typing hypothesis nor a separate smallness hypothesis is used. *)
Theorem nested_checked_unit_constructor_small j body k ctor
 (found : nth_error md.(ind_bodies) j = Some body)
 (constructor_found : nth_error body.(ind_ctors) k = Some ctor) v E :
 satisfies v (global_ext_constraints (stage,md.(ind_universes))) ->
 Sort.is_propositional body.(ind_sort) = false ->
 sat_ctx nested_checked_unit_genv v E md.(ind_params) ->
 tset nested_checked_unit_genv v (List.rev ctor.(cstr_args)) E ∈
   𝕍 (lvl v body.(ind_sort)).
Proof.
 intros hv informative assignment.
 pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives checked) found) as valid_body.
 destruct (All2_nth_error_Some _ _ (onConstructors valid_body) constructor_found)
   as [sorts [sorts_found valid_constructor]].
 refine (nested_checked_unit_telescope_small md.(ind_universes) _ _ _ _ _ _
   (on_cargs valid_constructor) hv _ assignment).
 pose proof (ind_sorts valid_body).2 as bounds.
 revert bounds informative.
 destruct body.(ind_sort) as [| |u]; cbn; [discriminate|discriminate|].
 intros bounds _ s present X member.
 pose proof (proj1 (Forall_forall _ _) (unbox bounds) sorts (nth_error_In _ _ sorts_found)) as all_sorts.
 pose proof (proj1 (Forall_forall _ _) all_sorts s present) as bound.
 destruct bound as [propositional|ordered].
 - rewrite (interp_sort_prop v s propositional) in member.
   apply sub_oneS_in_univ. now apply ZFinpower.
 - destruct s as [| |u']; cbn in ordered; try contradiction. cbn in member |- *.
   exact (univ_le_incl (ordered v hv) X member).
Qed.
End CheckedUnitArity.
(** Structural type-let representatives preserve interpretation for every
    assignment, without a typing/normalization/conversion-soundness premise. *)
Lemma nested_type_zeta_interpretation g v : forall t E,
 interp g v E t ≡ interp g v E (capture_type_zeta t).
Proof.
 fix IH 1. intros t E. destruct t; try reflexivity.
 destruct t4; try reflexivity.
 change (interp g v (scons (interp g v E t1) E) t3 ≡
   interp g v E (subst [t1] 0 (capture_type_zeta t3))).
 refine (trans (IH t3 (scons (interp g v E t1) E)) _).
 apply sym. refine (trans (interp_subst g v [t1] 0 (capture_type_zeta t3) E) _).
 apply interp_ext. intro i.
 exact (trans (subst_env_single g v t1 0 E i) (ins_0 (interp g v E t1) E i)).
Qed.
Theorem nested_capture_type_plan_interpretation g v Γ roots protected
 (plan : capture_type_plan Γ roots protected) t : In t roots -> forall E,
 interp g v E t ≡ interp g v (fun i => E (capture_up (ctp_mask _ _ _ plan) i))
   (capture_term (ctp_mask _ _ _ plan) (capture_type_zeta t)).
Proof.
 intros member E. refine (trans (nested_type_zeta_interpretation g v t E) _).
 pose proof (ctp_computed _ _ _ plan) as computed.
 pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 pose proof (proj1 (andb_true_iff _ _) checked) as checks.
 pose proof (proj2 (proj1 (andb_true_iff _ _) (proj1 checks))) as supported.
 assert (present : In (capture_type_zeta t) (capture_type_roots roots)).
 { apply in_map. exact member. }
 pose proof (proj1 (forallb_forall _ _) supported _ present) as support.
 refine (match capture_term_restore _ _ support in _ = result return
   interp g v E result ≡
   interp g v (fun i => E (capture_up (ctp_mask _ _ _ plan) i))
     (capture_term (ctp_mask _ _ _ plan) (capture_type_zeta t))
   with eq_refl => _ end).
 exact (interp_rename g v (capture_up (ctp_mask _ _ _ plan))
   (capture_term (ctp_mask _ _ _ plan) (capture_type_zeta t)) E).
Qed.
(** Whole uniform prefixes are preserved under the computed projection, so
    clients need not assume a separate per-container prefix equation. *)
Theorem nested_capture_type_prefix_interpretation g v Γ roots protected
 (plan : capture_type_plan Γ roots protected) E :
 map (interp g v E) roots ≡
 map (interp g v (fun i => E (capture_up (ctp_mask _ _ _ plan) i)))
   (map (capture_term (ctp_mask _ _ _ plan)) (capture_type_roots roots)).
Proof.
 unfold capture_type_roots. rw !map_map.
 set (left := interp g v E).
 set (right := fun t => interp g v (fun i => E (capture_up (ctp_mask _ _ _ plan) i))
   (capture_term (ctp_mask _ _ _ plan) (capture_type_zeta t))).
 assert (extensional : forall xs, (forall t, In t xs -> left t ≡ right t) ->
   map left xs ≡ map right xs).
 { induction xs as [|t ts IH]; intro same; cbn; [reflexivity|].
   apply fequal2; [apply same; now left|].
   apply IH. intros x member. apply same. now right. }
 apply extensional. intros t member.
 exact (nested_capture_type_plan_interpretation g v Γ roots protected plan t member E).
Qed.
(** Consume the representative plan carried by the actual generic compiler,
    rather than requiring a caller-chosen capture mask or reduction witness. *)
Section GenericCapture.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
 (owner : kername) (md : mutual_inductive_body) (copy : nested_numbered_copy)
 (origin : generic_copy_origin Σ owner md copy) (target : inductive)
 (u : Instance.t) external (protected : nat -> bool)
 (plan : generic_head_capture_plan Σ owner md copy origin target u external protected).
Let representative := ghcp_representatives _ _ _ _ _ _ _ _ _ plan.
Let mask := ctp_mask _ _ _ representative.
Theorem nested_generic_capture_prefix_interpretation g v E :
 map (interp g v E) (generic_head_capture_roots Σ owner md copy origin external) ≡
 map (interp g v (fun i => E (capture_up mask i)))
   (map (capture_term mask)
     (capture_type_roots (generic_head_capture_roots Σ owner md copy origin external))).
Proof. apply nested_capture_type_prefix_interpretation. Qed.
End GenericCapture.
Section Interpretation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A).
Lemma nested_head_reduction_interpretation Γ t u A :
 positivity_reduction Σ Γ t u -> typing Σ Γ t A ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E t ≡ interp g v E u.
Proof.
 intros reduced typed v E hv hE.
 destruct (conversion_sound Γ  t u A
   (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ t u reduced A typed)) as [sound].
 exact (sndS (sound v E hv hE)).
Qed.
Lemma nested_binder_reduction_interpretation Γ t u A :
 nested_binder_reduction Σ Γ t u -> typing Σ Γ t A ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E t ≡ interp g v E u.
Proof.
 intros reduced typed v E hv hE.
 destruct (conversion_sound Γ  t u A
   (nested_binder_reduction_comparison wfΣ hInj hHeads hNorm Γ t u reduced A typed)) as [sound].
 exact (sndS (sound v E hv hE)).
Qed.
(* Reduction certificates permit pruning the reduct while preserving the
   interpretation of the original root. This does not require the original
   root to pass the literal lexical capture check. *)
Theorem nested_reduced_capture_interpretation Γ t reduct A roots protected mask :
 positivity_reduction Σ Γ t reduct -> typing Σ Γ t A ->
 capture_prune Γ roots protected = Some mask -> In reduct roots ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E t ≡
 interp g v (fun i => E (capture_up mask i)) (capture_term mask reduct).
Proof.
 intros reduced typed computed present v E hv hE.
 eapply trans; [exact (nested_head_reduction_interpretation Γ t reduct A reduced typed v E hv hE)|].
 pose proof (capture_prune_valid Γ roots protected mask computed) as checked.
 pose proof (proj1 (andb_true_iff _ _) checked) as checks.
 pose proof (proj2 (proj1 (andb_true_iff _ _) (proj1 checks))) as roots_supported.
 pose proof (proj1 (forallb_forall (on_free_vars (capture_selected mask)) roots)
   roots_supported reduct present) as supported.
 refine (match capture_term_restore mask reduct supported in _ = result return
   interp g v E result ≡ interp g v (fun i => E (capture_up mask i)) (capture_term mask reduct)
   with eq_refl => _ end).
 exact (interp_rename g v (capture_up mask) (capture_term mask reduct) E).
Qed.
(* Uniform parameters are read through explicit lifts, which are semantically
   the identity; see TO_REVIEW note 77. *)
Lemma nested_up_reduct_typed Γ t r :
 up_reduct Σ Γ t r -> forall A, typing Σ Γ t A -> ∑ B, typing Σ Γ r B.
Proof.
 induction 1 as [a b red|s s' a b rest IH|T0 s' a b rest IH|a b c first IH1 second IH2]; intros T ht.
 - exists T. exact (conv_typing wfΣ _  _ _ _ (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ a b red T ht)).2.
 - destruct (inversion_tUp ht) as [hA _]. exact (IH _ hA).
 - destruct (ComputationalSoundness.inversion_tUpA_parts ht) as (na & sA & sB & A0 & B0 & s0 & sT & sU & eT & ha & _).
   exact (IH _ ha).
 - destruct (IH1 _ ht) as [B hb]. exact (IH2 _ hb).
Qed.
Lemma nested_up_reduct_interpretation Γ t r A :
 up_reduct Σ Γ t r -> typing Σ Γ t A ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E t ≡ interp g v E r.
Proof.
 intros reduced. revert A.
 induction reduced as [a b red|s s' a b rest IH|T0 s' a b rest IH|a b c first IH1 second IH2]; intros T ht v E hv hE.
 - exact (nested_head_reduction_interpretation Γ a b T red ht v E hv hE).
 - destruct (inversion_tUp ht) as [hA _]. cbn [interp]. exact (IH _ hA v E hv hE).
 - destruct (ComputationalSoundness.inversion_tUpA_parts ht) as (na & sA & sB & A0 & B0 & s0 & sT & sU & eT & ha & _).
   cbn [interp]. exact (IH _ ha v E hv hE).
 - destruct (nested_up_reduct_typed Γ a b first T ht) as [B hb].
   exact (trans (IH1 T ht v E hv hE) (IH2 B hb v E hv hE)).
Qed.
Lemma nested_up_of_interpretation v E p r :
 up_of p r -> interp g v E r ≡ interp g v E p.
Proof. induction 1; cbn [interp]; [reflexivity|assumption|assumption]. Qed.
Lemma nested_uniform_prefix_interpretation Γ actual formal :
 All2 (fun arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) actual formal ->
 All (fun t => ∑ A, typing Σ Γ t A) actual ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 map (interp g v E) actual ≡ map (interp g v E) formal.
Proof.
 intros reduced. induction reduced as [|t u ts us [r [step lifted]] steps IH]; intros typed v E hv hE.
 - reflexivity.
 - inversion typed as [|? ? [A ht] rest]; subst. cbn. apply fequal2.
   + exact (trans (nested_up_reduct_interpretation Γ t r A step ht v E hv hE)
       (nested_up_of_interpretation v E u r lifted)).
   + exact (IH rest v E hv hE).
Qed.
End Interpretation.

Theorem nested_modeled_binder_reduction {cf : checker_flags} (Σ : global_env_ext)
 (wfΣ : wf Σ) (modeled : env_model Σ.1)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} Γ t u A :
 nested_binder_reduction Σ Γ t u -> typing Σ Γ t A ->
 forall v E, satisfies v (global_ext_constraints Σ) ->
 sat_ctx (genv_of Σ.1.(declarations)) v E Γ ->
 interp (genv_of Σ.1.(declarations)) v E t ≡ interp (genv_of Σ.1.(declarations)) v E u.
Proof.
 destruct Σ as [base universes]. cbn in *.
 apply (nested_binder_reduction_interpretation (Σ:=(base,universes)) wfΣ hInj hHeads _
   (sound_in base universes base modeled wfΣ eq_refl).2).
Qed.
End ModelNestedTypedReduction.
