(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity MetaRocq.SetModel.Core.SetLogic.
Require MetaRocq.SetModel.Core.SetTheory Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.Logic.StrictProp.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICAnnotatedSpine.
Require MetaRocq.PCUIC.PCUICTelescopeWf MetaRocq.PCUIC.PCUICAnnotatedCumulTyping.
Require MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.Conversion.PCUICNormalSound.
Require MetaRocq.PCUIC.Conversion.PCUICComputationalNormalSound MetaRocq.PCUIC.PCUICConversionBoundary.
Require MetaRocq.SafeChecker.PCUICNestedPositivitySyntax MetaRocq.SafeChecker.PCUICNestedPositivityTransport.
Require MetaRocq.PCUIC.Typing.PCUICUnivSubstitutionTyp.
(** Positivity normalization is interpreted through typed conversion. No
    semantic equation is assumed for an arbitrary untyped reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICOnFreeVars PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedFibres ModelGlobal ModelRelBlock NestedCapturePruning NestedCaptureReduction NestedGenericMaterialCaptures NestedUnaryObservations ModelObservations NestedGenericHeadCaptures
 NestedExpansionNumbering NestedGenericCopyCaptures.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedFibres.ModelNestedObservedFamily MetaRocq.SetModel.Nested.Pipeline.NestedCaptureReduction.NestedCaptureZeta MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation.
From Stdlib Require Import ssreflect ssrbool Lia.
Module ModelNestedTypedReduction (Import Z : IZFU) (Import C : ChoiceOp Z).
(** Keep supported-container bounds in the same semantic environment structure
    as source interpretation; separate functor instantiations have distinct records. *)
Include ModelRelBlock.ModelRelBlock Z C.
Include ModelObservations.ModelObservations Z.
Import L.
Module Observed := ModelNestedObservedFamily.ModelNestedObservedFamily Z.
Set Default Goal Selector "!".

(** Constructor observations are bounded from the existing modeled source
    declaration, including dependent field and result-index guards. *)
Lemma modeled_constructor_observation_small {cf : checker_flags} Σ ind md body u v args k :
 env_model Σ -> declared_inductive Σ ind md body ->
 satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ,md.(ind_universes))) ->
 Sort.is_propositional body.(ind_sort) = false ->
 #|firstn md.(ind_npars) args| = context_assumptions md.(ind_params) ->
 tsat (genv_of Σ.(declarations)) (subst_instance_valuation u v) (ptel md) junk
   (firstn md.(ind_npars) args) ->
 constructor_observation (genv_of Σ.(declarations)) md body u v args k ∈
   𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros modeled declared universes informative count parameters.
 unfold constructor_observation.
 destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|apply empty_in_univ].
 apply setComp_sorting. apply tset_in_univ.
 destruct (em_small Σ modeled ind md body k cd _ _ declared found universes informative count parameters) as [small]. exact small.
Qed.
Lemma modeled_constructor_observation_lookup_small {cf : checker_flags} Σ ind md body u v args k :
 env_model Σ -> declared_inductive Σ ind md body ->
 satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ,md.(ind_universes))) ->
 Sort.is_propositional body.(ind_sort) = false ->
 #|firstn md.(ind_npars) args| = context_assumptions md.(ind_params) ->
 tsat (genv_of Σ.(declarations)) (subst_instance_valuation u v) (ptel md) junk
   (firstn md.(ind_npars) args) -> k < #|body.(ind_ctors)| ->
 dnth k (constructor_observation_index (genv_of Σ.(declarations)) md body u v args) ∈
   𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros modeled declared universes informative count parameters bounded.
 exact (transpS (fun data => data ∈ 𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)))
   (sym (constructor_observation_lookup _ md body u v args k bounded))
   (modeled_constructor_observation_small Σ ind md body u v args k modeled declared universes informative count parameters)).
Qed.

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
 (forall Γ t T, (stage,φ) ⨾ Γ ⊢ t : T -> Pty (stage,φ) nested_checked_unit_genv Γ t T) ×
 (forall Γ  t u A, (stage,φ) ⨾ Γ ⊢ t ≡ u : A ->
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
 - rw (interp_sort_prop v s propositional) in member.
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
 positivity_reduction Σ Γ t u -> Σ ⨾ Γ ⊢ t : A ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E t ≡ interp g v E u.
Proof.
 intros reduced typed v E hv hE.
 destruct (conversion_sound Γ  t u A
   (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ t u reduced A typed)) as [sound].
 exact (sndS (sound v E hv hE)).
Qed.
Lemma nested_binder_reduction_interpretation Γ t u A :
 nested_binder_reduction Σ Γ t u -> Σ ⨾ Γ ⊢ t : A ->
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
 positivity_reduction Σ Γ t reduct -> Σ ⨾ Γ ⊢ t : A ->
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
 up_reduct Σ Γ t r -> forall A, Σ ⨾ Γ ⊢ t : A -> ∑ B, Σ ⨾ Γ ⊢ r : B.
Proof.
 induction 1 as [a b red|s s' a b rest IH|T0 s' a b rest IH|a b c first IH1 second IH2]; intros T ht.
 - exists T. exact (conv_typing wfΣ _  _ _ _ (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ a b red T ht)).2.
 - destruct (inversion_tUp ht) as [hA _]. exact (IH _ hA).
 - destruct (ComputationalSoundness.inversion_tUpA_parts ht) as (na & sA & sB & A0 & B0 & s0 & sT & sU & eT & ha & _).
   exact (IH _ ha).
 - destruct (IH1 _ ht) as [B hb]. exact (IH2 _ hb).
Qed.
Lemma nested_up_reduct_interpretation Γ t r A :
 up_reduct Σ Γ t r -> Σ ⨾ Γ ⊢ t : A ->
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
 All (fun t => ∑ A, Σ ⨾ Γ ⊢ t : A) actual ->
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
 nested_binder_reduction Σ Γ t u -> Σ ⨾ Γ ⊢ t : A ->
 forall v E, satisfies v (global_ext_constraints Σ) ->
 sat_ctx (genv_of Σ.1.(declarations)) v E Γ ->
 interp (genv_of Σ.1.(declarations)) v E t ≡ interp (genv_of Σ.1.(declarations)) v E u.
Proof.
 destruct Σ as [base universes]. cbn in *.
 apply (nested_binder_reduction_interpretation (Σ:=(base,universes)) wfΣ hInj hHeads _
   (sound_in base universes base modeled wfΣ eq_refl).2).
Qed.
End ModelNestedTypedReduction.

Module ModelNestedMarker.
(** A fresh symbolic recursive head denotes the original family with its
    fixed prefix restored. This proves the recursive abstraction case; it
    does not posit interpretation preservation of a whole abstraction tree. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity.
Import MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.SetTheory.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Module ModelNestedMarker (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTypedReduction.ModelNestedTypedReduction Z C.
Import L.
Set Default Goal Selector "!".
Definition nested_marker_env (g : genv) marker owner u formal E : genv :=
 {| g_const := g.(g_const);
    g_ind := fun ind ui v args =>
      if (ind == marker) && (ui == u)
      then g.(g_ind) owner u v (map (interp g v E) formal ++ args)
      else g.(g_ind) ind ui v args;
    g_ctor := g.(g_ctor); g_branch := g.(g_branch) |}.
Lemma nested_marker_env_agrees g marker owner u formal E :
 genv_agree (fun kn => negb (marker.(inductive_mind) == kn)) g
   (nested_marker_env g marker owner u formal E).
Proof.
 split; [intros; reflexivity|]. split; [|split; intros; reflexivity].
 intros ind ui v args away. cbn [nested_marker_env g_ind].
 destruct (ind == marker) eqn:same; [|reflexivity].
 apply eqb_eq in same. subst ind. rw eqb_refl in away. discriminate.
Qed.
Lemma nested_marker_arguments g marker owner u formal E v args :
 forallb (no_ind_occ marker.(inductive_mind)) args ->
 map (interp g v E) args ≡ map (interp (nested_marker_env g marker owner u formal E) v E) args.
Proof.
 induction args as [|x xs ih]; cbn; intro fresh; [reflexivity|].
 apply andb_prop in fresh as [head tail]. apply fequal2; [|exact (ih tail)].
 apply (interp_genv_noocc g (nested_marker_env g marker owner u formal E) v x E marker.(inductive_mind));
 [intros; reflexivity|apply nested_marker_env_agrees|exact head].
Qed.
Lemma nested_marker_recursive_semantics g marker owner u formal E v nrec args :
 forallb (no_ind_occ marker.(inductive_mind)) args ->
 map (interp g v E) (firstn nrec args) ≡ map (interp g v E) formal ->
 interp g v E (tInd owner u args) ≡
 interp (nested_marker_env g marker owner u formal E) v E (tInd marker u (skipn nrec args)).
Proof.
 intros fresh prefix. cbn [interp nested_marker_env g_ind]. rw !eqb_refl. cbn.
 apply fequal.
 transitivity (map (interp g v E) (firstn nrec args) ++ map (interp g v E) (skipn nrec args)).
 - rw -map_app firstn_skipn. reflexivity.
 - apply fequal2; [exact prefix|]. apply nested_marker_arguments, forallb_skipn, fresh.
Qed.
Theorem nested_typed_recursive_abstraction {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} g
 (conversion_sound : forall Γ  t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> Pcm Σ g Γ  t u A)
 Γ marker owner u formal E v nrec args :
 forallb (no_ind_occ marker.(inductive_mind)) args ->
 All2 (fun arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) (firstn nrec args) formal ->
 All (fun t => ∑ A, Σ ⨾ Γ ⊢ t : A) (firstn nrec args) ->
 satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E (tInd owner u args) ≡
 interp (nested_marker_env g marker owner u formal E) v E (tInd marker u (skipn nrec args)).
Proof.
 intros fresh reduces typed hv hE. apply nested_marker_recursive_semantics; [exact fresh|].
 exact (nested_uniform_prefix_interpretation wfΣ hInj hHeads g conversion_sound
   Γ (firstn nrec args) formal reduces typed v E hv hE).
Qed.
Lemma nested_marker_lifted_prefix g v formal k E E' :
 (forall i, E' (k+i) ≡ E i) ->
 map (interp g v E') (map (lift0 k) formal) ≡ map (interp g v E) formal.
Proof.
 intro outer. induction formal as [|t ts IH]; cbn; [reflexivity|].
 apply fequal2; [|exact IH].
 exact (trans (interp_lift0 g v k t E') (interp_ext g v t _ E outer)).
Qed.
Lemma nested_marker_under_binders g marker owner u formal k E E' :
 (forall i, E' (k+i) ≡ E i) ->
 genv_eq (nested_marker_env g marker owner u (map (lift0 k) formal) E')
   (nested_marker_env g marker owner u formal E).
Proof.
 intro outer. split; [intros; reflexivity|]. split; [|split; intros; reflexivity].
 intros ind ui v args. cbn [nested_marker_env g_ind].
 destruct ((ind == marker) && (ui == u)); [|reflexivity]. apply fequal.
 apply fequal2; [exact (nested_marker_lifted_prefix g v formal k E E' outer)|reflexivity].
Qed.
Theorem nested_marker_under_binders_interpretation g marker owner u formal k E E' v local t :
 (forall i, E' (k+i) ≡ E i) ->
 interp (nested_marker_env g marker owner u (map (lift0 k) formal) E') v local t ≡
 interp (nested_marker_env g marker owner u formal E) v local t.
Proof.
 intro outer. destruct (interp_genv_eq_box _ _ v t
   (nested_marker_under_binders g marker owner u formal k E E' outer)) as [same]. apply same.
Qed.
Lemma nested_marker_substitution_environment g marker owner u formal root v s E :
 All (no_ind_occ marker.(inductive_mind)) s -> forall i,
 subst_env g v s 0 E i ≡
 subst_env (nested_marker_env g marker owner u formal root) v s 0 E i.
Proof.
 intros absent i. unfold subst_env. cbn. rw Nat.sub_0_r.
 destruct (Nat.ltb_spec i #|s|) as [inside|outside]; [|reflexivity].
 apply (interp_genv_noocc g (nested_marker_env g marker owner u formal root) v _ E marker.(inductive_mind));
 [intros; reflexivity|apply nested_marker_env_agrees|].
 have every := All_forallb _ _ absent.
 apply (proj1 (forallb_forall _ _) every). apply nth_In. exact inside.
Qed.
End ModelNestedMarker.
End ModelNestedMarker.

Module ModelNestedAbstraction.
(** Interpretation of a complete, typed original abstraction source. The
    symbolic target is interpreted by a fresh-marker alias, not assumed typed. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.Logic.StrictProp.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICAnnotatedSpine MetaRocq.PCUIC.PCUICTelescopeWf MetaRocq.PCUIC.PCUICAnnotatedCumulTyping MetaRocq.PCUIC.PCUICCumulativitySpec.
Import MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity MetaRocq.PCUIC.Conversion.PCUICNormalSound MetaRocq.PCUIC.Conversion.PCUICComputationalNormalSound.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.PCUICConversionBoundary.
Import MetaRocq.SafeChecker.PCUICNestedPositivitySyntax MetaRocq.SafeChecker.PCUICNestedPositivityTransport.
Import MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.SetTheory ModelNestedTypedReduction.ModelNestedMarker.
Module ModelNestedAbstraction (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMarker.ModelNestedMarker Z C.
Import L.
Set Default Goal Selector "!".
Section Interpretation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 (owner marker : inductive) (u : Instance.t) (nrec : nat)
 (fresh : fresh_global marker.(inductive_mind) Σ.1.(declarations)).
Lemma nested_ctx_arguments_typed Γ args Δ : ctx_inst (typing Σ) Γ args Δ ->
 All (fun t => ∑ A, Σ ⨾ Γ ⊢ t : A) args.
Proof. induction 1; [constructor|constructor; [now exists t|assumption]|assumption]. Qed.
Lemma nested_ind_arguments_typed Γ ind ui args T : Σ ⨾ Γ ⊢ tInd ind ui args : T ->
 All (fun t => ∑ A, Σ ⨾ Γ ⊢ t : A) args.
Proof.
 intro typed. destruct (typing_ind_args typed ind ui args eq_refl) as [md [body [_ [_ inst]]]].
 exact (nested_ctx_arguments_typed _ _ _ inst).
Qed.
Fixpoint nested_abstraction_interpretation parameters Γ source target
 (abstraction : abstract_nested_constructor Σ owner marker u nrec parameters Γ source target)
 {struct abstraction} : forall T, typing Σ Γ source T ->
 ModelSets.Box (forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E source ≡ interp (nested_marker_env g marker owner u parameters E) v E target).
Proof.
 destruct abstraction as [parameters Γ t absent|parameters Γ args uniform absent|
  parameters Γ ind ui args args' foreign arguments|
  parameters Γ na sA sB A B A' B' domain codomain|
  parameters Γ na sA sB A B b A' b' domain body|
  parameters Γ t reduct abstracted reduces abstraction|
  parameters Γ s s' A A' abstraction|
  parameters Γ T0 s' f f' abstraction]; intros T typed; constructor; intros v E hv hE.
 - apply (interp_genv_noocc g _ v t E marker.(inductive_mind));
   [intros; reflexivity|apply nested_marker_env_agrees|].
   exact (typing_subject_fresh_absent _ _ _ _ wfΣ fresh typed).
 - apply (nested_typed_recursive_abstraction (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
     Γ marker owner u parameters E v nrec args).
   + pose proof (typing_subject_fresh_absent _ _ _ _ wfΣ fresh typed) as absent_marker.
     cbn in absent_marker. apply andb_prop in absent_marker as [_ all]. exact all.
   + exact uniform.
   + apply All_firstn. exact (nested_ind_arguments_typed _ _ _ _ _ typed).
   + exact hv.
   + exact hE.
 - pose proof (nested_ind_arguments_typed _ _ _ _ _ typed) as typed_args.
   assert (values : map (interp g v E) args ≡
     map (interp (nested_marker_env g marker owner u parameters E) v E) args').
   { clear typed. revert typed_args. induction arguments as [|t t' ts ts' a rest IH]; intro types; [reflexivity|].
     inversion types as [|? ? [A ht] tail]; subst. cbn. apply fequal2; [|exact (IH tail)].
     destruct (nested_abstraction_interpretation _ _ _ _ a A ht) as [same]. exact (same v E hv hE). }
   cbn [interp]. refine (trans (fequal (g.(g_ind) ind ui v) values) _).
   pose proof (typing_subject_fresh_absent _ _ _ _ wfΣ fresh typed) as absent_marker.
   cbn in absent_marker. apply andb_prop in absent_marker as [away _].
   exact (fstS (sndS (nested_marker_env_agrees g marker owner u parameters E)) ind ui v _ away).
 - pose proof (unlift_TypUniv (annotated_prod_decl typed)) as typed_domain.
   pose proof (inversion_Prod_codom typed) as typed_codomain.
   destruct (nested_abstraction_interpretation _ _ _ _ domain _ typed_domain) as [same_domain].
   destruct (nested_abstraction_interpretation _ _ _ _ codomain _ typed_codomain) as [same_codomain].
   assert (bodies : forall a, a ∈ interp g v E A ->
     interp g v (scons a E) B ≡ interp (nested_marker_env g marker owner u parameters E) v (scons a E) B').
   { intros a ha. refine (trans (same_codomain v (scons a E) hv _) _).
     - split; [exact hE|split; [exact ha|exact ttS]].
     - apply nested_marker_under_binders_interpretation. intro i. reflexivity. }
   cbn [interp]. destruct (Sort.is_propositional sB).
   + apply propPi_ext; [exact (same_domain v E hv hE)|exact bodies].
   + apply setPi_ext; [exact (same_domain v E hv hE)|exact bodies].
 - destruct (ComputationalSoundness.annotated_lambda_parts typed) as [typed_domain [typed_codomain typed_body]].
   destruct (nested_abstraction_interpretation _ _ _ _ domain _ (unlift_TypUniv typed_domain)) as [same_domain].
   destruct (nested_abstraction_interpretation _ _ _ _ body _ typed_body) as [same_body].
   cbn [interp]. destruct (Sort.is_propositional sB); [reflexivity|].
   apply lam_ext; [exact (same_domain v E hv hE)|]. intros a ha.
   refine (trans (same_body v (scons a E) hv _) _).
   + split; [exact hE|split; [exact ha|exact ttS]].
   + apply nested_marker_under_binders_interpretation. intro i. reflexivity.
 - pose proof (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ t reduct reduces T typed) as comparison.
   pose proof (conv_typing wfΣ _  _ _ _ comparison).2 as typed_reduct.
   destruct (nested_abstraction_interpretation _ _ _ _ abstraction T typed_reduct) as [same].
   exact (trans (nested_head_reduction_interpretation (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
     Γ t reduct T reduces typed v E hv hE) (same v E hv hE)).
 - destruct (inversion_tUp typed) as [typed_A _].
   destruct (nested_abstraction_interpretation _ _ _ _ abstraction _ typed_A) as [same].
   cbn [interp]. exact (same v E hv hE).
 - (* An arity lift is interpreted as its body. *)
   destruct (ComputationalSoundness.inversion_tUpA_parts typed) as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eT & typed_f & _).
   destruct (nested_abstraction_interpretation _ _ _ _ abstraction _ typed_f) as [same].
   cbn [interp]. exact (same v E hv hE).
Defined.
Theorem nested_abstraction_instantiated parameters Γ source target
 (abstraction : abstract_nested_constructor Σ owner marker u nrec parameters Γ source target)
 T (typed : Σ ⨾ Γ ⊢ source : T) s :
 All (no_ind_occ marker.(inductive_mind)) s ->
 forall v E, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v s 0 E) Γ ->
 interp g v E (subst s 0 source) ≡
 interp (nested_marker_env g marker owner u parameters (subst_env g v s 0 E)) v E (subst s 0 target).
Proof.
 intros absent v E hv scoped.
 destruct (nested_abstraction_interpretation parameters Γ source target abstraction T typed) as [same].
 refine (trans (interp_subst g v s 0 source E) _).
 refine (trans (same v _ hv scoped) _).
 refine (trans _ (sym (interp_subst _ v s 0 target E))).
 apply interp_ext. apply nested_marker_substitution_environment. exact absent.
Qed.
End Interpretation.
Theorem nested_modeled_abstraction {cf : checker_flags} (Σ : global_env_ext)
 (wfΣ : wf Σ) (modeled : env_model Σ.1)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 owner marker u nrec parameters Γ source target T :
 fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source target ->
 Σ ⨾ Γ ⊢ source : T ->
 forall v E, satisfies v (global_ext_constraints Σ) ->
 sat_ctx (genv_of Σ.1.(declarations)) v E Γ ->
 interp (genv_of Σ.1.(declarations)) v E source ≡
 interp (nested_marker_env (genv_of Σ.1.(declarations)) marker owner u parameters E) v E target.
Proof.
 destruct Σ as [base universes]. cbn in *. intros fresh abstraction typed.
 destruct (nested_abstraction_interpretation (Σ:=(base,universes)) wfΣ hInj hHeads _
   (sound_in base universes base modeled wfΣ eq_refl).2 owner marker u nrec fresh
   parameters Γ source target abstraction T typed) as [same]. exact same.
Qed.
End ModelNestedAbstraction.
End ModelNestedAbstraction.

Module ModelNestedInstantiation.
(** Universe and actual-argument instantiation of typed source abstraction.
    Only the original declaration supplies typing; the fresh symbolic head is
    interpreted by an alias. Actual arguments must not mention that head. *)
Import Stdlib.ssr.ssreflect Stdlib.Logic.StrictProp.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.Typing.PCUICUnivSubstitutionTyp.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity.
Import MetaRocq.SafeChecker.PCUICNestedPositivityTransport.
Import MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.SetTheory ModelNestedTypedReduction.ModelNestedAbstraction.
Module ModelNestedInstantiation (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedAbstraction.ModelNestedAbstraction Z C.
Import L.
Set Default Goal Selector "!".
Section Interpretation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A).
Theorem nested_declared_abstraction_instantiated name decl owner marker u nrec formal Γ source target T instance actual :
 lookup_env Σ.1 name = Some decl ->
 consistent_instance_ext Σ (universes_decl_of_decl decl) instance ->
 fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 abstract_nested_constructor Σ owner marker u nrec formal Γ source target ->
 (Σ.1,universes_decl_of_decl decl) ⨾ Γ ⊢ source : T ->
 All (no_ind_occ marker.(inductive_mind)) actual ->
 forall v E, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) Γ@[instance] ->
 interp g v E (nested_constructor_instance instance actual source) ≡
 interp (nested_marker_env g marker owner u@[instance]
   (map (subst_instance instance) formal) (subst_env g v (List.rev actual) 0 E)) v E
   (nested_constructor_instance instance actual target).
Proof.
 intros found consistent fresh abstraction typed absent v E hv hE.
 pose proof (typing_subst_instance_decl Σ Γ source T name decl instance wfΣ found typed consistent) as instantiated.
 pose proof (nested_abstraction_instance Σ instance owner marker u nrec formal Γ source target abstraction
   (subst_instance instance Γ)) as transported.
 exact (nested_abstraction_instantiated (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
   owner marker (subst_instance instance u) nrec fresh _ _ _ _ transported _ instantiated
   (List.rev actual) (All_rev _ _ _ absent) v E hv hE).
Qed.
End Interpretation.
End ModelNestedInstantiation.
End ModelNestedInstantiation.
