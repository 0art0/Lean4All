(* Distributed under the terms of the MIT license. *)
(** Legal, abstract-instance-stable uniform-prefix slices of the actual global
    block fixed point. Source locality is derived from staged certificates;
    monotonicity and informative-fibre bounds of the modeled container remain
    explicit. No equivalence of arbitrary completed and staged comparisons is
    asserted. The singleton restriction matches current nested openings. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICContextSubst PCUICCaseInstantiation PCUICUnivSubst PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf PCUICComparisonPositivity PCUICInduction PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedStagedUniformity ModelNestedStagedConstructorLocality ModelNestedInvariantFixedPoint ModelRelBlock NestedFixedPoint NestedGuardedObservation.
Module ModelNestedLawfulSlices (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedStagedConstructorLocality.ModelNestedStagedConstructorLocality Z C.
Module I := ModelNestedInvariantFixedPoint.ModelNestedInvariantFixedPoint Z.
Module V := ModelRelBlock.ModelRelBlock Z C.
Import L.
Set Default Goal Selector "!".
Definition slice_lawful md constraints w : Prop :=
 vagree w (V.wabs md w) /\ satisfies w constraints.
Lemma slice_lawful_inv md constraints w w' : vagree w w' ->
 slice_lawful md constraints w -> slice_lawful md constraints w'.
Proof.
 intros same [stable valid]. split; [|exact (V.satisfies_vagree _ _ _ same valid)].
 exact (V.vagree_trans' _ _ _ (vagree_sym' _ _ same)
   (V.vagree_trans' _ _ _ stable (V.wabs_vagree _ _ _ same))).
Qed.
Lemma slice_lawful_abstract md constraints w : slice_lawful md constraints w ->
 slice_lawful md constraints (V.wabs md w).
Proof. intros [same valid]. apply (slice_lawful_inv md constraints w _ same). split; assumption. Qed.
Definition slice_region md constraints n prefix : vfam :=
 fun w j args x => exS (slice_lawful md constraints w) (fun _ => firstn n args ≡ prefix).
Definition slice_candidate md constraints n prefix (R : vfam) : vfam :=
 fun w j args x => slice_region md constraints n prefix w j args x ∧ R w j args x.
Lemma slice_region_inv md constraints n prefix : vfam_inv (slice_region md constraints n prefix).
Proof. intros w w' same j args x [valid chosen]. exists (slice_lawful_inv _ _ _ _ same valid). exact chosen. Qed.
Lemma slice_candidate_inv md constraints n prefix R : vfam_inv R ->
 vfam_inv (slice_candidate md constraints n prefix R).
Proof.
 intros inv w w' same j args x [region member]. split.
 - exact (slice_region_inv _ _ _ _ _ _ same _ _ _ region).
 - exact (inv _ _ same _ _ _ member).
Qed.
Lemma slice_candidate_below md constraints n prefix R : vfam_le (slice_candidate md constraints n prefix R) R.
Proof. intros w j args x [_ member]. exact member. Qed.
Lemma slice_candidate_head completed rest kn md constraints n prefix R j w suffix
 (count : n = #|prefix|) (valid : slice_lawful md constraints w) :
 (gAr_source completed rest kn md R).(g_ind) (mkInd kn j) (abstract_ind_instance md) w (prefix ++ suffix) ≡
 (gAr_source completed rest kn md (slice_candidate md constraints n prefix R)).(g_ind)
   (mkInd kn j) (abstract_ind_instance md) w (prefix ++ suffix).
Proof.
 cbn [gAr_source gV g_ind]. rw eqb_refl.
 apply ZFext; intros x h; apply ZFincomp in h; apply ZFincomp.
 - destruct h as [bound member]. split; [exact bound|]. split; [|exact member].
   exists (slice_lawful_abstract _ _ _ valid). rw (firstn_app_left _ _ _ count). reflexivity.
 - destruct h as [bound [_ member]]. split; assumption.
Qed.

Section Checked.

Context (completed : bool).

Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro))
 (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md).
Let base := mk_global_env univs rest retro.
Let stage := mk_global_env univs ((kn,InductiveDecl (arities_decl md))::rest) retro.
Let Σ := (stage,md.(ind_universes)).
Context (R : vfam) (invariant : vfam_inv R)
 (small : forall u v j body args,
   consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
   nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit (gAr_source completed rest kn md R) md (subst_instance_valuation u v) args ->
   fib (bbnd md (subst_instance_valuation u v)) (R (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort))).
Context (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Theorem slice_constructor_fits (S : vfam) (invS : vfam_inv S) (below : vfam_le S R)  n body k cd
 (at_body : nth_error md.(ind_bodies) 0 = Some body)
 (at_constructor : nth_error body.(ind_ctors) k = Some cd)
 (bound : n <= context_assumptions md.(ind_params))
 (certificate : staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0) (abstract_ind_instance md) n
   (firstn n (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd))
 v pv indices values (count : #|pv| = context_assumptions md.(ind_params))
 (fitted : tsat (gAr_source completed rest kn md R) v (ptel md) junk pv)
 (hv : satisfies v (global_ext_constraints Σ))
 (slice : forall suffix,
   (gAr_source completed rest kn md R).(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (firstn n pv ++ suffix) ≡
   (gAr_source completed rest kn md S).(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (firstn n pv ++ suffix)) :
 ctor_fits (gAr_source completed rest kn md R) v md body pv indices k values ↔
 ctor_fits (gAr_source completed rest kn md S) v md body pv indices k values.
Proof.
 have valid := (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked).1.
 have source_sound := uniform_source_original_staged_sound univs retro kn md rest md.(ind_universes)
   wfbase fresh modeled legal checked completed R invariant small.
 have restricted_sound := uniform_source_original_staged_sound univs retro kn md rest md.(ind_universes)
   wfbase fresh modeled legal checked completed S invS
   (uniform_source_below_fibre_small univs retro kn md rest md.(ind_universes)
     wfbase fresh modeled legal checked completed R S below small).
 have body_checked := Alli_nth_error _ _ _ _ _ _ (onInductives checked) at_body.
 assert (present : In cd body.(ind_ctors)) by (eapply nth_error_In; exact at_constructor).
 destruct (All2_In _ _ _ cd present (onConstructors body_checked)) as [[sorts constructor]].
 destruct (staged_checked_constructor_types (base,md.(ind_universes)) kn md body cd sorts valid constructor)
   as [s [raw expanded]].
 assert (source_scoped : wfm (fun _ => true) #|md.(ind_params)|
   (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd))).
 { eapply wfm_impl; [intros; reflexivity|exact (source_sound.1 _ _ _ raw).1]. }
 assert (parameters_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params))).
 { eapply tclosed_impl; [intros; reflexivity|].
   exact (bo_params _ _ _ (block_ok_arities univs retro kn md rest wfbase modeled legal checked)). }
 eapply (staged_constructor_fits_locality (Σ:=Σ) valid hInj hHeads
   (gAr_source completed rest kn md R) (gAr_source completed rest kn md S))
   with (s:=s); try eassumption.
 - exact source_sound.2.
 - exact restricted_sound.2.
 - intros; reflexivity.
 - apply gV_agree.
 - exact (uniform_checked_parameters_absent univs retro kn md rest wfbase fresh checked).
Qed.
Theorem slice_family_values (S : vfam) (invS : vfam_inv S) (below : vfam_le S R)  n body
 (at_body : nth_error md.(ind_bodies) 0 = Some body)
 (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 v pv indices x (count : #|pv| = context_assumptions md.(ind_params))
 (fitted : tsat (gAr_source completed rest kn md R) v (ptel md) junk pv)
 (hv : satisfies v (global_ext_constraints Σ))
 (slice : forall suffix,
   (gAr_source completed rest kn md R).(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (firstn n pv ++ suffix) ≡
   (gAr_source completed rest kn md S).(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (firstn n pv ++ suffix)) :
 is_ctor_val (gAr_source completed rest kn md R) v md body pv indices x ↔
 is_ctor_val (gAr_source completed rest kn md S) v md body pv indices x.
Proof.
 assert (fits : forall k values,
   ctor_fits (gAr_source completed rest kn md R) v md body pv indices k values ↔
   ctor_fits (gAr_source completed rest kn md S) v md body pv indices k values).
 { intros k values. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found.
   - exact (slice_constructor_fits S invS below n body k cd at_body found bound
       (All_nth_error _ _ _ _ _ certificates found) v pv indices values count fitted hv slice).
   - unfold ctor_fits. rw found. split; exact (fun h => h). }
 split; intros [k [values [same present]]]; exists k; exists values; split; [exact same| |exact same|].
 - exact (fstS (fits k values) present).
 - exact (sndS (fits k values) present).
Qed.

Theorem slice_operator_locality (S : vfam) (invS : vfam_inv S) (below : vfam_le S R)  n body
 (at_body : nth_error md.(ind_bodies) 0 = Some body)
 (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 v args x (hv : satisfies v (global_ext_constraints Σ))
 (slice : forall suffix,
   (gAr_source completed rest kn md R).(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (firstn n args ++ suffix) ≡
   (gAr_source completed rest kn md S).(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (firstn n args ++ suffix)) :
 blockΨ (block_base (genv_of rest) kn (if completed then md else arities_decl md)) kn md R v 0 args x ↔
 blockΨ (block_base (genv_of rest) kn (if completed then md else arities_decl md)) kn md
   S v 0 args x.
Proof.
 unfold blockΨ. rw at_body.
 destruct (md.(ind_npars) <=? #|args|) eqn:enough;
   [apply Nat.leb_le in enough|split; intros [bad _]; destruct bad].
 assert (count : #|firstn md.(ind_npars) args| = context_assumptions md.(ind_params)).
 { rw length_firstn (Nat.min_l _ _ enough). symmetry. exact (onNpars checked). }
 assert (prefix : firstn n (firstn md.(ind_npars) args) = firstn n args).
 { rw firstn_firstn. f_equal. apply Nat.min_l. rw -(onNpars checked). exact bound. }
 assert (parameters : tsat (gAr_source completed rest kn md R) v (ptel md) junk (firstn md.(ind_npars) args) ↔
   tsat (gAr_source completed rest kn md S) v (ptel md) junk (firstn md.(ind_npars) args)).
 { have agreement := uniform_source_checked_parameters univs retro kn md rest wfbase fresh modeled legal checked completed R
     S v.
   split; intro fit.
   - exact (tsat_agree _ _ _ _ _ _ _ _ agreement (fun i => eqS_refl _) fit).
   - exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ agreement) (fun i => eqS_refl _) fit). }
 split; intros [size [fit [member projections]]]; split; [exact size| |exact size|].
 - split; [exact (fstS parameters fit)|]. split; [|exact projections].
   apply in_ind_sem_v. apply in_ind_sem_v in member.
   have same := slice_family_values S invS below n body at_body bound certificates v
     (firstn md.(ind_npars) args) (skipn md.(ind_npars) args) x count fit hv.
   rw prefix in same. exact (fstS (same slice) member).
 - have original := sndS parameters fit. split; [exact original|]. split; [|exact projections].
   apply in_ind_sem_v. apply in_ind_sem_v in member.
   have same := slice_family_values S invS below n body at_body bound certificates v
     (firstn md.(ind_npars) args) (skipn md.(ind_npars) args) x count original hv.
   rw prefix in same. exact (sndS (same slice) member).
Qed.
Theorem lawful_operator_locality n body
 (at_body : nth_error md.(ind_bodies) 0 = Some body)
 (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 prefix w args x :
 slice_region md (global_ext_constraints Σ) n prefix w 0 args x ->
 blockΨ (block_base (genv_of rest) kn (if completed then md else arities_decl md)) kn md R w 0 args x ->
 blockΨ (block_base (genv_of rest) kn (if completed then md else arities_decl md)) kn md
   (slice_candidate md (global_ext_constraints Σ) n prefix R) w 0 args x.
Proof.
 intros [valid chosen] step.
 assert (enough : md.(ind_npars) <= #|args|).
 { have copy := step. unfold blockΨ in copy. rw at_body in copy.
   destruct (md.(ind_npars) <=? #|args|) eqn:eq; [now apply Nat.leb_le in eq|destruct (fstS copy)]. }
 refine (transpS (fun selected => blockΨ (block_base (genv_of rest) kn
   (if completed then md else arities_decl md)) kn md
   (slice_candidate md (global_ext_constraints Σ) n selected R) w 0 args x) chosen _).
 refine (fstS (slice_operator_locality _ (slice_candidate_inv _ _ _ _ _ invariant)
   (slice_candidate_below _ _ _ _ _) n body at_body bound certificates w args x (proj2 valid) _) step).
 intros suffix. apply slice_candidate_head; [|exact valid].
 rw length_firstn. symmetry. apply Nat.min_l. rw (onNpars checked) in bound. lia.
Qed.
End Checked.
Section FixedPoint.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro)) (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md).
Let Σ := (mk_global_env univs ((kn,InductiveDecl (arities_decl md))::rest) retro,md.(ind_universes)).
Let source_base := block_base (genv_of rest) kn md.
Let F := blockΨ source_base kn md.
Let Family := block_lfp source_base kn md.
Context (monotone : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S -> vfam_le (F R) (F S))
 (model_small : forall u v j body args,
   consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
   nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit (gAr_source true rest kn md Family) md (subst_instance_valuation u v) args ->
   fib (bbnd md (subst_instance_valuation u v)) (Family (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)))
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Context n body (singleton : md.(ind_bodies) = [body])
 (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors)).
Definition completed_uniform_slice prefix : vfam :=
 I.invariant_family_lfp (I.invariant_region_operator F (slice_region md (global_ext_constraints Σ) n prefix)).
Theorem completed_uniform_slice_exact prefix w j args x :
 completed_uniform_slice prefix w j args x ↔
 slice_region md (global_ext_constraints Σ) n prefix w j args x ∧ Family w j args x.
Proof.
 apply (I.invariant_region_exact F monotone _ (slice_region_inv _ _ _ _)).
 intros R inv below v k parameters value inside step. destruct k as [|k].
 - exact (lawful_operator_locality true univs retro kn md rest wfbase fresh modeled legal checked R inv
     (uniform_source_below_fibre_small univs retro kn md rest md.(ind_universes)
       wfbase fresh modeled legal checked true Family R below model_small)
     hInj hHeads n body ltac:(rw singleton; reflexivity) bound certificates
     prefix v parameters value inside step).
 - unfold F, blockΨ in step. rw singleton in step. destruct k; cbn in step; destruct step.
Qed.
Corollary completed_uniform_slice_at_prefix prefix w args x
 (valid : slice_lawful md (global_ext_constraints Σ) w) (chosen : firstn n args ≡ prefix) :
 completed_uniform_slice prefix w 0 args x ↔ block_lfp source_base kn md w 0 args x.
Proof.
 split; intro member.
 - exact (sndS (fstS (completed_uniform_slice_exact prefix w 0 args x) member)).
 - apply (sndS (completed_uniform_slice_exact prefix w 0 args x)). split; [exists valid; exact chosen|exact member].
Qed.
(** Predicate form consumed by the observed mutual fixed-point construction. *)
Definition completed_uniform_predicate_slice prefix :=
 I.invariant_predicate_operator
   (I.invariant_region_operator F (slice_region md (global_ext_constraints Σ) n prefix)).
Theorem completed_uniform_predicate_slice_mono prefix :
 nested_mono (completed_uniform_predicate_slice prefix).
Proof.
 apply I.invariant_predicate_operator_mono. apply I.invariant_region_mono. exact monotone.
Qed.
Theorem completed_uniform_predicate_slice_exact prefix w args x
 (valid : slice_lawful md (global_ext_constraints Σ) w) (chosen : firstn n args ≡ prefix) :
 block_lfp source_base kn md w 0 args x ↔
 nested_lfp (completed_uniform_predicate_slice prefix) (w,(0,(args,x))).
Proof.
 assert (keeps : forall R, vfam_inv R -> vfam_inv
   (I.invariant_region_operator F (slice_region md (global_ext_constraints Σ) n prefix) R)).
 { apply I.invariant_region_preserves.
   - apply slice_region_inv.
   - intros R inv. exact (blockΨ_inv source_base kn md (block_base_ok _ kn md (genv_of_ok rest)) R inv). }
 have bridge := I.invariant_family_predicate_lfp _ keeps
   (I.invariant_region_mono F monotone _) w 0 args x.
 change (completed_uniform_slice prefix w 0 args x ↔
   nested_lfp (completed_uniform_predicate_slice prefix) (w,(0,(args,x)))) in bridge.
 have same := completed_uniform_slice_at_prefix prefix w args x valid chosen.
 split; intro member; [exact (fstS bridge (sndS same member))|exact (fstS same (sndS bridge member))].
Qed.
Definition uniform_suffix_index (i : I.nested_block_index) : I.nested_block_index :=
 let '(v,(j,(args,x))) := i in (v,(j,(skipn n args,x))).
Definition uniform_restore_index prefix (i : I.nested_block_index) : I.nested_block_index :=
 let '(v,(j,(args,x))) := i in (v,(j,(prefix ++ args,x))).
Definition uniform_index_guard prefix : nested_pred I.nested_block_index :=
 I.flatten_family (slice_region md (global_ext_constraints Σ) n prefix).
Lemma uniform_index_restored prefix i : uniform_index_guard prefix i ->
 uniform_restore_index prefix (uniform_suffix_index i) ≡ i.
Proof.
 destruct i as [v [j [args x]]]. intros [valid chosen].
 unfold uniform_restore_index, uniform_suffix_index. cbn. destruct chosen.
 rw firstn_skipn. reflexivity.
Qed.
Definition completed_uniform_specialization prefix :=
 guarded_retraction_operator uniform_suffix_index (uniform_restore_index prefix)
   (uniform_index_guard prefix) (completed_uniform_predicate_slice prefix).
Theorem completed_uniform_specialization_mono prefix : nested_mono (completed_uniform_specialization prefix).
Proof. apply guarded_retraction_mono. apply completed_uniform_predicate_slice_mono. Qed.
Theorem completed_uniform_specialization_exact prefix w args x
 (valid : slice_lawful md (global_ext_constraints Σ) w) (chosen : firstn n args ≡ prefix) :
 block_lfp source_base kn md w 0 args x ↔
 nested_lfp (completed_uniform_specialization prefix) (w,(0,(skipn n args,x))).
Proof.
 assert (keeps : forall P i, completed_uniform_predicate_slice prefix P i -> uniform_index_guard prefix i).
 { intros P [v [j [ps y]]] step. exact (fstS step). }
 have reindex := guarded_retraction_lfp uniform_suffix_index (uniform_restore_index prefix)
   (uniform_index_guard prefix) (completed_uniform_predicate_slice prefix)
   (completed_uniform_predicate_slice_mono prefix) keeps (uniform_index_restored prefix) (w,(0,(args,x))).
 have sliced := completed_uniform_predicate_slice_exact prefix w args x valid chosen.
 split; intro member.
 - exact (sndS (fstS reindex (fstS sliced member))).
 - apply (sndS sliced), (sndS reindex). split; [exists valid; exact chosen|exact member].
Qed.
End FixedPoint.
End ModelNestedLawfulSlices.
