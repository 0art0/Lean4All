(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.micromega.Lia MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity.
Require MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.SetModel.Core.SetLogic.
Require MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Mutual.SupportedSpec.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedStagedUniformity MetaRocq.SetModel.Nested.NestedFixedPoint.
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
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedStagedUniformity ModelNestedStagedConstructorLocality ModelNestedInvariantFixedPoint ModelRelBlock NestedFixedPoint.
Require MetaRocq.SetModel.Mutual.Instance.PositivityInst.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedGuardedObservation.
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
 (certificate : staged_uniform_source (convSpec0 typing) Σ (mkInd kn 0) (abstract_ind_instance md) n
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
 (certificates : All (fun cd => staged_uniform_source (convSpec0 typing) Σ (mkInd kn 0)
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
 (certificates : All (fun cd => staged_uniform_source (convSpec0 typing) Σ (mkInd kn 0)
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
 (certificates : All (fun cd => staged_uniform_source (convSpec0 typing) Σ (mkInd kn 0)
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
 (bounded : ctor_mono source_base kn md)
 (model_small : forall u v j body args,
   consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
   nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit (gAr_source true rest kn md Family) md (subst_instance_valuation u v) args ->
   fib (bbnd md (subst_instance_valuation u v)) (Family (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)))
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Context n body (singleton : md.(ind_bodies) = [body])
 (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (convSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors)).
Definition completed_uniform_slice prefix : vfam :=
 I.invariant_family_lfp (I.invariant_region_operator F (slice_region md (global_ext_constraints Σ) n prefix)).
(** Run 246: with the bound, the block's fixed point (over the families below
    which the constructors grow, design note R245) is the unbounded one. *)
Lemma completed_family_unbounded w j args x :
 Family w j args x ↔ I.invariant_family_lfp F w j args x.
Proof.
 split.
 - intros member R inv closed.
   exact (block_lfp_least_mono source_base kn md bounded monotone R inv closed w j args x member).
 - intros member. split; [exact (lfp_wit_intro _ _ _ w (fun _ => True) I (ctor_mono_on_true _ _ _ bounded))|].
   intros G hG hw R inv closed _.
   pose (R2 := fun v k a y => G v -> R v k a y).
   assert (inv2 : vfam_inv R2).
   { intros v v' same k a y h hv'.
     exact (inv v v' same k a y (h (proj1 hG v' v (vagree_sym' _ _ same) hv'))). }
   refine (member R2 inv2 _ hw).
   intros v i a y step hv. apply (closed v i a y hv).
   refine (blockΨ_eq_at _ _ _ R2 R v i a y (gV_eq_at _ _ _ G R2 R v hG hv _ _) step).
   + intros v0 gv j0 a0 x0 z. exact (z gv).
   + intros v0 gv j0 a0 x0 z _. exact z.
Qed.
Theorem completed_uniform_slice_exact prefix w j args x :
 completed_uniform_slice prefix w j args x ↔
 slice_region md (global_ext_constraints Σ) n prefix w j args x ∧ Family w j args x.
Proof.
 assert (region_exact : completed_uniform_slice prefix w j args x ↔
   slice_region md (global_ext_constraints Σ) n prefix w j args x ∧ I.invariant_family_lfp F w j args x).
 { apply (I.invariant_region_exact F monotone _ (slice_region_inv _ _ _ _)).
   intros R inv below v k parameters value inside step. destruct k as [|k].
   - exact (lawful_operator_locality true univs retro kn md rest wfbase fresh modeled legal checked R inv
       (uniform_source_below_fibre_small univs retro kn md rest md.(ind_universes)
         wfbase fresh modeled legal checked true Family R
         (fun v' k' ps y h => sndS (completed_family_unbounded v' k' ps y) (below v' k' ps y h)) model_small)
       hInj hHeads n body ltac:(rw singleton; reflexivity) bound certificates
       prefix v parameters value inside step).
   - unfold F, blockΨ in step. rw singleton in step. destruct k; cbn in step; destruct step. }
 split; intro member.
 - destruct (fstS region_exact member) as [inside fixed].
   split; [exact inside|exact (sndS (completed_family_unbounded w j args x) fixed)].
 - apply (sndS region_exact). destruct member as [inside fixed].
   split; [exact inside|exact (fstS (completed_family_unbounded w j args x) fixed)].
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

Module ModelNestedSupportedSlices.
(** Discharge the semantic premises of uniform specialization for the existing
    supported singleton containers. Staged uniformity certificates remain source
    evidence; monotonicity and universe bounds are derived, not supplied anew.
    This does not construct the simultaneous signature for a new nested block. *)
Import Stdlib.ssr.ssreflect Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Import MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Mutual.SupportedSpec MetaRocq.SetModel.Nested.Pipeline.ModelNestedStagedUniformity MetaRocq.SetModel.Nested.NestedFixedPoint.

Lemma variant_telescope_nonrecursive kn T :
 Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true) T ->
 rec_args_ok kn [] T.
Proof.
 induction 1 as [|[na b A s] T [absent body] tail IH]; [reflexivity|].
 cbn in *. destruct b; cbn; [exact IH|]. rw absent. exact IH.
Qed.
Lemma supported_informative_singleton kn md body : md.(ind_bodies) = [body] ->
 supported_decl kn md -> Sort.is_propositional body.(ind_sort) = false -> rel_block kn md.
Proof.
 intros single [variant|[propositions|recursive]] informative; [| |exact recursive].
 - unfold variant_decl in variant. rw single in variant. inversion variant as [|? ? fields rest]; subst.
   unfold rel_block. rw single. constructor; [|constructor]. split; [exact informative|].
   eapply Forall_impl; [exact fields|]. intros cd [arguments indices]. split.
   + eapply Forall_impl; [exact arguments|]. intros d [_ body_free]. exact body_free.
   + apply variant_telescope_nonrecursive. apply Forall_rev. exact arguments.
 - unfold prop_block in propositions. rw single in propositions. inversion propositions as [|? ? [sort fields] rest]; subst.
   rw informative in sort. discriminate.
Qed.

Module ModelNestedSupportedSlices (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedLawfulSlices.ModelNestedLawfulSlices Z C.
Import L.
Set Default Goal Selector "!".
Section Checked.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro)) (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md)
 (supported : supported_decl kn md) (plain : plain_positivity kn md).
Let Σ := (mk_global_env univs ((kn,InductiveDecl (arities_decl md))::rest) retro,md.(ind_universes)).
Let base := block_base (genv_of rest) kn md.
Let Family := block_lfp base kn md.
Lemma supported_container_monotone R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
 vfam_le (blockΨ base kn md R) (blockΨ base kn md S).
Proof.
 intros _ _ below. refine (blockΨ_mono_all base kn md (eq_sym (onNpars checked)) _ R S _ below).
 - intros X Y w. exact (uniform_source_checked_parameters univs retro kn md rest
     wfbase fresh modeled legal checked true X Y w).
 - exact (ctor_fits_vmono base kn md (eq_sym (onNpars checked)) (ro_hpos univs retro kn md rest checked plain)).
Qed.
Lemma supported_container_bounded : ctor_mono base kn md.
Proof. exact (ctor_mono_of_postel base kn md (eq_sym (onNpars checked)) (ro_hpos univs retro kn md rest checked plain)). Qed.
Lemma supported_container_fit w args :
 pars_fit (gAr_source true rest kn md Family) md w args -> pars_fit (gAr rest kn md Family) md w args.
Proof.
 intros [enough fitted]. split; [exact enough|].
 refine (tsat_agree _ _ _ _ _ _ _ _ _ (fun _ => eqS_refl _) fitted).
 apply (tagree_tclosed (declared_name (mk_global_env univs rest retro)) _ _ w 0).
 - exact (genv_agree_trans _ _ _ _
     (genv_agree_sym _ _ _ (gV_agree_rest' univs retro kn md md rest Family fresh))
     (gV_agree_rest' univs retro kn md (arities_decl md) rest Family fresh)).
 - exact (bo_params _ _ _ (block_ok_arities univs retro kn md rest wfbase modeled legal checked)).
Qed.
Lemma supported_container_small body (single : md.(ind_bodies) = [body]) u v j selected args :
 consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
 nth_error md.(ind_bodies) j = Some selected -> Sort.is_propositional selected.(ind_sort) = false ->
 pars_fit (gAr_source true rest kn md Family) md (subst_instance_valuation u v) args ->
 fib (bbnd md (subst_instance_valuation u v)) (Family (subst_instance_valuation u v)) j args ∈
  𝕍 (lvl (subst_instance_valuation u v) selected.(ind_sort)).
Proof.
 intros instance valid found informative fitted.
 assert (same : selected = body).
 { rw single in found. destruct j as [|j]; [cbn in found; now inversion found|].
   destruct j; cbn in found; discriminate. }
 subst selected.
 have relevant := supported_informative_singleton kn md body single supported informative.
 destruct (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked) as [stage_wf stage_model].
 exact (ro_hX univs retro kn md rest wfbase fresh modeled legal checked relevant stage_model plain
   u v j body args instance valid found informative (supported_container_fit _ _ fitted)).
Qed.
Context n body (single : md.(ind_bodies) = [body]) (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (convSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Theorem supported_uniform_specialization_exact prefix w args x
 (valid : slice_lawful md (global_ext_constraints Σ) w) (chosen : firstn n args ≡ prefix) :
 Family w 0 args x ↔
 nested_lfp (completed_uniform_specialization univs retro kn md rest n prefix)
   (w,(0,(skipn n args,x))).
Proof.
 exact (completed_uniform_specialization_exact univs retro kn md rest wfbase fresh modeled legal checked
   supported_container_monotone supported_container_bounded (supported_container_small body single) hInj hHeads n body single bound certificates
   prefix w args x valid chosen).
Qed.
End Checked.
End ModelNestedSupportedSlices.
End ModelNestedSupportedSlices.

Module ModelNestedNonrecursiveFixedPoint.
(** Identify the direct nonrecursive branch of the actual global model with
    its block fixed point. No recursive-family bound or monotonicity premise
    is needed when original constructor metadata contains no recursive head. *)
Import Stdlib.ssr.ssreflect.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.Conversion.PCUICNormalInjectivity.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Mutual.SupportedSpec MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.Pipeline.ModelNestedStagedUniformity ModelNestedLawfulSlices.ModelNestedSupportedSlices.
Module ModelNestedNonrecursiveFixedPoint (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSupportedSlices.ModelNestedSupportedSlices Z C.
Import L.
Set Default Goal Selector "!".
Section Checked.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro)) (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md)
 (nonrecursive : block_noocc kn md = true).
Let base := block_base (genv_of rest) kn md.
Let empty : vfam := fun _ _ _ _ => FalseS.
Lemma nonrecursive_outside R : genv_agree (fun c => negb (kn == c)) (gV base kn md R) (genv_of rest).
Proof.
 have different : forall c, negb (kn == c) -> (c == kn) = false.
 { intros c absent. destruct (eqb_spec c kn) as [same|]; [subst; rw eqb_refl in absent; discriminate|reflexivity]. }
 split; [|split; [|split]]; cbn; intros; try reflexivity.
 - now rw (different _ H).
 - unfold ctor_of. now rw (different _ H).
 - unfold branch_of. now rw (different _ H).
Qed.
Lemma nonrecursive_source_agreement R w j body : nth_error md.(ind_bodies) j = Some body ->
 ind_agree (gV base kn md R) w (genv_of rest) w md body.
Proof.
 intro found. apply (ind_agree_noocc (declared_name (mk_global_env univs rest retro)) _ _ w kn).
 - exact (gV_agree_rest univs retro kn md rest R fresh).
 - exact (bo_params _ _ _ (block_ok_arities univs retro kn md rest wfbase modeled legal checked)).
 - intros; reflexivity.
 - apply nonrecursive_outside.
 - exact (block_noocc_ctors _ _ _ _ nonrecursive found).
Qed.
Definition nonrecursive_values : vfam := fun w j args x =>
 match nth_error md.(ind_bodies) j with
 | Some body => pars_fit (genv_of rest) md w args ∧
     x ∈ ind_sem_v (genv_of rest) md body w args ∧ projs_ok body x
 | None => FalseS
 end.
Lemma nonrecursive_step R w j args x :
 blockΨ base kn md R w j args x ↔ nonrecursive_values w j args x.
Proof.
 unfold blockΨ, nonrecursive_values. destruct (nth_error md.(ind_bodies) j) as [body|] eqn:found;
 [|split; intro bad; exact bad].
 have agreement := nonrecursive_source_agreement R w j body found.
 split.
 - intros [enough [params [member projections]]]. split; [split; [exact enough|]|split; [|exact projections]].
   + exact (tsat_agree _ _ _ _ _ _ _ _ (fstS agreement) (fun _ => eqS_refl _) params).
   + apply (sndS (in_ind_sem_v _ _ _ _ _ _)).
     apply (is_ctor_val_agree _ _ _ _ _ _ _ _ _ agreement).
     exact (fstS (in_ind_sem_v _ _ _ _ _ _) member).
 - intros [[enough params] [member projections]]. split; [exact enough|]. split; [|split; [|exact projections]].
   + exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS agreement)) (fun _ => eqS_refl _) params).
   + apply (sndS (in_ind_sem_v _ _ _ _ _ _)).
     apply (is_ctor_val_agree _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ agreement)).
     exact (fstS (in_ind_sem_v _ _ _ _ _ _) member).
Qed.
Lemma nonrecursive_values_invariant : vfam_inv nonrecursive_values.
Proof.
 assert (zero_invariant : vfam_inv empty). { intros w w' same j args x bad; exact bad. }
 pose proof (blockΨ_inv base kn md (block_base_ok _ _ _ (genv_of_ok rest)) empty zero_invariant) as step_invariant.
 intros w w' same j args x member. apply (fstS (nonrecursive_step empty w' j args x)).
 apply (step_invariant w w' same j args x). exact (sndS (nonrecursive_step empty w j args x) member).
Qed.
(** Run 246: the constructors of a nonrecursive block do not see the family. *)
Lemma nonrecursive_ctor_mono_all : ctor_mono_all base kn md.
Proof.
 intros R R' w j body pv iv k bs _ found _ _ fits.
 apply (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ (nonrecursive_source_agreement R' w j body found))).
 exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ (nonrecursive_source_agreement R w j body found) fits).
Qed.
Theorem nonrecursive_block_fixed_point w j args x :
 block_lfp base kn md w j args x ↔ nonrecursive_values w j args x.
Proof.
 split.
 - intro member. apply (sndS member (fun _ => True) gclosed_true I nonrecursive_values nonrecursive_values_invariant).
   + intros v i actual value _ step. exact (fstS (nonrecursive_step nonrecursive_values v i actual value) step).
   + exact (ctor_mono_below_on_true _ _ _ _ (ctor_mono_below_of_all base kn md _ nonrecursive_ctor_mono_all)).
 - intros member. split;
     [exact (lfp_wit_intro _ _ _ w (fun _ => True) I (ctor_mono_on_true _ _ _ (ctor_mono_of_all _ _ _ nonrecursive_ctor_mono_all)))|].
   intros G hG hw R invariant closed _. apply (closed w j args x hw).
   exact (sndS (nonrecursive_step R w j args x) member).
Qed.
Theorem nonrecursive_global_fixed_point ind u v args x : ind.(inductive_mind) = kn ->
 x ∈ ind_of (genv_of rest) kn md ind u v args ↔
 block_lfp base kn md (subst_instance_valuation u v) ind.(inductive_ind) args x.
Proof.
 intro owner. unfold ind_of. rw owner eqb_refl nonrecursive.
 destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:found.
 - split.
   + intro member. apply ZFincomp in member. destruct member as [value [params projections]].
     apply (sndS (nonrecursive_block_fixed_point _ _ _ _)).
     unfold nonrecursive_values. rw found. split; [exact params|]. now split.
   + intro member. apply (fstS (nonrecursive_block_fixed_point _ _ _ _)) in member.
     unfold nonrecursive_values in member. rw found in member. destruct member as [params [value projections]].
     apply ZFincomp. split; [exact value|]. now split.
 - split.
   + intro impossible. destruct (ZFinempty _ impossible).
   + intro member. apply (fstS (nonrecursive_block_fixed_point _ _ _ _)) in member.
     unfold nonrecursive_values in member. rw found in member. destruct member.
Qed.
End Checked.
(** The recursive branch retains the global model's explicit value-universe
    guard. Specialization must not silently discard it. *)
Definition global_specialization_guard kn md w x : SProp :=
 if block_noocc kn md then TrueS else x ∈ bbnd md w 0.
Section Lookup.
Context {cf : checker_flags} univs retro kn (md : mutual_inductive_body) rest
 (wfbase : wf (mk_global_env univs rest retro)) (fresh : fresh_global kn rest)
 (modeled : env_model (mk_global_env univs rest retro)) (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (mk_global_env univs rest retro,md.(ind_universes)) kn md)
 (supported : supported_decl kn md) (plain : plain_positivity kn md).
Let Σ := (mk_global_env univs ((kn,InductiveDecl (arities_decl md))::rest) retro,md.(ind_universes)).
Context n body (single : md.(ind_bodies) = [body]) (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (convSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.
Theorem supported_global_specialization_exact prefix u v args x
 (valid : slice_lawful md (global_ext_constraints Σ) (subst_instance_valuation u v))
 (chosen : firstn n args ≡ prefix) :
 x ∈ ind_of (genv_of rest) kn md (mkInd kn 0) u v args ↔
 global_specialization_guard kn md (subst_instance_valuation u v) x ∧
 nested_lfp (completed_uniform_specialization univs retro kn md rest n prefix)
   (subst_instance_valuation u v,(0,(skipn n args,x))).
Proof.
 pose proof (supported_uniform_specialization_exact univs retro kn md rest wfbase fresh modeled legal checked
   supported plain n body single bound certificates hInj hHeads prefix (subst_instance_valuation u v) args x valid chosen) as specialization.
 unfold global_specialization_guard. destruct (block_noocc kn md) eqn:which.
 - pose proof (nonrecursive_global_fixed_point univs retro kn md rest wfbase fresh modeled legal checked which
     (mkInd kn 0) u v args x eq_refl) as direct.
   split.
   + intro member. split; [exact ttS|exact (fstS specialization (fstS direct member))].
   + intros [_ member]. exact (sndS direct (sndS specialization member)).
 - unfold ind_of. cbn. rw eqb_refl which. unfold fib.
   split.
   + intro member. apply ZFincomp in member. destruct member as [small actual].
     split; [exact small|exact (fstS specialization actual)].
   + intros [small specialized]. apply ZFincomp. split; [exact small|exact (sndS specialization specialized)].
Qed.
End Lookup.
End ModelNestedNonrecursiveFixedPoint.
End ModelNestedNonrecursiveFixedPoint.
