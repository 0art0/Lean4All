(* Distributed under the terms of the MIT license. *)
(** Staged uniformity preserves actual constructor fitting for arbitrary
    semantic parameters, including parameter lets. No smaller context is typed. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICContextSubst PCUICCaseInstantiation PCUICUnivSubst PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf PCUICComparisonPositivity PCUICInduction PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedStagedUniformity.
Module ModelNestedStagedConstructorLocality (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedStagedUniformity.ModelNestedStagedUniformity Z C.
Import L.
Set Default Goal Selector "!".
(** Semantic actual parameters can be named by local variables. This is an
    assignment construction, not quotation of set values into the syntax. *)
Definition staged_value_variables (pv : list ZFSet) := map tRel (seq 0 #|pv|).
Definition staged_value_assignment (pv : list ZFSet) i := List.nth i pv ∅.
Lemma staged_value_variables_interpretation g v pv :
 map (interp g v (staged_value_assignment pv)) (staged_value_variables pv) = pv.
Proof.
 unfold staged_value_variables, staged_value_assignment. rw map_map.
 change (map (fun i => List.nth i pv ∅) (seq 0 #|pv|) = pv).
 induction pv as [|x pv IH]; cbn; [reflexivity|]. f_equal.
 rw -seq_shift map_map. exact IH.
Qed.
Lemma staged_value_environment_independent g g' v v' pv : forall i,
 subst_env g v (List.rev (staged_value_variables pv)) 0 (staged_value_assignment pv) i =
 subst_env g' v' (List.rev (staged_value_variables pv)) 0 (staged_value_assignment pv) i.
Proof.
 intro i. unfold subst_env. cbn. destruct (i <? 0); [reflexivity|].
 destruct (i - 0 <? #|List.rev (staged_value_variables pv)|); [|reflexivity].
 unfold staged_value_variables. rw -List.map_rev map_nth. reflexivity.
Qed.
Lemma staged_values_smashed_satisfied g v params pv
 (count : #|pv| = context_assumptions params)
 (scoped : tclosed (fun _ => true) 0 (List.rev params))
 (fitted : tsat g v (List.rev params) junk pv) :
 sat_ctx g v (subst_env g v (List.rev (staged_value_variables pv)) 0 (staged_value_assignment pv))
   (smash_context [] params).
Proof.
 pose (E := staged_value_assignment pv).
 have changed := fstS (tclosed_sem g v (fun _ => true) 0 (List.rev params) junk E pv scoped
   (fun i h => match Nat.nlt_0_r i h with end)).
 have fit := fstS changed fitted.
 destruct (smash_tsat g v params) as [smashing].
 have smashed := sndS (smashing E pv) fit.
 rw -(staged_value_variables_interpretation g v pv) in smashed.
 apply nested_assumptions_satisfied; [apply assumption_context_smash_nil|].
 eapply sat_ass_ext; [|exact (tsat_sat_ass g v (smash_context [] params) E _ smashed)].
 intro i. apply sym, nested_residual_substitution_environment; [apply assumption_context_smash_nil|].
 unfold staged_value_variables. rw length_map length_seq smash_context_length. cbn. exact count.
Qed.
Lemma staged_values_formal_prefix g v w params pv n
 (count : #|pv| = context_assumptions params) :
 map (interp g w (subst_env g v (List.rev (staged_value_variables pv)) 0 (staged_value_assignment pv)))
   (firstn n (to_extended_list (smash_context [] params))) ≡ firstn n pv.
Proof.
 rw -firstn_map. apply fequal.
 refine (trans (b:=map (interp g w (subst_env g w (List.rev (staged_value_variables pv)) 0
   (staged_value_assignment pv))) (to_extended_list (smash_context [] params))) _ _).
 - apply map_eqS. generalize (to_extended_list (smash_context [] params)) as terms.
   intro terms. induction terms as [|t terms IH]; constructor; [|exact IH].
   constructor. apply interp_ext. intro i. rw (staged_value_environment_independent g g v w pv i). reflexivity.
 - have actual := nested_actual_parameters_interpreted g w (smash_context [] params)
     (staged_value_variables pv) (staged_value_assignment pv) (assumption_context_smash_nil params).
   assert (lengths : #|staged_value_variables pv| = #|smash_context [] params|).
   { unfold staged_value_variables. rw length_map length_seq smash_context_length. cbn. exact count. }
   have same := actual lengths. rw staged_value_variables_interpretation in same. exact same.
Qed.

Section SourceTyping.
Context {cf : checker_flags} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (valid : wf Σ).
Lemma staged_telescope_body_sorted (Δ : context) : forall Γ s B r,
 typing Σ Γ (it_mkProd_or_LetIn Δ s B) (tSort r) ->
 ∑ r', typing Σ (Γ ,,, Δ) B (tSort r').
Proof.
 induction Δ using ctx_length_rev_ind; intros Γ0 s B r typed.
 - exists r. exact typed.
 - rename Γ into Δ0. rename X into IH.
   rw it_mkProd_or_LetIn_app in typed. rw /app_context -app_assoc.
   destruct d as [na [b|] A sa]; cbn in typed.
   + exact (IH Δ0 ltac:(len; lia) _ _ _ _ (annotated_let_body typed).2).
   + exact (IH Δ0 ltac:(len; lia) _ _ _ _ (inversion_Prod_codom typed)).
Qed.
End SourceTyping.
Lemma staged_checked_constructor_types {cf : checker_flags} {gcc : GuardCheckerCorrect}
 Σ kn md body cd sorts
 (valid : wf (arities_env Σ kn md))
 (checked : on_constructor (lift_typing typing) Σ kn md 0 body body.(ind_indices) cd sorts) :
 ∑ s, typing (arities_env Σ kn md) md.(ind_params)
     (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)) (tSort s) *
   typing (arities_env Σ kn md) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) (tSort s).
Proof.
 destruct (on_ctype checked) as [_ [s [typed _]]]. rw checked.(cstr_eq) in typed.
 destruct (staged_telescope_body_sorted (Σ:=arities_env Σ kn md) md.(ind_params) _ _ _ _ typed) as [r raw].
 rw /app_context app_nil_r in raw. exists r. split; [exact raw|].
 pose proof (nested_expand_lets_typed (Σ:=arities_env Σ kn md) (wfΣ:=valid) md.(ind_params) [] _ _
   ltac:(rw /app_context app_nil_r; exact raw)) as expanded.
 rw /app_context app_nil_r in expanded. exact expanded.
Qed.

Section Constructor.
Context {cf : checker_flags} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (valid : wf Σ)
 (injectivity : DeepTypeCtorInjStatement Σ) (heads : DeclarativeNeutralInjectivity Σ)
 {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (g g' : genv)
 (sound : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ g Γ pb t u A)
 (sound' : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ g' Γ pb t u A)
 (kn : kername) (md : mutual_inductive_body) (body : one_inductive_body) (k : nat) (cd : constructor_body)
 (found : nth_error body.(ind_ctors) k = Some cd)
 (constants : forall c ui v, g.(g_const) c ui v ≡ g'.(g_const) c ui v)
 (outside : genv_agree (fun name => negb (kn == name)) g g')
 (parameters_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params)))
 (source_scoped : wfm (fun _ => true) #|md.(ind_params)|
   (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)))
 (parameters_absent : Forall (fun d => no_ind_occ kn d.(decl_type) /\
   option_default (no_ind_occ kn) d.(decl_body) true) (smash_context [] md.(ind_params))).
Theorem staged_constructor_fits_locality n s
 (certificate : staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0) (abstract_ind_instance md) n
   (firstn n (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd))
 (typed : typing Σ (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) (tSort s))
 v pv indices values (count : #|pv| = context_assumptions md.(ind_params))
 (fitted : tsat g v (ptel md) junk pv) (hv : satisfies v (global_ext_constraints Σ))
 (slice : forall args,
   g.(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (firstn n pv ++ args) ≡
   g'.(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (firstn n pv ++ args)) :
 ctor_fits g v md body pv indices k values ↔ ctor_fits g' v md body pv indices k values.
Proof.
 pose (actual := staged_value_variables pv).
 pose (E := staged_value_assignment pv).
 pose (local := subst_env g v (List.rev actual) 0 E).
 assert (substitution : context_subst md.(ind_params) actual (mk_ctx_subst md.(ind_params) actual)).
 { apply mk_ctx_subst_spec. unfold actual, staged_value_variables. rw length_map length_seq. exact (eq_sym count). }
 have first := uniform_expanded_source_fits g v md body kn k cd actual _ E values indices
   found substitution parameters_scoped source_scoped.
 have last := uniform_expanded_source_fits g' v md body kn k cd actual _ E values indices
   found substitution parameters_scoped source_scoped.
 unfold actual, E in first, last. rw (staged_value_variables_interpretation g v pv) in first.
 rw (staged_value_variables_interpretation g' v pv) in last.
 assert (shape : nested_constructor_telescope (mkInd kn 0) (nested_constructor_source kn md body cd)).
 { unfold nested_constructor_source, expand_lets, expand_lets_k.
   apply nested_constructor_telescope_subst, nested_constructor_telescope_lift,
     nested_constructor_telescope_products. constructor. }
 have hE := staged_values_smashed_satisfied g v md.(ind_params) pv count parameters_scoped fitted.
 have hE' := uniform_context_agree g g' kn constants outside v _ parameters_absent _ hE.
 assert (agrees : forall args,
   g.(g_ind) (mkInd kn 0) (abstract_ind_instance md) v
     (map (interp g v local) (firstn n (to_extended_list (smash_context [] md.(ind_params)))) ++ args) ≡
   g'.(g_ind) (mkInd kn 0) (abstract_ind_instance md) v
     (map (interp g v local) (firstn n (to_extended_list (smash_context [] md.(ind_params)))) ++ args)).
 { intros args. have prefix := staged_values_formal_prefix g v v md.(ind_params) pv n count.
   exact (trans (fequal (fun ps => g.(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (ps ++ args)) prefix)
     (trans (slice args) (sym (fequal (fun ps => g'.(g_ind) (mkInd kn 0) (abstract_ind_instance md) v (ps ++ args)) prefix)))). }
 have same := staged_uniform_observation (gcc:=gcc) (Σ:=Σ) (hNorm:=hNorm) valid injectivity heads g g' sound sound'
   (mkInd kn 0) (abstract_ind_instance md) n constants outside _ _ _ certificate s typed shape
   v local values (pv ++ indices) hv hE hE' agrees.
 split; intro member.
 - apply (fstS last). eapply nested_observation_environment; [|exact (fstS same (sndS first member))].
   intro i. unfold local, actual, E. rw (staged_value_environment_independent g g' v v pv i). reflexivity.
 - apply (fstS first), (sndS same). eapply nested_observation_environment; [|exact (sndS last member)].
   intro i. unfold local, actual, E. rw (staged_value_environment_independent g' g v v pv i). reflexivity.
Qed.
End Constructor.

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
Theorem staged_checked_constructor_fits n body k cd
 (at_body : nth_error md.(ind_bodies) 0 = Some body)
 (at_constructor : nth_error body.(ind_ctors) k = Some cd)
 (bound : n <= context_assumptions md.(ind_params))
 (certificate : staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0) (abstract_ind_instance md) n
   (firstn n (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd))
 v pv indices values (count : #|pv| = context_assumptions md.(ind_params))
 (fitted : tsat (gAr_source completed rest kn md R) v (ptel md) junk pv)
 (hv : satisfies v (global_ext_constraints Σ)) :
 ctor_fits (gAr_source completed rest kn md R) v md body pv indices k values ↔
 ctor_fits (gAr_source completed rest kn md (uniform_candidate n (firstn n pv) R)) v md body pv indices k values.
Proof.
 have valid := (nested_recursive_stage_model univs retro kn md rest wfbase fresh modeled legal checked).1.
 have source_sound := uniform_source_original_staged_sound univs retro kn md rest md.(ind_universes)
   wfbase fresh modeled legal checked completed R invariant small.
 have restricted_sound := uniform_source_candidate_staged_sound univs retro kn md rest md.(ind_universes)
   wfbase fresh modeled legal checked completed R invariant small n (firstn n pv).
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
   (gAr_source completed rest kn md R) (gAr_source completed rest kn md (uniform_candidate n (firstn n pv) R)))
   with (s:=s); try eassumption.
 - exact source_sound.2.
 - exact restricted_sound.2.
 - intros; reflexivity.
 - apply gV_agree.
 - exact (uniform_checked_parameters_absent univs retro kn md rest wfbase fresh checked).
 - intros args. apply uniform_candidate_head.
   rw length_firstn. symmetry. apply Nat.min_l. now rw count.
Qed.
Theorem staged_checked_family_values n body
 (at_body : nth_error md.(ind_bodies) 0 = Some body)
 (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 v pv indices x (count : #|pv| = context_assumptions md.(ind_params))
 (fitted : tsat (gAr_source completed rest kn md R) v (ptel md) junk pv)
 (hv : satisfies v (global_ext_constraints Σ)) :
 is_ctor_val (gAr_source completed rest kn md R) v md body pv indices x ↔
 is_ctor_val (gAr_source completed rest kn md (uniform_candidate n (firstn n pv) R)) v md body pv indices x.
Proof.
 assert (fits : forall k values,
   ctor_fits (gAr_source completed rest kn md R) v md body pv indices k values ↔
   ctor_fits (gAr_source completed rest kn md (uniform_candidate n (firstn n pv) R)) v md body pv indices k values).
 { intros k values. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found.
   - exact (staged_checked_constructor_fits n body k cd at_body found bound
       (All_nth_error _ _ _ _ _ certificates found) v pv indices values count fitted hv).
   - unfold ctor_fits. rw found. split; exact (fun h => h). }
 split; intros [k [values [same present]]]; exists k; exists values; split; [exact same| |exact same|].
 - exact (fstS (fits k values) present).
 - exact (sndS (fits k values) present).
Qed.

(** The completed view uses the exact constructor/branch base of the global
    block operator; its source typing and comparisons are still checked against
    pending arities. The other view preserves the original staged semantics. *)
Theorem staged_checked_operator_locality n body
 (at_body : nth_error md.(ind_bodies) 0 = Some body)
 (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 v args x (hv : satisfies v (global_ext_constraints Σ)) :
 blockΨ (block_base (genv_of rest) kn (if completed then md else arities_decl md)) kn md R v 0 args x ↔
 blockΨ (block_base (genv_of rest) kn (if completed then md else arities_decl md)) kn md
   (uniform_candidate n (firstn n args) R) v 0 args x.
Proof.
 unfold blockΨ. rw at_body.
 destruct (md.(ind_npars) <=? #|args|) eqn:enough;
   [apply Nat.leb_le in enough|split; intros [bad _]; destruct bad].
 assert (count : #|firstn md.(ind_npars) args| = context_assumptions md.(ind_params)).
 { rw length_firstn (Nat.min_l _ _ enough). symmetry. exact (onNpars checked). }
 assert (prefix : firstn n (firstn md.(ind_npars) args) = firstn n args).
 { rw firstn_firstn. f_equal. apply Nat.min_l. rw -(onNpars checked). exact bound. }
 assert (parameters : tsat (gAr_source completed rest kn md R) v (ptel md) junk (firstn md.(ind_npars) args) ↔
   tsat (gAr_source completed rest kn md (uniform_candidate n (firstn n args) R)) v (ptel md) junk (firstn md.(ind_npars) args)).
 { have agreement := uniform_source_checked_parameters univs retro kn md rest wfbase fresh modeled legal checked completed R
     (uniform_candidate n (firstn n args) R) v.
   split; intro fit.
   - exact (tsat_agree _ _ _ _ _ _ _ _ agreement (fun i => eqS_refl _) fit).
   - exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ agreement) (fun i => eqS_refl _) fit). }
 split; intros [size [fit [member projections]]]; split; [exact size| |exact size|].
 - split; [exact (fstS parameters fit)|]. split; [|exact projections].
   apply in_ind_sem_v. apply in_ind_sem_v in member.
   have same := staged_checked_family_values n body at_body bound certificates v
     (firstn md.(ind_npars) args) (skipn md.(ind_npars) args) x count fit hv.
   rw prefix in same. exact (fstS same member).
 - have original := sndS parameters fit. split; [exact original|]. split; [|exact projections].
   apply in_ind_sem_v. apply in_ind_sem_v in member.
   have same := staged_checked_family_values n body at_body bound certificates v
     (firstn md.(ind_npars) args) (skipn md.(ind_npars) args) x count original hv.
   rw prefix in same. exact (sndS same member).
Qed.
End Checked.
Section Bounded.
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
.

Context (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}.

Theorem staged_bounded_operator_locality (L : vfam)
 (below : vfam_le R L)
 (model_small : forall u v j body args,
   consistent_instance_ext Σ md.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
   nth_error md.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit (gAr_source completed rest kn md L) md (subst_instance_valuation u v) args ->
   fib (bbnd md (subst_instance_valuation u v)) (L (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort))) n body
 (at_body : nth_error md.(ind_bodies) 0 = Some body)
 (bound : n <= context_assumptions md.(ind_params))
 (certificates : All (fun cd => staged_uniform_source (cumulSpec0 typing) Σ (mkInd kn 0)
   (abstract_ind_instance md) n (firstn n (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd)) body.(ind_ctors))
 v args x (hv : satisfies v (global_ext_constraints Σ)) :
 blockΨ (block_base (genv_of rest) kn (if completed then md else arities_decl md)) kn md R v 0 args x ↔
 blockΨ (block_base (genv_of rest) kn (if completed then md else arities_decl md)) kn md
   (uniform_candidate n (firstn n args) R) v 0 args x.
Proof.
 exact (staged_checked_operator_locality completed univs retro kn md rest wfbase fresh modeled legal checked
   R invariant
   (uniform_source_below_fibre_small univs retro kn md rest md.(ind_universes) wfbase fresh modeled legal checked
     completed L R below model_small)
   hInj hHeads n body at_body bound certificates v args x hv).
Qed.
End Bounded.
(** Specialize to the exact base used by the global recursive block model. *)
Definition completed_checked_operator_locality := @staged_checked_operator_locality true.
Definition completed_bounded_operator_locality := @staged_bounded_operator_locality true.
End ModelNestedStagedConstructorLocality.
