(* Distributed under the terms of the MIT license. *)
(** Supplying the residual telescope of a generic opening recovers the fully
    instantiated constructor observation. Residual satisfaction is retained. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGuardSpecification PCUICAst PCUICLiftSubst PCUICContextSubst PCUICCaseInstantiation PCUICUnivSubstitutionTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorAbstraction
 NestedUniformInstantiation NestedGenericPositivity.
From MetaRocq.SetModel Require Import ModelNestedComparisonAbstraction ModelNestedGenericObservation.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTransport.
Module ModelNestedComparisonGenericObservation (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedComparisonAbstraction.ModelNestedComparisonAbstraction Z C.
Import L.
Set Default Goal Selector "!".
Section GenericContainer.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ g Γ pb t u A)
 (kn : kername) (md : mutual_inductive_body) (body : one_inductive_body) (marker : inductive)
 (nrec : nat) (instance : Instance.t) (actual targets : list term)
 (declared : lookup_env Σ kn = Some (InductiveDecl md))
 (consistent : consistent_instance_ext Σ md.(ind_universes) instance)
 (fresh : fresh_global marker.(inductive_mind) Σ.1.(declarations))
 (good : genv_ok g)
 (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params)))
 (sources_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   wfm (fun _ => true) #|md.(ind_params)| (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)))
 (absent : All (no_ind_occ marker.(inductive_mind)) actual)
 (count : #|actual| = context_assumptions md.(ind_params))
 (sources : All2 (fun cd target =>
   comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,md.(ind_universes)) (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target ×
   (∑ T, typing (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) T))
   body.(ind_ctors) targets).
Let alias v E := nested_actual_marker_environment g kn md marker nrec instance actual v E.
Theorem nested_comparison_generic_container_observation v E indices x :
 md.(ind_npars) = context_assumptions md.(ind_params) ->
 satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance (smash_context [] md.(ind_params))) ->
 nested_generic_observed_values (alias v E) v E body
   (map (fun target => it_mkProd_or_LetIn (nested_uniform_context instance nrec actual md.(ind_params))
      (subst_instance instance body.(ind_sort)) (nested_uniform_instance instance nrec actual target)) targets)
   (map (interp (alias v E) v E) (skipn nrec actual))
   (skipn nrec (map (interp g v E) actual) ++ indices) x ↔
 (tsat (alias v E) v (List.rev (nested_uniform_context instance nrec actual md.(ind_params))) E
    (map (interp (alias v E) v E) (skipn nrec actual)) ∧
  x ∈ ind_sem g md body instance v (map (interp g v E) actual ++ indices)).
Proof.
 intros parameters hv hE.
 assert (shapes : All (nested_constructor_telescope marker) targets).
 { eapply All2_All_right; [exact sources|]. intros cd target [abstraction typed].
   exact (nested_comparison_abstraction_telescope (cumulSpec0 typing) (Σ.1,md.(ind_universes)) (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target abstraction (nested_constructor_source_telescope kn md body cd)). }
 pose proof (nested_generic_observed_constructors (alias v E) v instance nrec actual md.(ind_params) body.(ind_sort)
   marker body targets E (skipn nrec (map (interp g v E) actual) ++ indices) x count shapes) as supplied.
 pose proof (nested_instantiated_comparison_container wfΣ hInj hHeads g conversion_sound kn md body marker nrec
   instance actual targets declared consistent fresh good params_scoped sources_scoped absent count sources
   v E indices x parameters hv hE) as source.
 split; intro ready.
 - destruct (fstS supplied ready) as [sat observed]. split; [exact sat|exact (sndS source observed)].
 - destruct ready as [sat member]. apply (sndS supplied). split; [exact sat|exact (fstS source member)].
Qed.
Theorem nested_comparison_generic_container_source v E indices x :
 md.(ind_npars) = context_assumptions md.(ind_params) ->
 satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance (smash_context [] md.(ind_params))) ->
 x ∈ ind_sem g md body instance v (map (interp g v E) actual ++ indices) ↔
 nested_generic_observed_values (alias v E) v E body
   (map (fun target => it_mkProd_or_LetIn (nested_uniform_context instance nrec actual md.(ind_params))
      (subst_instance instance body.(ind_sort)) (nested_uniform_instance instance nrec actual target)) targets)
   (map (interp (alias v E) v E) (skipn nrec actual))
   (skipn nrec (map (interp g v E) actual) ++ indices) x.
Proof.
 intros parameters hv hE.
 pose proof (nested_comparison_generic_container_observation v E indices x parameters hv hE) as observed.
 split.
 - intro member. apply (sndS observed). split; [|exact member].
   pose proof (ind_sem_elim g md body instance v (map (interp g v E) actual) indices x
     ltac:(rw length_map count; symmetry; exact parameters) member) as witness.
   destruct witness as [k [values [value fits]]].
   unfold ctor_fits in fits. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|exact (match fits with end)].
   destruct (All2_nth_error_Some k cd sources found) as [target [target_found [abstraction [T typed]]]].
   pose proof (typing_subst_instance_decl Σ (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) T kn (InductiveDecl md) instance wfΣ declared typed consistent) as instantiated.
   unfold alias, nested_actual_marker_environment.
   eapply nested_residual_marker_satisfied; [exact count|exact absent| |exact hE].
   exact (typing_context_fresh_absent marker.(inductive_mind) _ wfΣ fresh (typing_wf_local instantiated)).
 - intro ready. exact (sndS (fstS observed ready)).
Qed.
End GenericContainer.
Section ModeledApplication.
Context {cf : checker_flags} (base : global_env) (φ : universes_decl) (wfbase : wf base)
 (modeled : env_model base) (hInj : DeepTypeCtorInjStatement (base,φ)) (hHeads : DeclarativeNeutralInjectivity (base,φ)) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn (base,φ)}.
Let Σ := (base,φ).
Let g := genv_of base.(declarations).
Theorem nested_modeled_comparison_generic_application kn md body marker nrec instance actual indices targets :
 declared_inductive base (mkInd kn 0) md body -> ind_informative body ->
 consistent_instance_ext Σ md.(ind_universes) instance -> fresh_global marker.(inductive_mind) base.(declarations) ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 (forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   wfm (fun _ => true) #|md.(ind_params)| (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd))) ->
 All (no_ind_occ marker.(inductive_mind)) actual ->
 #|actual| = context_assumptions md.(ind_params) -> md.(ind_npars) = context_assumptions md.(ind_params) ->
 All2 (fun cd target =>
   comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,md.(ind_universes)) (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target ×
   (∑ T, typing (base,md.(ind_universes)) (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) T))
   body.(ind_ctors) targets ->
 forall v E x, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance (smash_context [] md.(ind_params))) ->
 x ∈ interp g v E (tInd (mkInd kn 0) instance (actual ++ indices)) ↔
 nested_generic_observed_values (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E body
   (map (fun target => it_mkProd_or_LetIn (nested_uniform_context instance nrec actual md.(ind_params))
      (subst_instance instance body.(ind_sort)) (nested_uniform_instance instance nrec actual target)) targets)
   (map (interp (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E) (skipn nrec actual))
   (skipn nrec (map (interp g v E) actual) ++ map (interp g v E) indices) x.
Proof.
 intros declared informative consistent fresh params_scope source_scope absent count parameters sources v E x hv hE.
 pose proof (nested_source_parameters_fit g v instance actual md E (map (interp g v E) indices)
   (genv_of_ok _) parameters count params_scope hE) as fit.
 destruct (em_ind base modeled φ (mkInd kn 0) md body instance v
   (map (interp g v E) actual ++ map (interp g v E) indices) declared informative consistent hv fit) as [meaning].
 have found := declared_minductive_to_gen (wfΣ:=wfbase) (proj1 declared).
 pose proof (nested_comparison_generic_container_source (Σ:=Σ) wfbase hInj hHeads g
   (sound_in base φ base modeled wfbase eq_refl).2 kn md body marker nrec instance actual targets
   found consistent fresh (genv_of_ok _) params_scope source_scope absent count sources
   v E (map (interp g v E) indices) x parameters hv hE) as fits.
 cbn [interp]. rw map_app. split.
 - intro member. apply (fstS fits). exact (transpS (fun A => x ∈ A) meaning member).
 - intro observed. exact (transpS (fun A => x ∈ A) (sym meaning) (sndS fits observed)).
Qed.
End ModeledApplication.
End ModelNestedComparisonGenericObservation.
