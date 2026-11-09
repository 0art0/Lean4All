(* Distributed under the terms of the MIT license. *)
(** Opening in a recursive arities interpretation.  The existing container is
    realized by the modeled prefix; the new recursive family need not itself
    already satisfy an environment-model equation. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICGuardSpecification PCUICLiftSubst PCUICUnivSubst PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedComparisonGenericObservation NestedUniformInstantiation.
Module ModelNestedComparisonRecursiveOpening (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedComparisonGenericObservation.ModelNestedComparisonGenericObservation Z C.
Import L.
Set Default Goal Selector "!".
Section Realized.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (g : genv) (good : genv_ok g)
 (sound : (forall Γ t T, typing Σ Γ t T -> Pty Σ g Γ t T) ×
   (forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ g Γ pb t u A)).
Theorem nested_comparison_realized_generic_opening Γ P kn md body marker nrec instance actual indices targets :
 declared_inductive Σ (mkInd kn 0) md body -> ind_closed P md body ->
 consistent_instance_ext Σ md.(ind_universes) instance -> fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 (forall v args, satisfies v (global_ext_constraints Σ) ->
   pars_fit g md (subst_instance_valuation instance v) args ->
   g.(g_ind) (mkInd kn 0) instance v args ≡ ind_sem g md body instance v args) ->
 ctx_inst (typing Σ) Γ actual (List.rev (subst_instance instance md.(ind_params))) ->
 All2 (fun cd target =>
   comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,md.(ind_universes)) (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target) body.(ind_ctors) targets ->
 forall v E x, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 x ∈ interp g v E (tInd (mkInd kn 0) instance (actual ++ indices)) ↔
 nested_generic_observed_values (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E body
   (map (fun target => it_mkProd_or_LetIn (nested_uniform_context instance nrec actual md.(ind_params))
      (subst_instance instance body.(ind_sort)) (nested_uniform_instance instance nrec actual target)) targets)
   (map (interp (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E) (skipn nrec actual))
   (skipn nrec (map (interp g v E) actual) ++ map (interp g v E) indices) x.
Proof.
 intros declared metadata consistent fresh realized arguments abstractions v E x hv hE.
 assert (count : #|actual| = context_assumptions md.(ind_params)).
 { pose proof (ctx_inst_length arguments) as lengths.
   now rw context_assumptions_rev context_assumptions_subst_instance in lengths. }
 assert (absent : All (no_ind_occ marker.(inductive_mind)) actual).
 { eapply All_impl; [exact (nested_ctx_arguments_typed (Σ:=Σ) Γ _ _ arguments)|].
   intros t [T typed]. exact (typing_subject_fresh_absent (Σ:=Σ) _ _ _ _ wfΣ fresh typed). }
 assert (parameter_sat : sat_ctx g v (subst_env g v (List.rev actual) 0 E)
   (subst_instance instance (smash_context [] md.(ind_params)))).
 { rw subst_instance_smash. exact (nested_typed_smashed_assignment Σ g sound.1 Γ _ actual arguments v E hv hE). }
 destruct (nested_modeled_source_scope P kn md body metadata) as [params_scope source_scope].
 pose proof (nested_declared_body_sources_typed (Σ:=Σ) (wfΣ:=wfΣ) kn md body declared) as typed.
 pose proof (All2_All_mix_left typed abstractions) as mixed.
 assert (sources : All2 (fun cd target =>
   comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,md.(ind_universes)) (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target ×
   (∑ T, typing (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) T))
   body.(ind_ctors) targets).
 { eapply All2_impl; [exact mixed|]. intros cd target [source_type abstracted]. split; assumption. }
 have found := declared_minductive_to_gen (wfΣ:=wfΣ) (proj1 declared).
 pose proof (nested_comparison_generic_container_source (Σ:=Σ) wfΣ hInj hHeads g sound.2
   kn md body marker nrec instance actual targets found consistent fresh good params_scope source_scope
   absent count sources v E (map (interp g v E) indices) x (ic_npars _ _ _ metadata) hv parameter_sat) as observed.
 pose proof (nested_source_parameters_fit g v instance actual md E (map (interp g v E) indices)
   good (ic_npars _ _ _ metadata) count params_scope parameter_sat) as fit.
 pose proof (realized v _ hv fit) as meaning.
 cbn [interp]. rw map_app. split.
 - intro member. exact (fstS observed (transpS (fun A => x ∈ A) meaning member)).
 - intro member. exact (transpS (fun A => x ∈ A) (sym meaning) (sndS observed member)).
Qed.
End Realized.
Section RecursiveArity.
Context {cf : checker_flags} univs retro new_name (new_block : mutual_inductive_body) rest (φ : universes_decl)
 (wfbase : wf (mk_global_env univs rest retro))
 (fresh_new : fresh_global new_name rest)
 (modeled : env_model (mk_global_env univs rest retro)).
Let base := mk_global_env univs rest retro.
Let staged := mk_global_env univs ((new_name,InductiveDecl (arities_decl new_block)) :: rest) retro.
Let Σ := (staged,φ).

Context (X : vfam).
Let g := gAr rest new_name new_block X.


Context (wfstage : wf staged) (modeled_stage : env_model staged)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (invariant : vfam_inv X)
 (small : forall u v j body args,
   consistent_instance_ext Σ new_block.(ind_universes) u ->
   satisfies v (global_ext_constraints Σ) ->
   nth_error new_block.(ind_bodies) j = Some body -> Sort.is_propositional body.(ind_sort) = false ->
   pars_fit g new_block (subst_instance_valuation u v) args ->
   fib (bbnd new_block (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
     𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort))).


Theorem nested_comparison_recursive_generic_opening Γ kn md body marker nrec instance actual indices targets :
 declared_inductive base (mkInd kn 0) md body -> ind_informative body ->
 consistent_instance_ext Σ md.(ind_universes) instance -> fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 ctx_inst (typing Σ) Γ actual (List.rev (subst_instance instance md.(ind_params))) ->
 All2 (fun cd target =>
   comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,md.(ind_universes)) (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target) body.(ind_ctors) targets ->
 forall v E x, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 x ∈ interp g v E (tInd (mkInd kn 0) instance (actual ++ indices)) ↔
 nested_generic_observed_values (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E body
   (map (fun target => it_mkProd_or_LetIn (nested_uniform_context instance nrec actual md.(ind_params))
      (subst_instance instance body.(ind_sort)) (nested_uniform_instance instance nrec actual target)) targets)
   (map (interp (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E) (skipn nrec actual))
   (skipn nrec (map (interp g v E) actual) ++ map (interp g v E) indices) x.
Proof.
 intros declared informative consistent fresh arguments abstractions v E x hv hE.
 assert (in_stage : declared_inductive staged (mkInd kn 0) md body).
 { destruct declared as [present lookup]. split; [right; exact present|exact lookup]. }
 exact (nested_comparison_realized_generic_opening (Σ:=Σ) wfstage hInj hHeads g
   (nested_recursive_arity_good new_name new_block rest X invariant)
   (nested_recursive_arity_sound univs retro new_name new_block rest φ wfbase fresh_new modeled
     X modeled_stage invariant small) Γ (declared_name base)
   kn md body marker nrec instance actual indices targets in_stage
   (em_closed _ modeled _ _ _ declared) consistent fresh
   (nested_recursive_container_realized univs retro new_name new_block rest φ fresh_new modeled X
     kn md body instance declared informative consistent)
   arguments abstractions v E x hv hE).
Qed.
Theorem nested_comparison_recursive_application_opening Γ kn md body marker nrec instance args targets T :
 let actual := firstn (context_assumptions md.(ind_params)) args in
 let indices := skipn (context_assumptions md.(ind_params)) args in
 declared_inductive base (mkInd kn 0) md body -> ind_informative body ->
 fresh_global marker.(inductive_mind) staged.(declarations) ->
 typing Σ Γ (tInd (mkInd kn 0) instance args) T ->
 All2 (fun cd target =>
   comparison_abstract_nested_constructor (cumulSpec0 typing) (Σ.1,md.(ind_universes)) (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target)
   body.(ind_ctors) targets ->
 forall v E x, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v E Γ ->
 x ∈ interp g v E (tInd (mkInd kn 0) instance args) ↔
 nested_generic_observed_values (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E body
   (map (fun target => it_mkProd_or_LetIn (nested_uniform_context instance nrec actual md.(ind_params))
      (subst_instance instance body.(ind_sort)) (nested_uniform_instance instance nrec actual target)) targets)
   (map (interp (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E) (skipn nrec actual))
   (skipn nrec (map (interp g v E) actual) ++ map (interp g v E) indices) x.
Proof.
 intros actual indices declared informative fresh typed abstractions v E x hv hE.
 assert (in_stage : declared_inductive staged (mkInd kn 0) md body).
 { destruct declared as [present lookup]. split; [right; exact present|exact lookup]. }
 destruct (nested_application_parameters staged φ wfstage Γ kn md body instance args T in_stage typed)
   as [consistent parameters].
 pose proof (nested_comparison_recursive_generic_opening Γ kn md body marker nrec instance
   (firstn (context_assumptions md.(ind_params)) args)
   (skipn (context_assumptions md.(ind_params)) args) targets
   declared informative consistent fresh parameters abstractions v E x hv hE) as ready.
 now rw firstn_skipn in ready.
Qed.
End RecursiveArity.
(** Shape observation needs no user-supplied candidate, completed stage model,
    invariance proof, or fibre bound: all are derived from the checked source. *)
Section CheckedUnitOpening.
Context {cf : checker_flags} univs retro new_name (new_block : mutual_inductive_body) rest (φ : universes_decl)
 (wfbase : wf (mk_global_env univs rest retro))
 (fresh_new : fresh_global new_name rest)
 (modeled : env_model (mk_global_env univs rest retro))
 (legal : on_udecl univs new_block.(ind_universes))
 (checked : on_inductive (lift_typing typing)
   (mk_global_env univs rest retro,new_block.(ind_universes)) new_name new_block).
Let stage := mk_global_env univs ((new_name,InductiveDecl (arities_decl new_block))::rest) retro.
Context (hInj : DeepTypeCtorInjStatement (stage,φ)) (hHeads : DeclarativeNeutralInjectivity (stage,φ)) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn (stage,φ)}.
Let stage_data := nested_checked_arity_stage univs retro new_name new_block rest
 wfbase fresh_new modeled legal checked.
Definition nested_checked_unit_application_opening :=
 nested_comparison_recursive_application_opening univs retro new_name new_block rest φ
   wfbase fresh_new modeled nested_unit_family stage_data.1 stage_data.2 hInj hHeads
   nested_unit_family_invariant
   (fun u v j body args _ _ _ _ _ =>
     nested_unit_fibre_small (bbnd new_block (subst_instance_valuation u v))
       (subst_instance_valuation u v) j args (lvl (subst_instance_valuation u v) body.(ind_sort))).
End CheckedUnitOpening.
End ModelNestedComparisonRecursiveOpening.
