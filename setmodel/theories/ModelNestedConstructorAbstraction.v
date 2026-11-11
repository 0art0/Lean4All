(* Distributed under the terms of the MIT license. *)
(** Typed fresh-marker abstraction preserves constructor fields and result
    indices, not just the interpreted constructor type. *)
From Stdlib Require Import ssreflect Logic.StrictProp.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
 PCUICLiftSubst PCUICContextSubst PCUICSigmaCalculus PCUICUnivSubstitutionTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorObservation.
Module ModelNestedConstructorAbstraction (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorObservation.ModelNestedConstructorObservation Z C.
Import L.
Set Default Goal Selector "!".
Section Interpretation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 (owner marker : inductive) (u : Instance.t) (nrec : nat)
 (fresh : fresh_global marker.(inductive_mind) Σ.1.(declarations)).
Fixpoint nested_constructor_abstraction_observation parameters Γ source target
 (abstraction : abstract_nested_constructor Σ owner marker u nrec parameters Γ source target)
 {struct abstraction} : forall T, typing Σ Γ source T -> nested_constructor_telescope owner source ->
 ModelSets.Box (forall v E values result, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 nested_constructor_observation g v E source values (map (interp g v E) parameters ++ result) ↔
 nested_constructor_observation (nested_marker_env g marker owner u parameters E) v E target values result).
Proof.
 destruct abstraction as [parameters Γ t absent|parameters Γ args uniform absent|
  parameters Γ ind ui args args' foreign arguments|
  parameters Γ na sA sB A B A' B' domain codomain|
  parameters Γ na sA sB A B b A' b' domain body|
  parameters Γ t reduct abstracted reduces abstraction|
  parameters Γ s s' A A' abstraction|
  parameters Γ T0 s' f f' abstraction]; intros T typed shape.
 - rw (nested_constructor_telescope_occurrence owner t shape) in absent. discriminate.
 - constructor. intros v E values result hv hE.
   pose proof (typing_subject_fresh_absent _ _ _ _ wfΣ fresh typed) as marker_absent.
   cbn in marker_absent. apply andb_prop in marker_absent as [_ all]. apply forallb_All in all.
   pose proof (nested_ind_arguments_typed _ _ _ _ _ typed) as types.
   assert (prefix : map (interp g v E) (firstn nrec args) ≡ map (interp g v E) parameters).
   { exact (nested_uniform_prefix_interpretation (Σ:=Σ) wfΣ hInj hHeads g conversion_sound Γ
       _ _ uniform (All_firstn types) v E hv hE). }
   assert (arguments_same : map (interp g v E) args ≡ map (interp g v E) parameters ++
     map (interp (nested_marker_env g marker owner u parameters E) v E) (skipn nrec args)).
   { transitivity (map (interp g v E) (firstn nrec args) ++ map (interp g v E) (skipn nrec args)).
     - rw -map_app firstn_skipn. reflexivity.
     - apply fequal2; [exact prefix|]. apply nested_marker_arguments, All_skipn, all. }
   cbn [nested_constructor_observation]. split; intros [empty indices]; split; [exact empty| |exact empty|].
   + pose proof (fequal (skipn #|map (interp g v E) parameters|) (trans (sym arguments_same) indices)) as suffix.
     now rw !skipn_all_app in suffix.
   + exact (trans arguments_same (fequal2 (@List.app ZFSet) (eqS_refl _) indices)).
 - clear nested_constructor_abstraction_observation. inversion shape; subst. contradiction.
 - inversion shape; subst.
   assert (codomain_shape : nested_constructor_telescope owner B) by assumption.
   pose proof (unlift_TypUniv (annotated_prod_decl typed)) as typed_domain.
   pose proof (inversion_Prod_codom typed) as typed_codomain.
   destruct (nested_abstraction_interpretation (Σ:=Σ) wfΣ hInj hHeads g conversion_sound owner marker u nrec fresh
     _ _ _ _ domain _ typed_domain) as [same_domain].
   destruct (nested_constructor_abstraction_observation _ _ _ _ codomain _ typed_codomain codomain_shape) as [same_body].
   constructor. intros v E values result hv hE.
   assert (bodies : forall x xs, x ∈ interp g v E A ->
     nested_constructor_observation g v (scons x E) B xs (map (interp g v E) parameters ++ result) ↔
     nested_constructor_observation (nested_marker_env g marker owner u parameters E) v (scons x E) B' xs result).
   { intros x xs hx.
     assert (body_env : sat_ctx g v (scons x E) (vass na sA A :: Γ))
       by (split; [exact hE|split; [exact hx|exact ttS]]).
     pose proof (same_body v (scons x E) xs result hv body_env) as body_same.
     pose proof (nested_marker_lifted_prefix g v parameters 1 E (scons x E) (fun _ => eqS_refl _)) as shifted.
     split; intro ready.
     - apply (nested_observation_interpretation _ _ v
         (fun t local => nested_marker_under_binders_interpretation g marker owner u parameters 1 E (scons x E) v local t (fun _ => eqS_refl _))).
       apply (fstS body_same). exact (transpS (fun p => nested_constructor_observation g v (scons x E) B xs (p ++ result)) (sym shifted) ready).
     - apply (transpS (fun p => nested_constructor_observation g v (scons x E) B xs (p ++ result)) shifted).
       apply (sndS body_same).
       apply (nested_observation_interpretation _ _ v
         (fun t local => sym (nested_marker_under_binders_interpretation g marker owner u parameters 1 E (scons x E) v local t (fun _ => eqS_refl _)))). exact ready. }
   cbn [nested_constructor_observation]. destruct values as [|x xs]; cbn; [split; exact (fun bad => bad)|].
   split; intros [value rest].
   + split; [exact (transpS (fun a => x ∈ a) (same_domain v E hv hE) value)|]. exact (fstS (bodies x xs value) rest).
   + assert (hx : x ∈ interp g v E A) by exact (transpS (fun a => x ∈ a) (sym (same_domain v E hv hE)) value).
     split; [exact hx|exact (sndS (bodies x xs hx) rest)].
 - clear nested_constructor_abstraction_observation. inversion shape.
 - pose proof (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ t reduct reduces T typed) as comparison.
   pose proof (conv_typing wfΣ _  _ _ _ comparison).2 as typed_reduct.
   pose proof (nested_constructor_telescope_reduction Σ Γ owner t reduct reduces shape) as reduced_shape.
   destruct (nested_constructor_abstraction_observation _ _ _ _ abstraction T typed_reduct reduced_shape) as [same].
   constructor. intros v E values result hv hE.
   pose proof (nested_observation_reduction Σ Γ owner t reduct reduces shape g v E values
     (map (interp g v E) parameters ++ result)) as reduction.
   split; intro ready.
   + exact (fstS (same v E values result hv hE) (fstS reduction ready)).
   + exact (sndS reduction (sndS (same v E values result hv hE) ready)).
 - clear nested_constructor_abstraction_observation. inversion shape.
 - clear nested_constructor_abstraction_observation. inversion shape.
Defined.
Theorem nested_constructor_abstraction_instantiated parameters Γ source target
 (abstraction : abstract_nested_constructor Σ owner marker u nrec parameters Γ source target)
 T (typed : typing Σ Γ source T) (shape : nested_constructor_telescope owner source) s :
 All (no_ind_occ marker.(inductive_mind)) s ->
 forall v E values result, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v s 0 E) Γ ->
 nested_constructor_observation g v E (subst s 0 source) values
   (map (interp g v (subst_env g v s 0 E)) parameters ++ result) ↔
 nested_constructor_observation
   (nested_marker_env g marker owner u parameters (subst_env g v s 0 E))
   v E (subst s 0 target) values result.
Proof.
 intros absent v E values result hv scoped.
 destruct (nested_constructor_abstraction_observation parameters Γ source target abstraction T typed shape) as [same].
 pose proof (nested_constructor_abstraction_telescope Σ owner marker u nrec parameters Γ source target abstraction shape) as target_shape.
 pose proof (nested_observation_substitution g v owner source shape s 0 E values
   (map (interp g v (subst_env g v s 0 E)) parameters ++ result)) as source_subst.
 pose proof (nested_observation_substitution (nested_marker_env g marker owner u parameters (subst_env g v s 0 E))
   v marker target target_shape s 0 E values result) as target_subst.
 pose proof (nested_marker_substitution_environment g marker owner u parameters (subst_env g v s 0 E) v s E absent) as environments.
 split; intro ready.
 - apply (sndS target_subst). apply (nested_observation_environment _ _ _ _ _ _ _ environments).
   exact (fstS (same v _ values result hv scoped) (fstS source_subst ready)).
 - apply (sndS source_subst). apply (sndS (same v _ values result hv scoped)).
   apply (nested_observation_environment _ _ _ _ _ _ _ (fun i => sym (environments i))).
   exact (fstS target_subst ready).
Qed.
End Interpretation.
Theorem nested_modeled_constructor_abstraction {cf : checker_flags} (Σ : global_env_ext)
 (wfΣ : wf Σ) (modeled : env_model Σ.1)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 owner marker u nrec parameters Γ source target T :
 fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source target ->
 typing Σ Γ source T -> nested_constructor_telescope owner source ->
 forall v E values result, satisfies v (global_ext_constraints Σ) ->
 sat_ctx (genv_of Σ.1.(declarations)) v E Γ ->
 nested_constructor_observation (genv_of Σ.1.(declarations)) v E source values
   (map (interp (genv_of Σ.1.(declarations)) v E) parameters ++ result) ↔
 nested_constructor_observation
   (nested_marker_env (genv_of Σ.1.(declarations)) marker owner u parameters E) v E target values result.
Proof.
 destruct Σ as [base universes]. cbn in *. intros fresh abstraction typed shape.
 destruct (nested_constructor_abstraction_observation (Σ:=(base,universes)) wfΣ hInj hHeads _
   (sound_in base universes base modeled wfΣ eq_refl).2 owner marker u nrec fresh
   parameters Γ source target abstraction T typed shape) as [same]. exact same.
Qed.
Theorem nested_declared_constructor_observation {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 owner marker nrec (fresh : fresh_global marker.(inductive_mind) Σ.1.(declarations)) name decl u0 formal Γ source target T instance actual :
 lookup_env Σ.1 name = Some decl ->
 consistent_instance_ext Σ (universes_decl_of_decl decl) instance ->
 abstract_nested_constructor Σ owner marker u0 nrec formal Γ source target ->
 typing (Σ.1,universes_decl_of_decl decl) Γ source T ->
 nested_constructor_telescope owner source ->
 All (no_ind_occ marker.(inductive_mind)) actual ->
 forall v E values result, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance Γ) ->
 nested_constructor_observation g v E (nested_constructor_instance instance actual source) values
   (map (interp g v (subst_env g v (List.rev actual) 0 E)) (map (subst_instance instance) formal) ++ result) ↔
 nested_constructor_observation
   (nested_marker_env g marker owner (subst_instance instance u0)
     (map (subst_instance instance) formal) (subst_env g v (List.rev actual) 0 E)) v E
   (nested_constructor_instance instance actual target) values result.
Proof.
 intros found consistent abstraction typed shape absent v E values result hv hE.
 pose proof (typing_subst_instance_decl Σ Γ source T name decl instance wfΣ found typed consistent) as instantiated.
 pose proof (nested_abstraction_instance Σ instance owner marker u0 nrec formal Γ source target abstraction
   (subst_instance instance Γ)) as transported.
 exact (nested_constructor_abstraction_instantiated (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
   owner marker (subst_instance instance u0) nrec fresh _ _ _ _ transported _ instantiated
   (nested_constructor_telescope_instance owner source instance shape)
   (List.rev actual) (All_rev _ _ _ absent) v E values result hv hE).
Qed.
Theorem nested_constructor_abstraction_fits {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 kn md body k cd marker nrec target T :
 assumption_context md.(ind_params) -> nth_error body.(ind_ctors) k = Some cd ->
 fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
   (firstn nrec (to_extended_list md.(ind_params))) md.(ind_params)
   (nested_constructor_source kn md body cd) target ->
 typing Σ md.(ind_params) (nested_constructor_source kn md body cd) T ->
 forall v pv values indices, #|pv| = context_assumptions md.(ind_params) ->
 satisfies v (global_ext_constraints Σ) -> sat_ctx g v (penv g v md pv) md.(ind_params) ->
 ctor_fits g v md body pv indices k values ↔
 nested_constructor_observation
   (nested_marker_env g marker (mkInd kn 0) (abstract_ind_instance md)
     (firstn nrec (to_extended_list md.(ind_params))) (penv g v md pv))
   v (penv g v md pv) target values (skipn nrec pv ++ indices).
Proof.
 intros assumptions found fresh abstraction typed v pv values indices count hv hE.
 destruct (nested_constructor_abstraction_observation (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
   (mkInd kn 0) marker (abstract_ind_instance md) nrec fresh _ _ _ _ abstraction T typed
   (nested_constructor_source_telescope kn md body cd)) as [observed].
 assert (plain : nested_constructor_source kn md body cd =
   it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)).
 { unfold nested_constructor_source. apply expand_lets_assumption_context, assumptions. }
 pose proof (observed v (penv g v md pv) values (skipn nrec pv ++ indices) hv hE) as same.
 rw plain in same.
 assert (prefix : map (interp g v (penv g v md pv)) (firstn nrec (to_extended_list md.(ind_params))) ≡ firstn nrec pv).
 { rw -firstn_map. apply fequal. apply (to_extended_list_sem g v v md.(ind_params) junk pv);
     [exact count|intros; reflexivity]. }
 assert (result : map (interp g v (penv g v md pv)) (firstn nrec (to_extended_list md.(ind_params))) ++
   (skipn nrec pv ++ indices) ≡ pv ++ indices).
 { refine (trans (fequal2 (@List.app ZFSet) prefix (eqS_refl _)) _).
   rw List.app_assoc firstn_skipn. reflexivity. }
 pose proof (nested_observation_source_fits g v md body k cd kn 0 pv values indices found count) as fits.
 split; intro ready.
 - apply (fstS same). apply (transpS (fun result => nested_constructor_observation g v (penv g v md pv)
     (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)) values result) (sym result)).
   exact (sndS fits ready).
 - apply (fstS fits). apply (transpS (fun result => nested_constructor_observation g v (penv g v md pv)
     (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)) values result) result).
   exact (sndS same ready).
Qed.
Definition nested_abstracted_constructor_values g v E body targets result x : SProp :=
 exS nat (fun k => exS (list ZFSet) (fun values => x ≡ ctor_val body k values ∧
   match nth_error targets k with
   | Some target => nested_constructor_observation g v E target values result
   | None => FalseS
   end)).
Section ContainerObservations.
Context {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 kn md body marker nrec targets
 (assumptions : assumption_context md.(ind_params))
 (fresh : fresh_global marker.(inductive_mind) Σ.1.(declarations))
 (sources : All2 (fun cd target =>
   abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list md.(ind_params))) md.(ind_params)
     (nested_constructor_source kn md body cd) target ×
   (∑ T, typing Σ md.(ind_params) (nested_constructor_source kn md body cd) T)) body.(ind_ctors) targets).
Theorem nested_abstraction_constructor_values v pv indices x :
 #|pv| = context_assumptions md.(ind_params) -> satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (penv g v md pv) md.(ind_params) ->
 is_ctor_val g v md body pv indices x ↔
 nested_abstracted_constructor_values
   (nested_marker_env g marker (mkInd kn 0) (abstract_ind_instance md)
     (firstn nrec (to_extended_list md.(ind_params))) (penv g v md pv))
   v (penv g v md pv) body targets (skipn nrec pv ++ indices) x.
Proof.
 intros count hv hE. split.
 - intros [k [values [value fits]]]. pose proof fits as fits_lookup.
   unfold ctor_fits in fits_lookup. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct fits_lookup].
   destruct (All2_nth_error_Some k cd sources found) as [target [target_found [abstraction [T typed]]]].
   exists k. exists values. split; [exact value|]. rw target_found.
   exact (fstS (nested_constructor_abstraction_fits (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
     kn md body k cd marker nrec target T assumptions found fresh abstraction typed v pv values indices count hv hE) fits).
 - intros [k [values [value fits]]]. destruct (nth_error targets k) as [target|] eqn:found; [|destruct fits].
   destruct (All2_nth_error_Some_r k target sources found) as [cd [source_found [abstraction [T typed]]]].
   exists k. exists values. split; [exact value|].
   exact (sndS (nested_constructor_abstraction_fits (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
     kn md body k cd marker nrec target T assumptions source_found fresh abstraction typed v pv values indices count hv hE) fits).
Qed.
Theorem nested_abstraction_container_observation instance v pv indices x :
 md.(ind_npars) = context_assumptions md.(ind_params) -> #|pv| = md.(ind_npars) ->
 satisfies (subst_instance_valuation instance v) (global_ext_constraints Σ) ->
 sat_ctx g (subst_instance_valuation instance v) (penv g (subst_instance_valuation instance v) md pv) md.(ind_params) ->
 x ∈ ind_sem g md body instance v (pv ++ indices) ↔
 nested_abstracted_constructor_values
   (nested_marker_env g marker (mkInd kn 0) (abstract_ind_instance md)
     (firstn nrec (to_extended_list md.(ind_params))) (penv g (subst_instance_valuation instance v) md pv))
   (subst_instance_valuation instance v) (penv g (subst_instance_valuation instance v) md pv)
   body targets (skipn nrec pv ++ indices) x.
Proof.
 intros parameters count hv hE. pose proof (nested_abstraction_constructor_values
   (subst_instance_valuation instance v) pv indices x ltac:(congruence) hv hE) as observed.
 split.
 - intro member. exact (fstS observed (ind_sem_elim g md body instance v pv indices x count member)).
 - intro member. destruct (sndS observed member) as [k [values [value fits]]].
   pose proof (ind_sem_intro g md body k instance v pv indices values count fits) as node.
   unfold ctor_sem in node. rw -count skipn_all_app in node.
   exact (transpS (fun y => y ∈ ind_sem g md body instance v (pv ++ indices)) (sym value) node).
Qed.
End ContainerObservations.
(** The actual-argument bridge also allows source parameter definitions.
    It uses their computed substitution, never treating definitions as supplied
    parameters or encoded constructor fields. *)
Theorem nested_instantiated_abstraction_fits {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 kn md body k cd marker nrec instance actual target T :
 lookup_env Σ kn = Some (InductiveDecl md) -> nth_error body.(ind_ctors) k = Some cd ->
 consistent_instance_ext Σ md.(ind_universes) instance ->
 fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
   (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd) target ->
 typing (Σ.1, md.(ind_universes)) (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) T ->
 genv_ok g -> tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 wfm (fun _ => true) #|md.(ind_params)| (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)) ->
 All (no_ind_occ marker.(inductive_mind)) actual -> #|actual| = context_assumptions md.(ind_params) ->
 forall v E values indices, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance (smash_context [] md.(ind_params))) ->
 ctor_fits g (subst_instance_valuation instance v) md body (map (interp g v E) actual) indices k values ↔
 nested_constructor_observation
   (nested_marker_env g marker (mkInd kn 0) instance
     (map (subst_instance instance) (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))))
     (subst_env g v (List.rev actual) 0 E)) v E
   (nested_constructor_instance instance actual target) values (skipn nrec (map (interp g v E) actual) ++ indices).
Proof.
 intros declared found consistent fresh abstraction typed good params_scoped source_scoped absent count v E values indices hv hE.
 assert (substituted : context_subst (subst_instance instance md.(ind_params)) actual
   (mk_ctx_subst (subst_instance instance md.(ind_params)) actual)).
 { apply mk_ctx_subst_spec. rw context_assumptions_subst_instance. symmetry; exact count. }
 pose proof (nested_observation_instantiated_source g v instance md body kn k cd actual _ E values indices
   good found substituted params_scoped source_scoped) as source.
 pose proof (nested_declared_constructor_observation (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
   (mkInd kn 0) marker nrec fresh kn (InductiveDecl md)
   (abstract_ind_instance md) (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) target T instance actual
   declared consistent abstraction typed (nested_constructor_source_telescope kn md body cd) absent
   v E values (skipn nrec (map (interp g v E) actual) ++ indices) hv hE) as observed.
 pose proof (subst_instance_id_mdecl Σ instance md consistent) as instance_id.
 change (subst_instance instance (abstract_ind_instance md) = instance) in instance_id. rw instance_id in observed.
 assert (result : map (interp g v (subst_env g v (List.rev actual) 0 E))
   (map (subst_instance instance) (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))) ++
   (skipn nrec (map (interp g v E) actual) ++ indices) ≡ map (interp g v E) actual ++ indices).
 { refine (trans (fequal2 (@List.app ZFSet) (nested_actual_uniform_prefix g v instance md.(ind_params) actual E nrec count) (eqS_refl _)) _).
   rw List.app_assoc firstn_skipn. reflexivity. }
 split; intro ready.
 - apply (fstS observed). apply (transpS (fun result => nested_constructor_observation g v E
     (nested_constructor_instance instance actual (nested_constructor_source kn md body cd)) values result) (sym result)).
   exact (sndS source ready).
 - apply (fstS source). apply (transpS (fun result => nested_constructor_observation g v E
     (nested_constructor_instance instance actual (nested_constructor_source kn md body cd)) values result) result).
   exact (sndS observed ready).
Qed.
Section InstantiatedContainer.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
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
   abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target ×
   (∑ T, typing (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) T))
   body.(ind_ctors) targets).
Definition nested_actual_marker_environment v E :=
 nested_marker_env g marker (mkInd kn 0) instance
   (map (subst_instance instance) (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))))
   (subst_env g v (List.rev actual) 0 E).
Theorem nested_instantiated_constructor_values v E indices x :
 satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance (smash_context [] md.(ind_params))) ->
 is_ctor_val g (subst_instance_valuation instance v) md body (map (interp g v E) actual) indices x ↔
 nested_abstracted_constructor_values (nested_actual_marker_environment v E) v E body
   (map (nested_constructor_instance instance actual) targets)
   (skipn nrec (map (interp g v E) actual) ++ indices) x.
Proof.
 intros hv hE. split.
 - intros [k [values [value fits]]]. pose proof fits as fits_lookup.
   unfold ctor_fits in fits_lookup. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct fits_lookup].
   destruct (All2_nth_error_Some k cd sources found) as [target [target_found [abstraction [T typed]]]].
   exists k. exists values. split; [exact value|]. rw nth_error_map target_found. cbn.
   exact (fstS (nested_instantiated_abstraction_fits wfΣ hInj hHeads g conversion_sound
     kn md body k cd marker nrec instance actual target T declared found consistent fresh abstraction typed
     good params_scoped (sources_scoped k cd found) absent count v E values indices hv hE) fits).
 - intros [k [values [value fits]]]. rw nth_error_map in fits.
   destruct (nth_error targets k) as [target|] eqn:found; cbn in fits; [|destruct fits].
   destruct (All2_nth_error_Some_r k target sources found) as [cd [source_found [abstraction [T typed]]]].
   exists k. exists values. split; [exact value|].
   exact (sndS (nested_instantiated_abstraction_fits wfΣ hInj hHeads g conversion_sound
     kn md body k cd marker nrec instance actual target T declared source_found consistent fresh abstraction typed
     good params_scoped (sources_scoped k cd source_found) absent count v E values indices hv hE) fits).
Qed.
Theorem nested_instantiated_container_observation v E indices x :
 md.(ind_npars) = context_assumptions md.(ind_params) ->
 satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance (smash_context [] md.(ind_params))) ->
 x ∈ ind_sem g md body instance v (map (interp g v E) actual ++ indices) ↔
 nested_abstracted_constructor_values (nested_actual_marker_environment v E) v E body
   (map (nested_constructor_instance instance actual) targets)
   (skipn nrec (map (interp g v E) actual) ++ indices) x.
Proof.
 intros parameters hv hE. pose proof (nested_instantiated_constructor_values v E indices x hv hE) as observed.
 assert (parameter_count : #|map (interp g v E) actual| = md.(ind_npars)) by (rw length_map; congruence).
 split.
 - intro member. exact (fstS observed (ind_sem_elim g md body instance v _ indices x parameter_count member)).
 - intro member. destruct (sndS observed member) as [k [values [value fits]]].
   pose proof (ind_sem_intro g md body k instance v _ indices values parameter_count fits) as node.
   unfold ctor_sem in node. rw -parameter_count skipn_all_app in node.
   exact (transpS (fun y => y ∈ ind_sem g md body instance v (map (interp g v E) actual ++ indices)) (sym value) node).
Qed.
End InstantiatedContainer.
End ModelNestedConstructorAbstraction.
