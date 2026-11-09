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
Module ModelNestedGenericObservation (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorAbstraction.ModelNestedConstructorAbstraction Z C.
Import L.
Set Default Goal Selector "!".
Lemma nested_observation_prefix g v T s t E prefix values result :
 #|prefix| = context_assumptions T ->
 nested_constructor_observation g v E (it_mkProd_or_LetIn (List.rev T) s t) (prefix ++ values) result ↔
 (tsat g v T E prefix ∧ nested_constructor_observation g v (tenv g v T E prefix) t values result).
Proof.
 induction T as [|[na [b|] A sA] T IH] in E,prefix |- *; intro count;
   cbn [List.rev]; try rw it_mkProd_or_LetIn_app;
   cbn [it_mkProd_or_LetIn mkProd_or_LetIn nested_constructor_observation tsat tenv].
 - destruct prefix; [|cbn in count; discriminate]. cbn. split; [intro ready; split; [exact ttS|exact ready]|intros [_ ready]; exact ready].
 - exact (IH _ _ count).
 - destruct prefix as [|x xs]; [cbn in count; discriminate|]. cbn.
   pose proof (IH (scons x E) xs ltac:(cbn in count; lia)) as tail.
   split.
   + intros [value rest]. destruct (fstS tail rest) as [sat observed]. split; [split; assumption|exact observed].
   + intros [[value sat] observed]. split; [exact value|apply (sndS tail); split; assumption].
Qed.
Lemma nested_sat_ctx_ass g v Γ E : sat_ctx g v E Γ -> sat_ass g v E Γ.
Proof.
 induction Γ as [|[na [b|] A s] Γ IH] in E |- *; cbn; [exact (fun _ => ttS)| |];
 intros [tail [value definition]]; split; try (apply IH; exact tail); assumption.
Qed.
Lemma nested_sat_ass_telescope g v Γ E values :
 sat_ass g v (tenv g v (List.rev Γ) E values) Γ -> tsat g v (List.rev Γ) E values.
Proof.
 induction Γ as [|[na [b|] A s] Γ IH] in E,values |- *; cbn [List.rev]; [exact (fun _ => ttS)| |];
 intro ready; pose proof (sat_ass_ext g v _ _ _ (tenv_app g v (List.rev Γ) [_] E values) ready) as expanded;
 cbn [sat_ass tenv] in expanded; destruct expanded as [tail value]; apply tsat_app; split;
 try (apply IH; exact tail); cbn [tsat]; [exact ttS|split; [exact value|exact ttS]].
Qed.
Lemma nested_residual_context_assumptions u nrec actual params :
 assumption_context (nested_uniform_context u nrec actual params).
Proof.
 unfold nested_uniform_context. apply assumption_context_subst_ctx.
 generalize (#|skipn nrec actual|). generalize (assumption_context_smash_nil params).
 generalize (smash_context [] params). intros Γ ready. induction ready; intros [|k]; cbn; constructor; auto.
Qed.
Lemma nested_residual_substitution_environment g v Δ actual E :
 assumption_context Δ -> #|actual| = #|Δ| -> forall i,
 subst_env g v (List.rev actual) 0 E i ≡ tenv g v (List.rev Δ) E (map (interp g v E) actual) i.
Proof.
 intros assumptions count i. pose proof (context_subst_assumption_context Δ actual assumptions (eq_sym count)) as substituted.
 refine (trans _ (context_subst_env g v Δ actual _ substituted E i)).
 unfold subst_env, ctx_env. cbn. rw Nat.sub_0_r.
 destruct (Nat.ltb_spec i #|List.rev actual|) as [inside|outside]; [|reflexivity].
 rw (nth_indep _ _ (interp g v E (tRel 0))); [rw length_map; exact inside|]. rw map_nth.
 apply interp_ext. intros n. reflexivity.
Qed.
Lemma nested_substitution_as_context g v s E i :
 subst_env g v s 0 E i ≡ ctx_env #|s| (map (interp g v E) s) E i.
Proof.
 exact (trans (sym (interp_subst g v s 0 (tRel i) E)) (interp_subst_list g v s (tRel i) E)).
Qed.
Lemma nested_split_actual_environment g v fixed residual Γ E :
 assumption_context Γ -> #|residual| = #|Γ| -> forall i,
 subst_env g v (List.rev (fixed ++ residual)) 0 E i ≡
 tenv g v (List.rev Γ) (subst_env g v (List.rev fixed) 0 E) (map (interp g v E) residual) i.
Proof.
 intros assumptions count i. refine (trans (nested_substitution_as_context g v _ E i) _).
 rw List.rev_app_distr length_app map_app.
 refine (trans (ctx_env_app #|List.rev residual| (map (interp g v E) (List.rev residual))
   #|List.rev fixed| (map (interp g v E) (List.rev fixed)) E i ltac:(now rw length_map)) _).
 refine (trans (ctx_env_ext _ _ _ _ (fun j => sym (nested_substitution_as_context g v _ E j)) i) _).
 apply sym. refine (trans (tenv_ass g v (List.rev Γ) _ _ i _ _) _).
 - apply Forall_rev. clear -assumptions. induction assumptions; constructor; auto.
 - rw length_map List.length_rev count. reflexivity.
 - rw map_rev !List.length_rev count. reflexivity.
Qed.
Lemma nested_sat_ass_prefix g v Γ E n : sat_ass g v E Γ -> sat_ass g v E (firstn n Γ).
Proof.
 induction Γ as [|d Γ IH] in n,E |- *; destruct n; cbn; try exact (fun _ => ttS).
 intros [tail head]. split; [apply IH; exact tail|exact head].
Qed.
Theorem nested_residual_parameters_satisfied g v u nrec actual params E :
 #|actual| = context_assumptions params ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance u (smash_context [] params)) ->
 tsat g v (List.rev (nested_uniform_context u nrec actual params)) E
   (map (interp g v E) (skipn nrec actual)).
Proof.
 intros count satisfied. unfold nested_uniform_context. apply (sndS (tsat_subst_context g v _ 0 _ _ _)).
 apply nested_sat_ass_telescope.
 assert (assumptions : assumption_context
   (firstn #|skipn nrec actual| (subst_instance u (smash_context [] params)))).
 { generalize (#|skipn nrec actual|). generalize (assumption_context_smash_nil params).
   generalize (smash_context [] params). intros Γ ready. induction ready; intros [|k]; cbn; constructor; auto. }
 assert (lengths : #|skipn nrec actual| =
   #|firstn #|skipn nrec actual| (subst_instance u (smash_context [] params))|).
 { rw length_firstn subst_instance_length smash_context_length -count.
   symmetry. apply Nat.min_l. rw length_skipn. lia. }
 pose proof (nested_split_actual_environment g v (firstn nrec actual) (skipn nrec actual) _ E assumptions lengths) as split_env.
 rw firstn_skipn in split_env.
 eapply sat_ass_ext; [exact split_env|]. apply nested_sat_ass_prefix, nested_sat_ctx_ass, satisfied.
Qed.
Lemma nested_marker_arguments_at g marker owner ui formal root v E args :
 All (no_ind_occ marker.(inductive_mind)) args ->
 map (interp g v E) args ≡ map (interp (nested_marker_env g marker owner ui formal root) v E) args.
Proof.
 intro absent. induction absent; cbn; [reflexivity|]. apply fequal2; [|exact IHabsent].
 apply (interp_genv_noocc _ _ _ _ _ marker.(inductive_mind));
 [intros; reflexivity|apply nested_marker_env_agrees|assumption].
Qed.
Lemma nested_absent_context_forall name (Γ : context) : test_context (no_ind_occ name) Γ ->
 Forall (fun d => no_ind_occ name d.(decl_type) /\ option_default (no_ind_occ name) d.(decl_body) true) Γ.
Proof.
 induction Γ as [|d Γ IH]; cbn; [constructor|]. move/andP=> [tail head].
 unfold test_decl in head. move/andP: head=> [body ty]. constructor; [split; assumption|apply IH; exact tail].
Qed.
Lemma nested_absent_context_prefix name (Γ : context) n :
 test_context (no_ind_occ name) Γ -> test_context (no_ind_occ name) (firstn n Γ).
Proof.
 induction Γ as [|d Γ IH] in n |- *; destruct n; cbn; try (intros; reflexivity).
 move/andP=> [tail head]. apply/andP. split; [apply IH; exact tail|exact head].
Qed.
Theorem nested_residual_marker_satisfied g marker owner ui formal root v u nrec actual params E :
 #|actual| = context_assumptions params -> All (no_ind_occ marker.(inductive_mind)) actual ->
 test_context (no_ind_occ marker.(inductive_mind)) (subst_instance u (smash_context [] params)) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance u (smash_context [] params)) ->
 tsat (nested_marker_env g marker owner ui formal root) v (List.rev (nested_uniform_context u nrec actual params)) E
   (map (interp (nested_marker_env g marker owner ui formal root) v E) (skipn nrec actual)).
Proof.
 intros count absent params_absent satisfied.
 assert (residual_absent : test_context (no_ind_occ marker.(inductive_mind)) (nested_uniform_context u nrec actual params)).
 { unfold nested_uniform_context. apply nested_absent_subst_context.
   - apply All_forallb, All_rev, All_firstn, absent.
   - apply nested_absent_context_prefix, params_absent. }
 refine (transpS (fun values => tsat _ _ _ _ values)
   (nested_marker_arguments_at g marker owner ui formal root v E _ (All_skipn absent)) _).
 eapply tsat_agree; [|intros; reflexivity|exact (nested_residual_parameters_satisfied g v u nrec actual params E count satisfied)].
 apply (tagree_noocc _ _ _ marker.(inductive_mind));
 [intros; reflexivity|apply nested_marker_env_agrees|apply Forall_rev, nested_absent_context_forall, residual_absent].
Qed.
Theorem nested_source_parameters_fit g v u actual md E indices :
 genv_ok g -> md.(ind_npars) = context_assumptions md.(ind_params) ->
 #|actual| = context_assumptions md.(ind_params) ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance u (smash_context [] md.(ind_params))) ->
 pars_fit g md (subst_instance_valuation u v) (map (interp g v E) actual ++ indices).
Proof.
 intros good parameters count scoped satisfied.
 apply pars_fit_intro; [rw length_map count; symmetry; exact parameters|].
 assert (assumptions : assumption_context (subst_instance u (smash_context [] md.(ind_params)))).
 { generalize (assumption_context_smash_nil md.(ind_params)). generalize (smash_context [] md.(ind_params)).
   intros Γ ready. induction ready; cbn; constructor; auto. }
 assert (lengths : #|actual| = #|subst_instance u (smash_context [] md.(ind_params))|).
 { rw subst_instance_length smash_context_length. exact count. }
 assert (smash_sat : tsat g v (List.rev (subst_instance u (smash_context [] md.(ind_params)))) E
   (map (interp g v E) actual)).
 { apply nested_sat_ass_telescope. eapply sat_ass_ext.
   - exact (nested_residual_substitution_environment g v _ actual E assumptions lengths).
   - apply nested_sat_ctx_ass, satisfied. }
 pose proof (fstS (fstS (tsat_subst_instance g v u (smash_context [] md.(ind_params)) E _ good)) smash_sat) as source.
 destruct (smash_tsat g (subst_instance_valuation u v) md.(ind_params)) as [expand].
 apply (fstS (fstS (tclosed_sem g (subst_instance_valuation u v) (fun _ => true) 0
   (List.rev md.(ind_params)) E junk _ scoped (fun i bound => match Nat.nlt_0_r i bound with end)))).
 exact (fstS (expand E _) source).
Qed.
Theorem nested_generic_observation_supplied g v u nrec actual params s marker abstracted :
 #|actual| = context_assumptions params -> nested_constructor_telescope marker abstracted ->
 forall E values result,
 nested_constructor_observation g v E
   (it_mkProd_or_LetIn (nested_uniform_context u nrec actual params) (subst_instance u s)
     (nested_uniform_instance u nrec actual abstracted))
   (map (interp g v E) (skipn nrec actual) ++ values) result ↔
 (tsat g v (List.rev (nested_uniform_context u nrec actual params)) E
    (map (interp g v E) (skipn nrec actual)) ∧
  nested_constructor_observation g v E (nested_constructor_instance u actual abstracted) values result).
Proof.
 intros count shape E values result.
 pose proof (nested_residual_context_assumptions u nrec actual params) as assumptions.
 assert (lengths : #|skipn nrec actual| = #|nested_uniform_context u nrec actual params|).
 { rw (nested_uniform_context_length u nrec actual params count) length_skipn. reflexivity. }
 pose proof (nested_observation_prefix g v (List.rev (nested_uniform_context u nrec actual params))
   (subst_instance u s) (nested_uniform_instance u nrec actual abstracted) E
   (map (interp g v E) (skipn nrec actual)) values result
   ltac:(rw length_map context_assumptions_rev (assumption_context_assumptions _ assumptions); exact lengths)) as prefix.
 rw List.rev_involutive in prefix.
 assert (partial_shape : nested_constructor_telescope marker (nested_uniform_instance u nrec actual abstracted)).
 { unfold nested_uniform_instance. apply nested_constructor_telescope_subst, nested_constructor_telescope_instance, shape. }
 pose proof (nested_observation_substitution g v marker _ partial_shape (List.rev (skipn nrec actual)) 0 E values result) as supplied.
 rw nested_uniform_instance_complete in supplied.
 pose proof (nested_residual_substitution_environment g v _ (skipn nrec actual) E assumptions lengths) as environments.
 split.
 - intro ready. destruct (fstS prefix ready) as [sat observed]. split; [exact sat|]. apply (sndS supplied).
   eapply nested_observation_environment; [intro i; exact (sym (environments i))|exact observed].
 - intros [sat observed]. apply (sndS prefix). split; [exact sat|].
   eapply nested_observation_environment; [exact environments|exact (fstS supplied observed)].
Qed.
Definition nested_generic_observed_values g v E body targets residual result x : SProp :=
 exS nat (fun k => exS (list ZFSet) (fun values => x ≡ ctor_val body k values ∧
   match nth_error targets k with
   | Some target => nested_constructor_observation g v E target (residual ++ values) result
   | None => FalseS
   end)).
Theorem nested_generic_observed_constructors g v u nrec actual params s marker body targets E result x :
 #|actual| = context_assumptions params -> All (nested_constructor_telescope marker) targets ->
 nested_generic_observed_values g v E body
   (map (fun target => it_mkProd_or_LetIn (nested_uniform_context u nrec actual params) (subst_instance u s)
     (nested_uniform_instance u nrec actual target)) targets)
   (map (interp g v E) (skipn nrec actual)) result x ↔
 (tsat g v (List.rev (nested_uniform_context u nrec actual params)) E
    (map (interp g v E) (skipn nrec actual)) ∧
  nested_abstracted_constructor_values g v E body (map (nested_constructor_instance u actual) targets) result x).
Proof.
 intros count shapes. split.
 - intros [k [values [value observed]]]. rw nth_error_map in observed.
   destruct (nth_error targets k) as [target|] eqn:found; cbn in observed; [|destruct observed].
   destruct (fstS (nested_generic_observation_supplied g v u nrec actual params s marker target
     count (All_nth_error _ _ _ _ _ shapes found) E values result) observed) as [sat actual_observed].
   split; [exact sat|]. exists k. exists values. split; [exact value|]. rw nth_error_map found. exact actual_observed.
 - intros [sat [k [values [value observed]]]]. rw nth_error_map in observed.
   destruct (nth_error targets k) as [target|] eqn:found; cbn in observed; [|destruct observed].
   exists k. exists values. split; [exact value|]. rw nth_error_map found. cbn.
   apply (sndS (nested_generic_observation_supplied g v u nrec actual params s marker target
     count (All_nth_error _ _ _ _ _ shapes found) E values result)). split; assumption.
Qed.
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
   abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target ×
   (∑ T, typing (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) T))
   body.(ind_ctors) targets).
Let alias v E := nested_actual_marker_environment g kn md marker nrec instance actual v E.
Theorem nested_generic_container_observation v E indices x :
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
   exact (nested_constructor_abstraction_telescope Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target abstraction (nested_constructor_source_telescope kn md body cd)). }
 pose proof (nested_generic_observed_constructors (alias v E) v instance nrec actual md.(ind_params) body.(ind_sort)
   marker body targets E (skipn nrec (map (interp g v E) actual) ++ indices) x count shapes) as supplied.
 pose proof (nested_instantiated_container_observation wfΣ hInj hHeads g conversion_sound kn md body marker nrec
   instance actual targets declared consistent fresh good params_scoped sources_scoped absent count sources
   v E indices x parameters hv hE) as source.
 split; intro ready.
 - destruct (fstS supplied ready) as [sat observed]. split; [exact sat|exact (sndS source observed)].
 - destruct ready as [sat member]. apply (sndS supplied). split; [exact sat|exact (fstS source member)].
Qed.
Theorem nested_generic_container_source v E indices x :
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
 pose proof (nested_generic_container_observation v E indices x parameters hv hE) as observed.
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
Theorem nested_modeled_generic_application kn md body marker nrec instance actual indices targets :
 declared_inductive base (mkInd kn 0) md body -> ind_informative body ->
 consistent_instance_ext Σ md.(ind_universes) instance -> fresh_global marker.(inductive_mind) base.(declarations) ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 (forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   wfm (fun _ => true) #|md.(ind_params)| (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd))) ->
 All (no_ind_occ marker.(inductive_mind)) actual ->
 #|actual| = context_assumptions md.(ind_params) -> md.(ind_npars) = context_assumptions md.(ind_params) ->
 All2 (fun cd target =>
   abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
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
 pose proof (nested_generic_container_source (Σ:=Σ) wfbase hInj hHeads g
   (sound_in base φ base modeled wfbase eq_refl).2 kn md body marker nrec instance actual targets
   found consistent fresh (genv_of_ok _) params_scope source_scope absent count sources
   v E (map (interp g v E) indices) x parameters hv hE) as fits.
 cbn [interp]. rw map_app. split.
 - intro member. apply (fstS fits). exact (transpS (fun A => x ∈ A) meaning member).
 - intro observed. exact (transpS (fun A => x ∈ A) (sym meaning) (sndS fits observed)).
Qed.
End ModeledApplication.
End ModelNestedGenericObservation.
