(* Distributed under the terms of the MIT license. *)
(** Declaration metadata supplies the scope and original-source typing needed
    by semantic generic opening. No target typing is assumed. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICLiftSubst PCUICCaseInstantiation PCUICUnivSubst PCUICCtxInst PCUICGlobalEnv PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICUnivSubstitutionConv PCUICNormalSound.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedGenericObservation NestedUniformInstantiation NestedFixedPoint NestedFixedPointTransport.
Module ModelNestedModeledOpening (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedGenericObservation.ModelNestedGenericObservation Z C.
Import L.
Set Default Goal Selector "!".
Lemma nested_wfm_telescope P Γ k s t :
 tclosed P k (List.rev Γ) -> wfm P (#|Γ|+k) t ->
 wfm P k (it_mkProd_or_LetIn Γ s t).
Proof.
 induction Γ as [|d Γ IH] in k,s,t |- *.
 - cbn; intros _ ready; exact ready.
 - cbn [List.rev]. rw tclosed_app List.length_rev.
   intros context_scope term_scope. apply andb_prop in context_scope as [tail_scope head_scope].
   apply IH; [exact tail_scope|].
   destruct d as [na [b|] A sA]; cbn in head_scope, term_scope |- *;
   replace (S (#|Γ| + k)) with (S #|Γ| + k) by lia;
   apply andb_prop in head_scope as [head_scope _];
   apply andb_prop in head_scope as [type_scope body_scope];
   repeat first [apply andb_true_intro; split | assumption | reflexivity].
Qed.
Lemma nested_wfm_variables P Γ k : forallb (wfm P (k + #|Γ|)) (to_extended_list_k Γ k).
Proof.
 assert (ready : forall Γ k bound l, k + #|Γ| <= bound -> forallb (wfm P bound) l ->
   forallb (wfm P bound) (reln l k Γ)).
 { clear Γ k. induction Γ as [|[na [b|] A s] Γ IH]; intros k bound l count checked; cbn in *.
   - exact checked.
   - apply IH; [lia|exact checked].
   - apply IH; [lia|]. cbn. apply andb_true_intro; split; [apply Nat.ltb_lt; lia|exact checked]. }
 apply ready; [lia|reflexivity].
Qed.
Lemma nested_modeled_source_scope P kn md body : ind_closed P md body ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) /\
 (forall k cd, nth_error body.(ind_ctors) k = Some cd ->
 wfm (fun _ => true) #|md.(ind_params)|
   (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd))).
Proof.
 intros checked. split.
 - eapply tclosed_impl; [intros; reflexivity|exact (ic_params _ _ _ checked)].
 - intros k cd found. pose proof (ic_ctors _ _ _ checked) as all. rw Forall_forall in all.
   assert (present : In cd body.(ind_ctors)) by (eapply nth_error_In; exact found).
   destruct (all cd present) as [fields [indices count]].
   apply nested_wfm_telescope.
   + eapply tclosed_impl; [intros; reflexivity|exact fields].
   + unfold cstr_concl. cbn [wfm]. rw andb_true_l forallb_app. apply andb_true_intro; split.
     * apply nested_wfm_variables.
     * eapply forallb_impl; [|exact indices]. intros t _ scoped.
       eapply wfm_impl; [intros; reflexivity|exact scoped].
Qed.
Lemma nested_assumptions_satisfied g v Δ E :
 assumption_context Δ -> sat_ass g v E Δ -> sat_ctx g v E Δ.
Proof.
 intro assumptions. induction assumptions in E |- *; cbn; [exact (fun _ => ttS)|].
 intros [tail head]. split; [apply IHassumptions; exact tail|]. split; [exact head|exact ttS].
Qed.
Lemma nested_typed_parameter_assignment {cf : checker_flags} Σ g
 (sound : forall Γ t T, typing Σ Γ t T -> Pty Σ g Γ t T) Γ Δ actual :
 assumption_context Δ ->
 ctx_inst (typing Σ) Γ actual (List.rev Δ) ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) Δ.
Proof.
 intros assumptions typed v E hv hE.
 assert (values_fit : tsat g v (List.rev Δ) E (map (interp g v E) actual)).
 { apply (ctx_inst_tsat g v (fun env => sat_ctx g v env Γ) Γ actual (List.rev Δ)); [|exact hE].
   eapply ctx_inst_impl; [exact typed|]. intros t T type_t. destruct (sound _ _ _ type_t) as [_ [meaning]].
   constructor. intros env env_sat. exact (meaning v env hv env_sat). }
 assert (count : #|actual| = #|Δ|).
 { pose proof (ctx_inst_length typed) as length_ok. rw context_assumptions_rev in length_ok.
   rw (assumption_context_assumptions _ assumptions) in length_ok. exact length_ok. }
 apply nested_assumptions_satisfied; [exact assumptions|].
 eapply sat_ass_ext; [|exact (tsat_sat_ass g v Δ E _ values_fit)].
 intro i. exact (sym (nested_residual_substitution_environment g v Δ actual E assumptions count i)).
Qed.
Lemma nested_typed_smashed_assignment {cf : checker_flags} Σ g
 (sound : forall Γ t T, typing Σ Γ t T -> Pty Σ g Γ t T) Γ Δ actual :
 ctx_inst (typing Σ) Γ actual (List.rev Δ) ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (smash_context [] Δ).
Proof.
 intros typed v E hv hE.
 assert (values_fit : tsat g v (List.rev Δ) E (map (interp g v E) actual)).
 { apply (ctx_inst_tsat g v (fun env => sat_ctx g v env Γ) Γ actual (List.rev Δ)); [|exact hE].
   eapply ctx_inst_impl; [exact typed|]. intros t T type_t. destruct (sound _ _ _ type_t) as [_ [meaning]].
   constructor. intros env env_sat. exact (meaning v env hv env_sat). }
 destruct (smash_tsat g v Δ) as [smashing].
 pose proof (sndS (smashing E _ ) values_fit) as smashed.
 assert (count : #|actual| = #|smash_context [] Δ|).
 { rw smash_context_length. cbn. pose proof (ctx_inst_length typed) as counts.
   now rw context_assumptions_rev in counts. }
 apply nested_assumptions_satisfied; [apply assumption_context_smash_nil|].
 eapply sat_ass_ext; [|exact (tsat_sat_ass g v (smash_context [] Δ) E _ smashed)].
 intro i. exact (sym (nested_residual_substitution_environment g v _ actual E
   (assumption_context_smash_nil Δ) count i)).
Qed.
Section ModeledOpening.
Context {cf : checker_flags} (base : global_env) (φ : universes_decl) (wfbase : wf base)
 (modeled : env_model base) (hInj : DeepTypeCtorInjStatement (base,φ)) (hHeads : DeclarativeNeutralInjectivity (base,φ)) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn (base,φ)}.
Let Σ := (base,φ).
Let g := genv_of base.(declarations).
Theorem nested_modeled_generic_opening kn md body marker nrec instance actual indices targets :
 declared_inductive base (mkInd kn 0) md body -> ind_informative body ->
 consistent_instance_ext Σ md.(ind_universes) instance -> fresh_global marker.(inductive_mind) base.(declarations) ->
 All (no_ind_occ marker.(inductive_mind)) actual ->
 #|actual| = context_assumptions md.(ind_params) ->
 All2 (fun cd target =>
   abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target)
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
 intros declared informative consistent fresh absent count abstractions v E x hv hE.
 pose proof (em_closed base modeled (mkInd kn 0) md body declared) as metadata.
 destruct (nested_modeled_source_scope _ kn md body metadata) as [params_scope source_scope].
 pose proof (nested_declared_body_sources_typed (Σ:=Σ) (wfΣ:=wfbase) kn md body declared) as typed.
 pose proof (All2_All_mix_left typed abstractions) as mixed.
 assert (sources : All2 (fun cd target =>
   abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target ×
   (∑ T, typing (base,md.(ind_universes)) (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) T))
   body.(ind_ctors) targets).
 { eapply All2_impl; [exact mixed|]. intros cd target [source_type abstracted]. split; assumption. }
 exact (nested_modeled_generic_application base φ wfbase modeled hInj hHeads kn md body marker nrec instance
   actual indices targets declared informative consistent fresh params_scope source_scope absent count
   (ic_npars _ _ _ metadata) sources v E x hv hE).
Qed.

Theorem nested_typed_generic_opening Γ kn md body marker nrec instance actual indices targets :
 declared_inductive base (mkInd kn 0) md body -> ind_informative body ->
 consistent_instance_ext Σ md.(ind_universes) instance -> fresh_global marker.(inductive_mind) base.(declarations) ->
 ctx_inst (typing Σ) Γ actual (List.rev (subst_instance instance md.(ind_params))) ->
 All2 (fun cd target =>
   abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target)
   body.(ind_ctors) targets ->
 forall v E x, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v E Γ ->
 x ∈ interp g v E (tInd (mkInd kn 0) instance (actual ++ indices)) ↔
 nested_generic_observed_values (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E body
   (map (fun target => it_mkProd_or_LetIn (nested_uniform_context instance nrec actual md.(ind_params))
      (subst_instance instance body.(ind_sort)) (nested_uniform_instance instance nrec actual target)) targets)
   (map (interp (nested_actual_marker_environment g kn md marker nrec instance actual v E) v E) (skipn nrec actual))
   (skipn nrec (map (interp g v E) actual) ++ map (interp g v E) indices) x.
Proof.
 intros declared informative consistent fresh arguments abstractions v E x hv hE.
 assert (count : #|actual| = context_assumptions md.(ind_params)).
 { pose proof (ctx_inst_length arguments) as lengths.
   rw context_assumptions_rev context_assumptions_subst_instance in lengths.
   exact lengths. }
 assert (absent : All (no_ind_occ marker.(inductive_mind)) actual).
 { eapply All_impl; [exact (nested_ctx_arguments_typed (Σ:=Σ) Γ _ _ arguments)|].
   intros t [T typed]. exact (typing_subject_fresh_absent (Σ:=Σ) _ _ _ _ wfbase fresh typed). }
 apply (nested_modeled_generic_opening kn md body marker nrec instance actual indices targets
   declared informative consistent fresh absent count abstractions v E x hv).
 rw subst_instance_smash.
 exact (nested_typed_smashed_assignment Σ g (sound_in base φ base modeled wfbase eq_refl).1
   Γ _ actual arguments v E hv hE).
Qed.

Lemma nested_application_parameters Γ kn md body instance args T :
 declared_inductive base (mkInd kn 0) md body ->
 typing Σ Γ (tInd (mkInd kn 0) instance args) T ->
 consistent_instance_ext Σ md.(ind_universes) instance ×
 ctx_inst (typing Σ) Γ (firstn (context_assumptions md.(ind_params)) args)
   (List.rev (subst_instance instance md.(ind_params))).
Proof.
 intros declared typed.
 destruct (typing_ind_args typed (mkInd kn 0) instance args eq_refl)
   as [md' [body' [found [consistent arguments]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (wfΣ:=wfbase) declared)
   (declared_inductive_to_gen (wfΣ:=wfbase) found)) as [same_md same_body].
 subst md' body'. split; [exact consistent|].
 unfold ind_telescope, app_context in arguments.
 rw subst_instance_app List.rev_app_distr in arguments.
 pose proof (ctx_inst_app_inv arguments).π1 as parameters.
 rw context_assumptions_rev context_assumptions_subst_instance in parameters.
 exact parameters.
Qed.
Theorem nested_typed_application_opening Γ kn md body marker nrec instance args targets T :
 let actual := firstn (context_assumptions md.(ind_params)) args in
 let indices := skipn (context_assumptions md.(ind_params)) args in
 declared_inductive base (mkInd kn 0) md body -> ind_informative body ->
 fresh_global marker.(inductive_mind) base.(declarations) ->
 typing Σ Γ (tInd (mkInd kn 0) instance args) T ->
 All2 (fun cd target =>
   abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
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
 destruct (nested_application_parameters Γ kn md body instance args T declared typed)
   as [consistent parameters].
 pose proof (nested_typed_generic_opening Γ kn md body marker nrec instance
   (firstn (context_assumptions md.(ind_params)) args)
   (skipn (context_assumptions md.(ind_params)) args) targets
   declared informative consistent fresh parameters abstractions v E x hv hE) as ready.
 now rw firstn_skipn in ready.
Qed.

Section FixedPoint.
Context {I : Set} (kn : kername) (md : mutual_inductive_body) (body : one_inductive_body)
 (marker : inductive) (nrec : nat) (instance : Instance.t) (targets : list term)
 (actual indices : I -> list term) (v : I -> valuation)
 (E : nested_pred (I * ZFSet) -> I -> nat -> ZFSet)
 (declared : declared_inductive base (mkInd kn 0) md body)
 (informative : ind_informative body)
 (consistent : consistent_instance_ext Σ md.(ind_universes) instance)
 (fresh : fresh_global marker.(inductive_mind) base.(declarations))
 (absent : forall i, All (no_ind_occ marker.(inductive_mind)) (actual i))
 (count : forall i, #|actual i| = context_assumptions md.(ind_params))
 (abstractions : All2 (fun cd target =>
   abstract_nested_constructor Σ (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target) body.(ind_ctors) targets)
 (universes_fit : forall i, satisfies (v i) (global_ext_constraints Σ)).

(** Admissibility is retained on both sides. Its uniform discharge when E
    depends on the recursive family belongs to the surrounding block proof. *)
Definition nested_opening_admissible Q i : SProp :=
 sat_ctx g (v i) (subst_env g (v i) (List.rev (actual i)) 0 (E Q i))
   (subst_instance instance (smash_context [] md.(ind_params))).
Definition nested_modeled_source_operator Q (ix : I * ZFSet) : SProp :=
 nested_opening_admissible Q ix.1 ∧
 ix.2 ∈ interp g (v ix.1) (E Q ix.1) (tInd (mkInd kn 0) instance (actual ix.1 ++ indices ix.1)).
Definition nested_modeled_opened_operator Q (ix : I * ZFSet) : SProp :=
 nested_opening_admissible Q ix.1 ∧
 let alias := nested_actual_marker_environment g kn md marker nrec instance (actual ix.1) (v ix.1) (E Q ix.1) in
 nested_generic_observed_values alias (v ix.1) (E Q ix.1) body
   (map (fun target => it_mkProd_or_LetIn (nested_uniform_context instance nrec (actual ix.1) md.(ind_params))
      (subst_instance instance body.(ind_sort)) (nested_uniform_instance instance nrec (actual ix.1) target)) targets)
   (map (interp alias (v ix.1) (E Q ix.1)) (skipn nrec (actual ix.1)))
   (skipn nrec (map (interp g (v ix.1) (E Q ix.1)) (actual ix.1)) ++
      map (interp g (v ix.1) (E Q ix.1)) (indices ix.1)) ix.2.
Theorem nested_modeled_opening_operator Q ix :
 nested_modeled_source_operator Q ix ↔ nested_modeled_opened_operator Q ix.
Proof.
 destruct ix as [i x]. split; intros [hE step]; split; [exact hE| |exact hE|].
 - exact (fstS (nested_modeled_generic_opening kn md body marker nrec instance (actual i) (indices i) targets
      declared informative consistent fresh (absent i) (count i) abstractions (v i) (E Q i) x (universes_fit i) hE) step).
 - exact (sndS (nested_modeled_generic_opening kn md body marker nrec instance (actual i) (indices i) targets
      declared informative consistent fresh (absent i) (count i) abstractions (v i) (E Q i) x (universes_fit i) hE) step).
Qed.
Theorem nested_modeled_opening_lfp ix :
 nested_lfp nested_modeled_source_operator ix ↔ nested_lfp nested_modeled_opened_operator ix.
Proof. apply nested_lfp_correspondence, nested_modeled_opening_operator. Qed.
End FixedPoint.
End ModeledOpening.
End ModelNestedModeledOpening.
