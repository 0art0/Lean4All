(* Distributed under the terms of the MIT license. *)
(** Semantic readback of the production comparison abstraction. Uniform
    parameters use typed conversion soundness, including proof irrelevance;
    no proof reduction is used. Only original sources need typing. *)
From Stdlib Require Import ssreflect ssrbool Logic.StrictProp.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICContextSubst PCUICCaseInstantiation PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICUnivSubstitutionTyp.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport PCUICNestedPositivityComparisonInstance.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedRecursiveOpening.
Module ModelNestedComparisonAbstraction (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedRecursiveOpening.ModelNestedRecursiveOpening Z C.
Import L.
Set Default Goal Selector "!".
Section Interpretation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 (owner marker : inductive) (u : Instance.t) (nrec : nat)
 (fresh : fresh_global marker.(inductive_mind) Σ.1.(declarations)).
Lemma nested_comparison_uniform_interpretation Γ actual formal :
 nested_comparison_uniform (convSpec0 typing) Σ Γ actual formal ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 map (interp g v E) actual ≡ map (interp g v E) formal.
Proof.
 intros compared. induction compared as [|a b rest rest' [A compared] tail IH];
   intros v E hv hE; cbn; [reflexivity|].
 apply fequal2; [|exact (IH v E hv hE)].
 destruct (conversion_sound Γ  a b A compared) as [sound].
 exact (sndS (sound v E hv hE)).
Qed.
Fixpoint nested_comparison_abstraction_interpretation parameters Γ source target
 (abstraction : comparison_abstract_nested_constructor (convSpec0 typing) Σ owner marker u nrec parameters Γ source target)
 {struct abstraction} : forall T, typing Σ Γ source T ->
 ModelSets.Box (forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E source ≡ interp (nested_marker_env g marker owner u parameters E) v E target).
Proof.
 destruct abstraction as [parameters Γ t absent|parameters Γ args nonproof uniform absent|
  parameters Γ ind ui args args' nonproof foreign arguments|
  parameters Γ na sA sB A B A' B' nonproof domain codomain|
  parameters Γ na sA sB A B b A' b' nonproof domain body|
  parameters Γ t reduct abstracted nonproof reduces abstraction|
  parameters Γ s s' A A' nonproof abstraction|
  parameters Γ T0 s' f f' nonproof abstraction]; intros T typed; constructor; intros v E hv hE.
 - apply (interp_genv_noocc g _ v t E marker.(inductive_mind));
   [intros; reflexivity|apply nested_marker_env_agrees|].
   exact (typing_subject_fresh_absent _ _ _ _ wfΣ fresh typed).
 - apply nested_marker_recursive_semantics.
   + pose proof (typing_subject_fresh_absent _ _ _ _ wfΣ fresh typed) as absent_marker.
     cbn in absent_marker. apply andb_prop in absent_marker as [_ all]. now apply forallb_All.
   + exact (nested_comparison_uniform_interpretation Γ _ _ uniform v E hv hE).
 - pose proof (nested_ind_arguments_typed _ _ _ _ _ typed) as typed_args.
   assert (values : map (interp g v E) args ≡
     map (interp (nested_marker_env g marker owner u parameters E) v E) args').
   { clear typed nonproof. revert typed_args. induction arguments as [|t t' ts ts' a rest IH]; intro types; [reflexivity|].
     inversion types as [|? ? [A ht] tail]; subst. cbn. apply fequal2; [|exact (IH tail)].
     destruct (nested_comparison_abstraction_interpretation _ _ _ _ a A ht) as [same]. exact (same v E hv hE). }
   cbn [interp]. refine (trans (fequal (g.(g_ind) ind ui v) values) _).
   pose proof (typing_subject_fresh_absent _ _ _ _ wfΣ fresh typed) as absent_marker.
   cbn in absent_marker. apply andb_prop in absent_marker as [away _].
   exact (fstS (sndS (nested_marker_env_agrees g marker owner u parameters E)) ind ui v _ away).
 - pose proof (unlift_TypUniv (annotated_prod_decl typed)) as typed_domain.
   pose proof (inversion_Prod_codom typed) as typed_codomain.
   destruct (nested_comparison_abstraction_interpretation _ _ _ _ domain _ typed_domain) as [same_domain].
   destruct (nested_comparison_abstraction_interpretation _ _ _ _ codomain _ typed_codomain) as [same_codomain].
   assert (bodies : forall a, a ∈ interp g v E A ->
     interp g v (scons a E) B ≡ interp (nested_marker_env g marker owner u parameters E) v (scons a E) B').
   { intros a ha. refine (trans (same_codomain v (scons a E) hv _) _).
     - split; [exact hE|split; [exact ha|exact ttS]].
     - apply nested_marker_under_binders_interpretation. intro i. reflexivity. }
   cbn [interp]. destruct (Sort.is_propositional sB).
   + apply propPi_ext; [exact (same_domain v E hv hE)|exact bodies].
   + apply setPi_ext; [exact (same_domain v E hv hE)|exact bodies].
 - destruct (ComputationalSoundness.annotated_lambda_parts typed) as [typed_domain [typed_codomain typed_body]].
   destruct (nested_comparison_abstraction_interpretation _ _ _ _ domain _ (unlift_TypUniv typed_domain)) as [same_domain].
   destruct (nested_comparison_abstraction_interpretation _ _ _ _ body _ typed_body) as [same_body].
   cbn [interp]. destruct (Sort.is_propositional sB); [reflexivity|].
   apply lam_ext; [exact (same_domain v E hv hE)|]. intros a ha.
   refine (trans (same_body v (scons a E) hv _) _).
   + split; [exact hE|split; [exact ha|exact ttS]].
   + apply nested_marker_under_binders_interpretation. intro i. reflexivity.
 - pose proof (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ t reduct reduces T typed) as comparison.
   pose proof (conv_typing wfΣ _  _ _ _ comparison).2 as typed_reduct.
   destruct (nested_comparison_abstraction_interpretation _ _ _ _ abstraction T typed_reduct) as [same].
   exact (trans (nested_head_reduction_interpretation (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
     Γ t reduct T reduces typed v E hv hE) (same v E hv hE)).
 - destruct (inversion_tUp typed) as [typed_A _].
   destruct (nested_comparison_abstraction_interpretation _ _ _ _ abstraction _ typed_A) as [same].
   cbn [interp]. exact (same v E hv hE).
 - (* An arity lift is interpreted as its body. *)
   destruct (ComputationalSoundness.inversion_tUpA_parts typed) as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT & sU & eT & typed_f & _).
   destruct (nested_comparison_abstraction_interpretation _ _ _ _ abstraction _ typed_f) as [same].
   cbn [interp]. exact (same v E hv hE).
Defined.
Theorem nested_comparison_abstraction_instantiated parameters Γ source target
 (abstraction : comparison_abstract_nested_constructor (convSpec0 typing) Σ owner marker u nrec parameters Γ source target)
 T (typed : typing Σ Γ source T) s :
 All (no_ind_occ marker.(inductive_mind)) s ->
 forall v E, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v s 0 E) Γ ->
 interp g v E (subst s 0 source) ≡
 interp (nested_marker_env g marker owner u parameters (subst_env g v s 0 E)) v E (subst s 0 target).
Proof.
 intros absent v E hv scoped.
 destruct (nested_comparison_abstraction_interpretation parameters Γ source target abstraction T typed) as [same].
 refine (trans (interp_subst g v s 0 source E) _).
 refine (trans (same v _ hv scoped) _).
 refine (trans _ (sym (interp_subst _ v s 0 target E))).
 apply interp_ext. apply nested_marker_substitution_environment. exact absent.
Qed.
End Interpretation.
Theorem nested_modeled_comparison_abstraction {cf : checker_flags} (Σ : global_env_ext)
 (wfΣ : wf Σ) (modeled : env_model Σ.1)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 owner marker u nrec parameters Γ source target T :
 fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 comparison_abstract_nested_constructor (convSpec0 typing) Σ owner marker u nrec parameters Γ source target ->
 typing Σ Γ source T ->
 forall v E, satisfies v (global_ext_constraints Σ) ->
 sat_ctx (genv_of Σ.1.(declarations)) v E Γ ->
 interp (genv_of Σ.1.(declarations)) v E source ≡
 interp (nested_marker_env (genv_of Σ.1.(declarations)) marker owner u parameters E) v E target.
Proof.
 destruct Σ as [base universes]. cbn in *. intros fresh abstraction typed.
 destruct (nested_comparison_abstraction_interpretation (Σ:=(base,universes)) wfΣ hInj hHeads _
   (sound_in base universes base modeled wfΣ eq_refl).2 owner marker u nrec fresh
   parameters Γ source target abstraction T typed) as [same]. exact same.
Qed.
Section Interpretation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 (owner marker : inductive) (u : Instance.t) (nrec : nat)
 (fresh : fresh_global marker.(inductive_mind) Σ.1.(declarations)).
Fixpoint nested_comparison_constructor_observation parameters Γ source target
 (abstraction : comparison_abstract_nested_constructor (convSpec0 typing) Σ owner marker u nrec parameters Γ source target)
 {struct abstraction} : forall T, typing Σ Γ source T -> nested_constructor_telescope owner source ->
 ModelSets.Box (forall v E values result, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 nested_constructor_observation g v E source values (map (interp g v E) parameters ++ result) ↔
 nested_constructor_observation (nested_marker_env g marker owner u parameters E) v E target values result).
Proof.
 destruct abstraction as [parameters Γ t absent|parameters Γ args nonproof uniform absent|
  parameters Γ ind ui args args' nonproof foreign arguments|
  parameters Γ na sA sB A B A' B' nonproof domain codomain|
  parameters Γ na sA sB A B b A' b' nonproof domain body|
  parameters Γ t reduct abstracted nonproof reduces abstraction|
  parameters Γ s s' A A' nonproof abstraction|
  parameters Γ T0 s' f f' nonproof abstraction]; intros T typed shape.
 - rw (nested_constructor_telescope_occurrence owner t shape) in absent. discriminate.
 - constructor. intros v E values result hv hE.
   pose proof (typing_subject_fresh_absent _ _ _ _ wfΣ fresh typed) as marker_absent.
   cbn in marker_absent. apply andb_prop in marker_absent as [_ all]. apply forallb_All in all.
   pose proof (nested_ind_arguments_typed _ _ _ _ _ typed) as types.
   assert (prefix : map (interp g v E) (firstn nrec args) ≡ map (interp g v E) parameters).
   { exact (nested_comparison_uniform_interpretation (Σ:=Σ) g conversion_sound Γ
       _ _ uniform v E hv hE). }
   assert (arguments_same : map (interp g v E) args ≡ map (interp g v E) parameters ++
     map (interp (nested_marker_env g marker owner u parameters E) v E) (skipn nrec args)).
   { transitivity (map (interp g v E) (firstn nrec args) ++ map (interp g v E) (skipn nrec args)).
     - rw -map_app firstn_skipn. reflexivity.
     - apply fequal2; [exact prefix|]. apply nested_marker_arguments, All_skipn, all. }
   cbn [nested_constructor_observation]. split; intros [empty indices]; split; [exact empty| |exact empty|].
   + pose proof (fequal (skipn #|map (interp g v E) parameters|) (trans (sym arguments_same) indices)) as suffix.
     now rw !skipn_all_app in suffix.
   + exact (trans arguments_same (fequal2 (@List.app ZFSet) (eqS_refl _) indices)).
 - clear nested_comparison_constructor_observation. inversion shape; subst. contradiction.
 - inversion shape; subst.
   assert (codomain_shape : nested_constructor_telescope owner B) by assumption.
   pose proof (unlift_TypUniv (annotated_prod_decl typed)) as typed_domain.
   pose proof (inversion_Prod_codom typed) as typed_codomain.
   destruct (nested_comparison_abstraction_interpretation (Σ:=Σ) wfΣ hInj hHeads g conversion_sound owner marker u nrec fresh
     _ _ _ _ domain _ typed_domain) as [same_domain].
   destruct (nested_comparison_constructor_observation _ _ _ _ codomain _ typed_codomain codomain_shape) as [same_body].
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
 - clear nested_comparison_constructor_observation. inversion shape.
 - pose proof (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ t reduct reduces T typed) as comparison.
   pose proof (conv_typing wfΣ _  _ _ _ comparison).2 as typed_reduct.
   pose proof (nested_constructor_telescope_reduction Σ Γ owner t reduct reduces shape) as reduced_shape.
   destruct (nested_comparison_constructor_observation _ _ _ _ abstraction T typed_reduct reduced_shape) as [same].
   constructor. intros v E values result hv hE.
   pose proof (nested_observation_reduction Σ Γ owner t reduct reduces shape g v E values
     (map (interp g v E) parameters ++ result)) as reduction.
   split; intro ready.
   + exact (fstS (same v E values result hv hE) (fstS reduction ready)).
   + exact (sndS reduction (sndS (same v E values result hv hE) ready)).
 - clear nested_comparison_constructor_observation. inversion shape.
 - clear nested_comparison_constructor_observation. inversion shape.
Defined.
Theorem nested_comparison_constructor_instantiated parameters Γ source target
 (abstraction : comparison_abstract_nested_constructor (convSpec0 typing) Σ owner marker u nrec parameters Γ source target)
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
 destruct (nested_comparison_constructor_observation parameters Γ source target abstraction T typed shape) as [same].
 pose proof (nested_comparison_abstraction_telescope (convSpec0 typing) Σ owner marker u nrec parameters Γ source target abstraction shape) as target_shape.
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
Theorem nested_modeled_comparison_constructor_abstraction {cf : checker_flags} (Σ : global_env_ext)
 (wfΣ : wf Σ) (modeled : env_model Σ.1)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 owner marker u nrec parameters Γ source target T :
 fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 comparison_abstract_nested_constructor (convSpec0 typing) Σ owner marker u nrec parameters Γ source target ->
 typing Σ Γ source T -> nested_constructor_telescope owner source ->
 forall v E values result, satisfies v (global_ext_constraints Σ) ->
 sat_ctx (genv_of Σ.1.(declarations)) v E Γ ->
 nested_constructor_observation (genv_of Σ.1.(declarations)) v E source values
   (map (interp (genv_of Σ.1.(declarations)) v E) parameters ++ result) ↔
 nested_constructor_observation
   (nested_marker_env (genv_of Σ.1.(declarations)) marker owner u parameters E) v E target values result.
Proof.
 destruct Σ as [base universes]. cbn in *. intros fresh abstraction typed shape.
 destruct (nested_comparison_constructor_observation (Σ:=(base,universes)) wfΣ hInj hHeads _
   (sound_in base universes base modeled wfΣ eq_refl).2 owner marker u nrec fresh
   parameters Γ source target abstraction T typed shape) as [same]. exact same.
Qed.
Theorem nested_declared_comparison_observation {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 owner marker nrec (fresh : fresh_global marker.(inductive_mind) Σ.1.(declarations)) name decl u0 formal Γ source target T instance actual :
 lookup_env Σ.1 name = Some decl ->
 consistent_instance_ext Σ (universes_decl_of_decl decl) instance ->
 comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,universes_decl_of_decl decl) owner marker u0 nrec formal Γ source target ->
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
 pose proof (nested_comparison_abstraction_instance Σ wfΣ name decl instance found consistent owner marker u0 nrec formal Γ source target abstraction) as transported.
 exact (nested_comparison_constructor_instantiated (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
   owner marker (subst_instance instance u0) nrec fresh _ _ _ _ transported _ instantiated
   (nested_constructor_telescope_instance owner source instance shape)
   (List.rev actual) (All_rev _ _ _ absent) v E values result hv hE).
Qed.
Theorem nested_instantiated_comparison_fits {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (conversion_sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 kn md body k cd marker nrec instance actual target T :
 lookup_env Σ kn = Some (InductiveDecl md) -> nth_error body.(ind_ctors) k = Some cd ->
 consistent_instance_ext Σ md.(ind_universes) instance ->
 fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,md.(ind_universes)) (mkInd kn 0) marker (abstract_ind_instance md) nrec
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
 pose proof (nested_declared_comparison_observation (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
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
   comparison_abstract_nested_constructor (convSpec0 typing) (Σ.1,md.(ind_universes)) (mkInd kn 0) marker (abstract_ind_instance md) nrec
     (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) target ×
   (∑ T, typing (Σ.1,md.(ind_universes)) (smash_context [] md.(ind_params)) (nested_constructor_source kn md body cd) T))
   body.(ind_ctors) targets).
Definition nested_comparison_marker_environment v E :=
 nested_marker_env g marker (mkInd kn 0) instance
   (map (subst_instance instance) (firstn nrec (to_extended_list (smash_context [] md.(ind_params)))))
   (subst_env g v (List.rev actual) 0 E).
Theorem nested_instantiated_comparison_values v E indices x :
 satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance (smash_context [] md.(ind_params))) ->
 is_ctor_val g (subst_instance_valuation instance v) md body (map (interp g v E) actual) indices x ↔
 nested_abstracted_constructor_values (nested_comparison_marker_environment v E) v E body
   (map (nested_constructor_instance instance actual) targets)
   (skipn nrec (map (interp g v E) actual) ++ indices) x.
Proof.
 intros hv hE. split.
 - intros [k [values [value fits]]]. pose proof fits as fits_lookup.
   unfold ctor_fits in fits_lookup. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct fits_lookup].
   destruct (All2_nth_error_Some k cd sources found) as [target [target_found [abstraction [T typed]]]].
   exists k. exists values. split; [exact value|]. rw nth_error_map target_found. cbn.
   exact (fstS (nested_instantiated_comparison_fits wfΣ hInj hHeads g conversion_sound
     kn md body k cd marker nrec instance actual target T declared found consistent fresh abstraction typed
     good params_scoped (sources_scoped k cd found) absent count v E values indices hv hE) fits).
 - intros [k [values [value fits]]]. rw nth_error_map in fits.
   destruct (nth_error targets k) as [target|] eqn:found; cbn in fits; [|destruct fits].
   destruct (All2_nth_error_Some_r k target sources found) as [cd [source_found [abstraction [T typed]]]].
   exists k. exists values. split; [exact value|].
   exact (sndS (nested_instantiated_comparison_fits wfΣ hInj hHeads g conversion_sound
     kn md body k cd marker nrec instance actual target T declared source_found consistent fresh abstraction typed
     good params_scoped (sources_scoped k cd source_found) absent count v E values indices hv hE) fits).
Qed.
Theorem nested_instantiated_comparison_container v E indices x :
 md.(ind_npars) = context_assumptions md.(ind_params) ->
 satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance (smash_context [] md.(ind_params))) ->
 x ∈ ind_sem g md body instance v (map (interp g v E) actual ++ indices) ↔
 nested_abstracted_constructor_values (nested_comparison_marker_environment v E) v E body
   (map (nested_constructor_instance instance actual) targets)
   (skipn nrec (map (interp g v E) actual) ++ indices) x.
Proof.
 intros parameters hv hE. pose proof (nested_instantiated_comparison_values v E indices x hv hE) as observed.
 assert (parameter_count : #|map (interp g v E) actual| = md.(ind_npars)) by (rw length_map; congruence).
 split.
 - intro member. exact (fstS observed (ind_sem_elim g md body instance v _ indices x parameter_count member)).
 - intro member. destruct (sndS observed member) as [k [values [value fits]]].
   pose proof (ind_sem_intro g md body k instance v _ indices values parameter_count fits) as node.
   unfold ctor_sem in node. rw -parameter_count skipn_all_app in node.
   exact (transpS (fun y => y ∈ ind_sem g md body instance v (map (interp g v E) actual ++ indices)) (sym value) node).
Qed.
End InstantiatedContainer.
End ModelNestedComparisonAbstraction.
