(* Distributed under the terms of the MIT license. *)
(** Interpretation of a complete, typed original abstraction source. The
    symbolic target is interpreted by a fresh-marker alias, not assumed typed. *)
From Stdlib Require Import ssreflect ssrbool Logic.StrictProp.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedMarker.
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
 All (fun t => ∑ A, typing Σ Γ t A) args.
Proof. induction 1; [constructor|constructor; [now exists t|assumption]|assumption]. Qed.
Lemma nested_ind_arguments_typed Γ ind ui args T : typing Σ Γ (tInd ind ui args) T ->
 All (fun t => ∑ A, typing Σ Γ t A) args.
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
     cbn in absent_marker. apply andb_prop in absent_marker as [_ all]. now apply forallb_All.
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
 T (typed : typing Σ Γ source T) s :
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
 typing Σ Γ source T ->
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
