(* Distributed under the terms of the MIT license. *)
(** Universe and actual-argument instantiation of typed source abstraction.
    Only the original declaration supplies typing; the fresh symbolic head is
    interpreted by an alias. Actual arguments must not mention that head. *)
From Stdlib Require Import ssreflect Logic.StrictProp.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICUnivSubstitutionTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTransport.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedAbstraction.
Module ModelNestedInstantiation (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedAbstraction.ModelNestedAbstraction Z C.
Import L.
Set Default Goal Selector "!".
Section Interpretation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (g : genv)
 (conversion_sound : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ g Γ pb t u A).
Theorem nested_declared_abstraction_instantiated name decl owner marker u nrec formal Γ source target T instance actual :
 lookup_env Σ.1 name = Some decl ->
 consistent_instance_ext Σ (universes_decl_of_decl decl) instance ->
 fresh_global marker.(inductive_mind) Σ.1.(declarations) ->
 abstract_nested_constructor Σ owner marker u nrec formal Γ source target ->
 typing (Σ.1,universes_decl_of_decl decl) Γ source T ->
 All (no_ind_occ marker.(inductive_mind)) actual ->
 forall v E, satisfies v (global_ext_constraints Σ) ->
 sat_ctx g v (subst_env g v (List.rev actual) 0 E) (subst_instance instance Γ) ->
 interp g v E (nested_constructor_instance instance actual source) ≡
 interp (nested_marker_env g marker owner (subst_instance instance u)
   (map (subst_instance instance) formal) (subst_env g v (List.rev actual) 0 E)) v E
   (nested_constructor_instance instance actual target).
Proof.
 intros found consistent fresh abstraction typed absent v E hv hE.
 pose proof (typing_subst_instance_decl Σ Γ source T name decl instance wfΣ found typed consistent) as instantiated.
 pose proof (nested_abstraction_instance Σ instance owner marker u nrec formal Γ source target abstraction
   (subst_instance instance Γ)) as transported.
 exact (nested_abstraction_instantiated (Σ:=Σ) wfΣ hInj hHeads g conversion_sound
   owner marker (subst_instance instance u) nrec fresh _ _ _ _ transported _ instantiated
   (List.rev actual) (All_rev _ _ _ absent) v E hv hE).
Qed.
End Interpretation.
End ModelNestedInstantiation.
