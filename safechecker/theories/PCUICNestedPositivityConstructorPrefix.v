(* Distributed under the terms of the MIT license. *)
(** Recover the actual prefix in which a container was checked, including its
    fresh name and well-formed staged arities. Original constructor sources are
    typed there before completion. Selected source reductions preserve owner
    absence and yield residual abstraction witnesses whose outputs reduce from
    the previous outputs. The ResidualInstantiation companion composes this with
    declaration completion and actual parameters; normalization under binders
    remains separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
 PCUICNestedPositivity PCUICGuardSpecification PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySourceTyping
 PCUICPositivityStaged PCUICNestedPositivityAbsenceReduction PCUICPositivityReduce
 PCUICPositivityDeterminism PCUICPositivityTypedReduction.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Prefix.
Context {cf:checker_flags} {gc:GuardChecker}.
Lemma nested_lookup_checking_prefix (Σ:global_env) name declaration
 (checked:wf Σ) (found:lookup_env Σ name=Some declaration) :
 ∑ prefix:global_env,
 wf_ext(prefix,universes_decl_of_decl declaration) *
 ((lookup_env prefix name=None) *
 (strictly_extends_decls prefix Σ *
 on_global_decl (lift_typing typing)
   (prefix,universes_decl_of_decl declaration) name declaration)).
Proof.
 destruct Σ as [univs declarations retro]. destruct checked as [universes checked]. cbn in universes,checked.
 revert found. induction checked as [|decls kn decl checked ih data]; cbn; intros found; [discriminate|].
 destruct(eqb_specT name kn) as [same|other].
 - subst name. injection found as same. subst declaration.
   exists(mk_global_env univs decls retro). split.
   + split; [exact(universes,checked)|exact (box (on_udecl_udecl _ _ _ _ _ _ data))].
   + split.
     * apply fresh_global_iff_lookup_global_None. exact (kn_fresh _ _ _ _ _ _ data).
     * split.
       -- split; cbn; auto. exists [(kn,decl)]. reflexivity.
       -- exact (on_global_decl_d _ _ _ _ _ _ data).
 - destruct(ih found) as [prefix [valid [fresh [extension formed]]]].
   exists prefix. split; [exact valid|]. split; [exact fresh|]. split; [|exact formed].
   destruct extension as [same_universes [suffix same_declarations] same_retro].
   split; cbn in *; auto. exists((kn,decl)::suffix). cbn. now rw same_declarations.
Qed.
End Prefix.

Section Sources.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}.
Lemma nested_checking_prefix_sources (prefix:global_env) name md body
 (valid:wf_ext(prefix,md.(ind_universes)))
 (fresh:lookup_env prefix name=None)
 (formed:on_inductive (lift_typing typing) (prefix,md.(ind_universes)) name md)
 (selected:nth_error md.(ind_bodies) 0=Some body) :
 wf(arities_env (prefix,md.(ind_universes)) name md) *
 All(fun cd=>∑ T, typing (arities_env (prefix,md.(ind_universes)) name md)
   (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) T)
 body.(ind_ctors).
Proof.
 assert(staged:wf(arities_env (prefix,md.(ind_universes)) name md)).
 { destruct prefix as [univs declarations retro]. destruct valid as [[[universes] declarations_valid] [legal]].
   eapply wf_arities_env; try eassumption.
   now apply fresh_global_iff_lookup_global_None. }
 split; [exact staged|].
 pose proof(Alli_nth_error _ _ _ _ _ _ formed.(onInductives) selected) as checked_body.
 eapply All2_All_left; [exact checked_body.(onConstructors)|].
 intros cd sorts checked. destruct checked.(on_ctype) as [_ [s [typed _]]].
 rw checked.(cstr_eq) in typed.
 destruct(it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [T tail].
 exists(expand_lets md.(ind_params) T).
 pose proof(nested_expand_lets_typed (wfΣ:=staged) md.(ind_params) [] _ _ tail) as expanded.
 rw /app_context app_nil_r in expanded. exact expanded.
Qed.

Theorem nested_declared_constructor_sources_prefix (Σ:global_env) name md body
 (valid:wf Σ) (declared:declared_inductive Σ (mkInd name 0) md body) :
 ∑ prefix:global_env,
 wf_ext(prefix,md.(ind_universes)) *
 ((lookup_env prefix name=None) *
 (strictly_extends_decls prefix Σ *
 (wf(arities_env (prefix,md.(ind_universes)) name md) *
 All(fun cd=>∑ T, typing (arities_env (prefix,md.(ind_universes)) name md)
   (smash_context [] md.(ind_params)) (nested_constructor_source name md body cd) T)
 body.(ind_ctors)))).
Proof.
 destruct declared as [mind selected].
 assert(found:lookup_env Σ name=Some(InductiveDecl md)).
 { exact (declared_minductive_to_gen (wfΣ:=valid) mind). }
 destruct(nested_lookup_checking_prefix Σ name (InductiveDecl md) valid found)
   as [prefix [valid_prefix [fresh [extension formed]]]].
 exists prefix. split; [exact valid_prefix|]. split; [exact fresh|]. split; [exact extension|].
 exact(nested_checking_prefix_sources prefix name md body valid_prefix fresh formed selected).
Qed.
End Sources.

Section Absence.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (valid:wf Σ) name md
 (fresh:lookup_env Σ name=None) (staged:wf(arities_env Σ name md)).
Lemma nested_original_owner_absent_step Γ source target T
 (typed:typing (arities_env Σ name md) Γ source T)
 (step:positivity_step (arities_env Σ name md) Γ source target)
 (absent:no_ind_occ name source) : no_ind_occ name target.
Proof.
 eapply nested_no_ind_occ_step; [exact valid|exact fresh| |exact absent].
 exact(positivity_step_prefix staged (arities_positivity_prefix Σ name md) Γ source target step T typed).
Qed.
Lemma nested_original_owner_absent_reduction (injectivity:Property1(arities_env Σ name md)) (heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (normalization:C.DeepNormalizationIn(arities_env Σ name md)) Γ source target T
 (typed:typing (arities_env Σ name md) Γ source T)
 (reduced:positivity_reduction (arities_env Σ name md) Γ source target)
 (absent:no_ind_occ name source) : no_ind_occ name target.
Proof.
 eapply nested_no_ind_occ_reduction; [exact valid|exact fresh| |exact absent].
 exact(positivity_reduction_prefix staged (arities_positivity_prefix Σ name md)
   injectivity heads normalization Γ source target reduced T typed).
Qed.
End Absence.

Section AbstractionReduction.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (valid:wf Σ) name md
 (fresh:lookup_env Σ name=None) (staged:wf(arities_env Σ name md))
 (marker:inductive) (u:Instance.t) (nrec:nat).
Theorem nested_original_abstraction_step : forall parameters Γ source output,
 abstract_nested_constructor (arities_env Σ name md) (mkInd name 0) marker u nrec parameters Γ source output ->
 forall T, typing (arities_env Σ name md) Γ source T ->
 forall target, positivity_step (arities_env Σ name md) Γ source target ->
 ∑ result,
 positivity_reduction (arities_env Σ name md) Γ output result *
 abstract_nested_constructor (arities_env Σ name md) (mkInd name 0) marker u nrec parameters Γ target result.
Proof.
 fix preserve 5. intros parameters Γ source output abstraction T typed target step.
 destruct abstraction as [parameters Γ source absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sA sB A B A' B' domain body
 |parameters Γ na sA sB A B b A' b' domain body
 |parameters Γ source middle output reduction rest
 |parameters Γ s s' A A' inner].
 - exists target. split.
   + eapply pos_red_step; [exact step|apply pos_red_refl].
   + apply anc_closed. exact(nested_original_owner_absent_step valid name md fresh staged Γ source target T typed step absent).
 - exfalso. exact(@step_shape _ Γ _ _ step).
 - exfalso. exact(@step_shape _ Γ _ _ step).
 - exfalso. exact(@step_shape _ Γ _ _ step).
 - exfalso. exact(@step_shape _ Γ _ _ step).
 - change(positivity_reduction (arities_env Σ name md) Γ source middle) in reduction.
   destruct reduction as [source|source middle terminal first rest_steps].
   + exact(preserve _ _ _ _ rest T typed target step).
   + assert(same:middle=target) by (eapply positivity_step_deterministic; eassumption).
     subst target. exists output. split; [apply pos_red_refl|].
     eapply anc_reduction; [exact rest_steps|exact rest].
 - exfalso. exact(@step_shape _ Γ _ _ step).
Qed.

Theorem nested_original_abstraction_reduction (injectivity:Property1(arities_env Σ name md))
 (heads:DeclarativeNeutralInjectivity(arities_env Σ name md))
 (normalization:C.DeepNormalizationIn(arities_env Σ name md))
 Γ source target (steps:positivity_reduction (arities_env Σ name md) Γ source target) :
 forall parameters output,
 abstract_nested_constructor (arities_env Σ name md) (mkInd name 0) marker u nrec parameters Γ source output ->
 forall T, typing (arities_env Σ name md) Γ source T ->
 ∑ result,
 positivity_reduction (arities_env Σ name md) Γ output result *
 abstract_nested_constructor (arities_env Σ name md) (mkInd name 0) marker u nrec parameters Γ target result.
Proof.
 induction steps as [source|source middle target step steps ih]; intros parameters output abstraction T typed.
 - exists output. split; [apply pos_red_refl|exact abstraction].
 - destruct(nested_original_abstraction_step parameters Γ source output abstraction T typed middle step)
     as [next [output_steps residual]].
   pose proof(positivity_step_typing staged injectivity heads normalization Γ source middle step T typed).1 as next_typed.
   destruct(ih parameters next residual T next_typed) as [result [remaining final]].
   exists result. split; [|exact final].
   assert(compose:forall a b c, positivity_reduction (arities_env Σ name md) Γ a b ->
     positivity_reduction (arities_env Σ name md) Γ b c -> positivity_reduction (arities_env Σ name md) Γ a c).
   { intros a b c first. induction first; intro last; [exact last|].
     eapply pos_red_step; [exact p|now apply IHfirst]. }
   exact(compose _ _ _ output_steps remaining).
Qed.
End AbstractionReduction.
