(* Distributed under the terms of the MIT license. *)
(** Structural stability of positivity with declaration-source uniformity.
    Completed constructor metadata must preserve the staged arity signature,
    including the recorded recursive parameter count. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Export PCUICUniformParameters.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGuardSpecification
 PCUICWeakeningEnvTyp PCUICWeakeningEnv.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma uniform_lookup_agree_cons (Σ Σ' : global_env) name declaration :
 positivity_lookup_agree Σ Σ' ->
 positivity_lookup_agree (add_global_decl Σ (name, declaration))
   (add_global_decl Σ' (name, declaration)).
Proof.
 intros [universes lookup members retro]. constructor.
 - exact universes.
 - intros c d. change
     ((if c == name then Some declaration else lookup_env Σ c) = Some d ->
      (if c == name then Some declaration else lookup_env Σ' c) = Some d).
   destruct (c == name); [exact (fun same => same)|exact (lookup c d)].
 - intros d [same|present].
   + left. exact same.
   + right. now apply members.
 - exact retro.
Qed.

#[export] Instance uniform_comparison_positivity_stable
 {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
 @PositivityStable (uniform_comparison_positivity_criterion (cumulSpec0 typing)).
Proof.
 constructor.
 - intros Σ Σ' φ kn md i T agreement [positive uniform]. split.
   + exact (@positive_constructor_weaken
       (comparison_positivity_criterion (cumulSpec0 typing))
       comparison_positivity_stable Σ Σ' φ kn md i T agreement positive).
   + eapply constructor_uniform_impl; [| |exact uniform].
     * intros Γ pb t u A compared.
       eapply (weakening_env_cumulSpec0_lookup _ _ _ _ _ _ compared).
       now apply uniform_lookup_agree_cons.
     * intros Γ t u reduced.
       eapply positivity_reduction_lookup; [|exact reduced].
       now apply uniform_lookup_agree_cons.
 - intros Σ kn source target i T universes arities signature [positive uniform]. split.
   + eapply comparison_positive_constructor_block_transport; eassumption.
   + eapply constructor_uniform_arities; eassumption.
Qed.
