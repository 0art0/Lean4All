(* Distributed under the terms of the MIT license. *)
(** * The guard condition on Template recursive blocks

    The guard of PCUIC recursive blocks is a parameter of the development
    ([GuardChecker] in [PCUICGuard]), as [checker_flags]. The
    direct checker works on Template syntax, so this file declares a class of
    decidable guards on Template recursive blocks, seen in a staged Template
    environment, and a class stating that such a guard coincides with the
    PCUIC one along the translation: a PCUIC block is accepted exactly when
    its erasure is. Both are passed as class arguments, [{tgc :
    TemplateGuardChecker}] and [{tgco : TemplateGuardCoincide}]; the
    coincidence is a hypothesis of the theorems that use it.

    As in the kernel's own guard check, acceptance covers the recursive
    argument of each definition ([wf_fixpoint], [wf_cofixpoint]) as well as
    termination or productivity. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateStagedEnvironment
  TemplateDirectInductiveCheck TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers.
Set Default Goal Selector "!".

(* A guard checker on Template recursive blocks, a parameter as [checker_flags] *)
Class TemplateGuardChecker := { template_guard : direct_staged_guard }.

(** Fix and CoFix correspondence can be supplied independently. Each retains
    the same translation hypothesis and recursive-block well-formedness check. *)
Record TemplateFixGuardCoincide `{checker_flags} {gc : GuardChecker} {tgc : TemplateGuardChecker} := {
  template_fix_guard_coincides (Σ : global_env_ext) ds Γ mfix :
    staged_declarations_translation Σ.1.(declarations) ds ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false
      (trans_local Γ) (map template_erased_definition mfix) = true <->
    fix_guard Σ Γ mfix /\ wf_fixpoint Σ mfix
}.

Record TemplateCofixGuardCoincide `{checker_flags} {gc : GuardChecker} {tgc : TemplateGuardChecker} := {
  template_cofix_guard_coincides (Σ : global_env_ext) ds Γ mfix :
    staged_declarations_translation Σ.1.(declarations) ds ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds true
      (trans_local Γ) (map template_erased_definition mfix) = true <->
    cofix_guard Σ Γ mfix /\ wf_cofixpoint Σ mfix
}.

(** The public correspondence packages evidence for both kinds. *)
Class TemplateGuardCoincide `{checker_flags} {gc : GuardChecker} {tgc : TemplateGuardChecker} := {
  template_fix_guard_coincide : TemplateFixGuardCoincide;
  template_cofix_guard_coincide : TemplateCofixGuardCoincide
}.

(** Preserve the combined interface used by checker soundness and completeness. *)
Lemma template_guard_coincides `{checker_flags} {gc : GuardChecker} {tgc : TemplateGuardChecker}
    {tgco : TemplateGuardCoincide} (Σ : global_env_ext) ds is_cofix Γ mfix :
  staged_declarations_translation Σ.1.(declarations) ds ->
  template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds is_cofix
    (trans_local Γ) (map template_erased_definition mfix) = true <->
  if is_cofix then cofix_guard Σ Γ mfix /\ wf_cofixpoint Σ mfix
  else fix_guard Σ Γ mfix /\ wf_fixpoint Σ mfix.
Proof.
  destruct is_cofix.
  - exact (@template_cofix_guard_coincides H gc tgc
      (@template_cofix_guard_coincide H gc tgc tgco) Σ ds Γ mfix).
  - exact (@template_fix_guard_coincides H gc tgc
      (@template_fix_guard_coincide H gc tgc tgco) Σ ds Γ mfix).
Qed.

(* A guard with obligations vouches for their typing: an accepted block of
   fixpoints whose definitions are typed has typed obligations, the premise
   [type_Fix] adds to the guard. *)
Class TemplateGuardObligations `{checker_flags} {gc : GuardChecker} {tgc : TemplateGuardChecker} := {
  template_guard_obligations (Σ : global_env_ext) ds Γ mfix :
    staged_declarations_translation Σ.1.(declarations) ds ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false
      (trans_local Γ) (map template_erased_definition mfix) = true ->
    ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ∥
}.

(* A guard without obligations satisfies it whatever the Template guard. *)
Lemma template_guard_obligations_none {cf : checker_flags} {gc : GuardChecker}
    {tgc : TemplateGuardChecker} :
  (forall Σ mfix, guard_obligations Σ mfix = []) -> TemplateGuardObligations.
Proof. intros h. constructor. intros. rewrite h. constructor. constructor. Qed.

Section Consequences.
Context {cf : checker_flags} {gc : GuardChecker} {tgc : TemplateGuardChecker}
  {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations} (Σ : global_env_ext) ds
  (translated : staged_declarations_translation Σ.1.(declarations) ds).

Lemma template_guard_sound :
  direct_recursive_guard_spec (Σ := Σ) (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intros is_cofix Γ mfix wfΓ types bodies accepted.
  pose proof (guarded := proj1 (template_guard_coincides Σ ds is_cofix Γ mfix translated) accepted).
  destruct is_cofix; [exact guarded|].
  destruct guarded as [guarded wellformed]. split; [exact guarded|]. split; [exact wellformed|].
  exact (template_guard_obligations Σ ds Γ mfix translated wfΓ types bodies accepted).
Qed.

Lemma template_guard_complete :
  direct_recursive_guard_complete (Σ := Σ) (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intros is_cofix Γ mfix _ _ _ guarded.
  exact (proj2 (template_guard_coincides Σ ds is_cofix Γ mfix translated) guarded).
Qed.

End Consequences.
