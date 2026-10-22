(* Distributed under the terms of the MIT license. *)
(** * The guard condition on Template recursive blocks

    The guard of PCUIC recursive blocks is a parameter of the development
    ([GuardChecker] in [PCUICCumulativitySpec]), as [checker_flags]. The
    direct checker works on Template syntax, so this file declares a class of
    decidable guards on Template recursive blocks, seen in a staged Template
    environment, and a class stating that such a guard coincides with the
    PCUIC one along the translation: a PCUIC block is accepted exactly when
    its erasure is. Both are passed as class arguments, [{tgc :
    TemplateGuardChecker}] and [{tgco : TemplateGuardCoincides}]; the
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

(* The Template guard coincides with the PCUIC one along the translation *)
Class TemplateGuardCoincides `{checker_flags} {gc : GuardChecker} {tgc : TemplateGuardChecker} := {
  template_guard_coincides (Σ : global_env_ext) ds is_cofix Γ mfix :
    staged_declarations_translation Σ.1.(declarations) ds ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds is_cofix
      (trans_local Γ) (map template_erased_definition mfix) = true <->
    if is_cofix then cofix_guard Σ Γ mfix /\ wf_cofixpoint Σ mfix
    else fix_guard Σ Γ mfix /\ wf_fixpoint Σ mfix
}.

Section Consequences.
Context {cf : checker_flags} {gc : GuardChecker} {tgc : TemplateGuardChecker}
  {tgco : TemplateGuardCoincides} (Σ : global_env_ext) ds
  (translated : staged_declarations_translation Σ.1.(declarations) ds).

Lemma template_guard_sound :
  direct_recursive_guard_spec (Σ := Σ) (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intros is_cofix Γ mfix _ _ _ accepted.
  exact (proj1 (template_guard_coincides Σ ds is_cofix Γ mfix translated) accepted).
Qed.

Lemma template_guard_complete :
  direct_recursive_guard_complete (Σ := Σ) (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intros is_cofix Γ mfix _ _ _ guarded.
  exact (proj2 (template_guard_coincides Σ ds is_cofix Γ mfix translated) guarded).
Qed.

End Consequences.
