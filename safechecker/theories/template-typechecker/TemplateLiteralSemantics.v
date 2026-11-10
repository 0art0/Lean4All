(* Distributed under the terms of the MIT license. *)
(** Accepted registration requests give typed interpretations of every binary
    literal. The source environment and constructor evidence are recovered from
    actual checking; callers do not supply a registry certificate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config NatRegistration NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatLiteralView
 PCUICNatLiteralSyntax PCUICNatLiteralTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectEnvCheck
 TemplateDirectLiteralEnvironment.
From Partial Require Import Util Partial.

Definition literal_environment_semantics {cf : checker_flags} {gc : GuardChecker}
 (env : global_env) requests : Prop :=
 forall u Γ key value, requested requests LiteralNat = Some key ->
 wf_local (env,u) Γ ->
 ∥ typing (env,u) Γ (literal_denotation key value) (literal_nat_type key) ∥.

Theorem direct_literal_environment_semantics {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 requests guard check_ind (resources : direct_environment_resources guard check_ind)
 univs retro (valid_univs : on_global_univs univs) raws checked :
 direct_literal_environment requests use_sprop guard check_ind univs retro raws ↦ Some checked ->
 ∥ ∑ ds, wf (mk_global_env univs ds retro) *
   (trans_global_decls ds = Some checked) *
   literal_registry_view (mk_global_env univs ds retro) requests *
   literal_environment_semantics (mk_global_env univs ds retro) requests ∥.
Proof.
 intros accepted.
 destruct (direct_literal_environment_typed_registry requests guard check_ind
   resources univs retro valid_univs raws) as [result [execution good]].
 destruct execution as [ready returned].
 pose proof (proj2 accepted ready) as same. rewrite (returned ready) in same.
 subst result. destruct good as [witness completed].
 destruct witness as [[ds [certificate [represented registry]]]].
 assert (environment : wf (mk_global_env univs ds retro)).
 { split;[constructor;exact valid_univs|exact certificate.1.1.1.1]. }
 constructor. exists ds. split.
 - split;[split;[exact environment|exact certificate.1.1.1.2]|exact registry].
 - intros u Γ key value selected local.
   exact (@registered_literal_denotation_typing cf gc pc pst gcc
     (mk_global_env univs ds retro,u) environment Γ requests key value
     registry selected local).
Qed.

Corollary literal_environment_readback_typing {cf : checker_flags} {gc : GuardChecker}
 env requests (semantics : literal_environment_semantics env requests) u Γ key t value :
 requested requests LiteralNat = Some key -> wf_local (env,u) Γ ->
 literal_readback key t = Some value ->
 ∥ typing (env,u) Γ t (literal_nat_type key) ∥.
Proof.
 intros selected local recognized.
 rewrite <- (literal_readback_exact _ _ _ recognized).
 exact (semantics u Γ key value selected local).
Qed.
