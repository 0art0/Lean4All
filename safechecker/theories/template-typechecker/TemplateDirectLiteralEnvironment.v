(* Distributed under the terms of the MIT license. *)
(** Explicit Nat/Bool requests for the direct environment checker. Only
    completed inductive-worker results are validated. Ordinary checker
    resources suffice; these adapters add no typing assumptions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICNatLiteralView.
From MetaRocq.Template Require Import TemplateNatRegistration TemplateLiteralValidation.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICNatRegistrationBridge PCUICNatLiteralViewBridge.
From MetaRocq.SafeChecker Require Import TemplateDirectEnvCheck TemplateDirectDeclarationCheck.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.

Definition direct_literal_environment requests sprop guard check_ind univs retro raws :=
 literal_validate_walk requests
   (direct_global_declarations sprop guard
     (literal_validate_worker requests check_ind) univs retro) raws.

Lemma literal_worker_correct {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable} requests check_ind :
 direct_inductive_correct check_ind ->
 direct_inductive_correct (literal_validate_worker requests check_ind).
Proof.
 intros correct Σ decls wf translated key raw univs.
 destruct (correct Σ decls wf translated key raw univs) as [result [execution good]].
 exists (literal_validate_declaration requests key result). split.
 - apply literal_result_map_spec. exists result;split;[exact execution|reflexivity].
 - destruct result as [md|];[|exact I].
   cbn [literal_validate_declaration]. destruct (template_literal_declarationb requests key md);[exact good|exact I].
Qed.

Lemma literal_environment_resources {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable} requests guard check_ind :
 direct_environment_resources guard check_ind ->
 direct_environment_resources guard (literal_validate_worker requests check_ind).
Proof.
 intros [injectivity normalization comparison guarding inductives].
 constructor;try assumption. now apply literal_worker_correct.
Qed.

Theorem direct_literal_environment_correct {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} requests guard check_ind
 (resources : direct_environment_resources guard check_ind) univs retro
 (valid_univs : on_global_univs univs) raws :
 exists result, direct_literal_environment requests use_sprop guard check_ind univs retro raws ↦ result /\
 match result with
 | None => True
 | Some checked =>
   (∥ ∑ ds, on_global_decls (lift_typing typing) univs retro ds *
     (trans_global_decls ds = Some checked) *
     direct_declarations_adaptation raws checked *
     retroknowledge_wellformed_env (mk_global_env univs ds retro) *
     surface_inductives (mk_global_env univs ds retro) ∥) /\
   template_literal_completed checked requests
 end.
Proof.
 destruct (direct_global_declarations_correct guard
   (literal_validate_worker requests check_ind)
   (literal_environment_resources _ _ _ resources) univs retro valid_univs raws)
   as [result [execution good]].
 exists (literal_validate_environment requests result). split.
 - apply literal_result_map_spec. exists result;split;[exact execution|reflexivity].
 - destruct result as [ds|];[|exact I]. cbn [literal_validate_environment].
   destruct (template_literal_requestsb ds requests) eqn:valid;[|exact I].
   split;[exact good|now apply template_literal_requests_spec].
Qed.

(** The PCUIC witness is well typed, and every accepted request is linked to
    its actual PCUIC declaration. Erased lifts are retained through that
    declaration rather than guessed from the raw constructor shape. *)
Theorem direct_literal_environment_typed_registry {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} requests guard check_ind
 (resources : direct_environment_resources guard check_ind) univs retro
 (valid_univs : on_global_univs univs) raws :
 exists result, direct_literal_environment requests use_sprop guard check_ind univs retro raws ↦ result /\
 match result with
 | None => True
 | Some checked =>
   (∥ ∑ ds, (on_global_decls (lift_typing typing) univs retro ds *
     (trans_global_decls ds = Some checked) *
     direct_declarations_adaptation raws checked *
     retroknowledge_wellformed_env (mk_global_env univs ds retro) *
     surface_inductives (mk_global_env univs ds retro)) *
     (erased_literal_registry (mk_global_env univs ds retro) requests *
      literal_registry_view (mk_global_env univs ds retro) requests) ∥) /\
   template_literal_completed checked requests
 end.
Proof.
 destruct (direct_literal_environment_correct requests guard check_ind resources
   univs retro valid_univs raws) as [result [execution good]].
 exists result;split;[exact execution|]. destruct result as [checked|];[|exact I].
 destruct good as [witness completed]. split;[|exact completed].
 destruct witness as [[ds certificate]]. apply sq. exists ds;split;[exact certificate|].
 assert (represented : erased_literal_registry (mk_global_env univs ds retro) requests).
 { eapply represented_literal_registry;[|exact completed]. exact certificate.1.1.1.2. }
 split;[exact represented|].
 pose (Σ := (mk_global_env univs ds retro, Monomorphic_ctx) : global_env_ext).
 assert (wfΣ : wf Σ) by exact (box valid_univs, certificate.1.1.1.1).
 destruct (resources.(direct_env_normalization) _ wfΣ) as [hNorm].
 destruct (resources.(direct_env_injectivity) _ wfΣ) as [hInj].
 apply (represented_literal_registry_views _ requests).
 - intros key md found. exact (literal_recovery_guard_typed wfΣ hNorm hInj key md found).
 - exact represented.
Qed.
