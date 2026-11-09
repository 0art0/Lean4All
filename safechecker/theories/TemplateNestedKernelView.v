(* Distributed under the terms of the MIT license. *)
(** Successful nested checks are related to their input as ordinary checks
    are ([kernel_env_rel], note 74).
    Only the acceptance predicate for positivity changes. No termination
    hypothesis is needed to invert an accepted partial execution. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateKernelView TemplateNestedKernelEnvironment
  TemplateNestedInductiveCheck TemplateDirectInductiveCheck TemplateDirectEnvCheck
  TemplateDirectArityCheck TemplateDirectCheck TemplateStagedEnvironment
  TemplateGuardSpecification TemplateEnvUniverses.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma nested_kernel_inductive_bodies_inv positivity ds prefix levels constraints valid_sort guard kn signature rawmd i
    bodies raws checked :
  nested_inductive_bodies positivity ds prefix levels constraints valid_sort guard kn signature rawmd i bodies raws ↦ Some checked ->
  checked = kernel_bodies_view ds (direct_instanceb levels constraints) kn
    #|signature.(signature_bodies)| #|signature.(signature_params)|
    (Instance.of_level_instance (abstract_instance signature.(signature_universes))) bodies raws.
Proof.
  induction bodies as [|body bodies ih] in i, raws, checked |- *; destruct raws as [|raw raws];
    cbn [nested_inductive_bodies kernel_bodies_view]; intros h;
    try kernel_none.
  - apply kernel_ret_inv in h. now injection h as <-.
  - apply kernel_direct_bind_inv in h as [one [hone h]].
    apply kernel_direct_bind_inv in h as [rest [hrest h]].
    apply kernel_ret_inv in h. injection h as <-. f_equal; [|exact (ih _ _ _ hrest)].
    unfold nested_inductive_body in hone.
    apply kernel_direct_bind_inv in hone as [datas [hdatas hone]].
    unfold nested_finish_constructor_checks in hone.
    apply kernel_bind_inv in hone as [positive [_ hone]].
    unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in hone.
    destruct (_ && _ && _); [|kernel_none].
    apply kernel_ret_inv in hone. injection hone as <-.
    unfold direct_finished_body, kernel_body_view. f_equal.
    exact (kernel_staged_constructors_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdatas).
Qed.

Lemma nested_kernel_inductive_inv sprop guard positivity (env : Ast.Env.global_env_ext) kn raw checked :
  nested_inductive sprop guard positivity env kn raw ↦ Some checked ->
  checked = kernel_inductive_view env.1.(Ast.Env.universes) env.1.(Ast.Env.declarations) kn raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof.
  unfold nested_inductive. cbv zeta.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. intros h.
  apply kernel_direct_bind_inv in h as [signature [hsignature h]].
  apply kernel_arities_inv in hsignature as [-> hok].
  apply kernel_direct_bind_inv in h as [bodies [hbodies h]].
  rw nested_prepared_inductive_bodies_prepare in hbodies.
  apply kernel_ret_inv in h. injection h as <-.
  apply (nested_kernel_inductive_bodies_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _) in hbodies as ->. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declaration_inv sprop guard iguard positivity univs retro decls kn raw d :
  direct_global_declaration sprop guard (nested_inductive sprop iguard positivity) univs retro decls kn raw ↦ Some d ->
  kernel_decl_rel univs retro decls kn raw d /\ kernel_decl_ok raw.
Proof.
  unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). intros h.
  destruct (direct_freshb _ _); [|kernel_none].
  destruct (on_udecl_dec _ _); [|kernel_none].
  destruct raw as [c|m].
  - unfold kernel_decl_rel. cbn [kernel_decl_view]. destruct (direct_registered_tags retro kn) eqn:tags.
    + apply kernel_direct_bind_inv in h as [c' [hc h]].
      apply kernel_ret_inv in h. injection h as <-. split; [|exact I].
      apply kernel_constant_check_inv in hc as [->|[b [B [plan [quot [body [hplan ->]]]]]]].
      * left. reflexivity.
      * right. eexists c, _. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
        exists b, B, plan. split; [exact quot|split; [exact body|split; [exact hplan|reflexivity]]].
    + destruct forallb; [|kernel_none].
      apply kernel_ret_inv in h. injection h as <-. split; [left; reflexivity|exact I].
  - apply kernel_direct_bind_inv in h as [checked [hchecked h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_inductive_inv in hchecked as [-> hok]. split; [left; reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declarations_inv sprop guard iguard positivity univs retro raws ds :
  direct_global_declarations sprop guard (nested_inductive sprop iguard positivity) univs retro raws ↦ Some ds ->
  kernel_decls_rel univs retro raws ds /\ Forall (fun kd => kernel_decl_ok kd.2) raws.
Proof.
  induction raws as [|[kn raw] rest ih] in ds |- *; cbn [direct_global_declarations].
  - intros h. apply kernel_ret_inv in h. injection h as <-. split; constructor.
  - intros h. apply kernel_direct_bind_inv in h as [decls [hdecls h]].
    apply ih in hdecls as [hrel hok].
    apply kernel_direct_bind_inv in h as [d [hd h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_global_declaration_inv in hd as [hd hdok]. split; constructor; assumption.
Qed.

Lemma nested_kernel_environment_inv sprop guard positivity raw Σt :
  nested_kernel_environment sprop guard positivity raw ↦ Some Σt -> kernel_env_rel raw Σt /\ kernel_env_ok raw.
Proof.
  unfold nested_kernel_environment, direct_global_environment. intros h.
  destruct (on_global_univs_dec _); [|kernel_none].
  apply kernel_direct_bind_inv in h as [ds [hds h]].
  apply kernel_ret_inv in h. injection h as <-.
  apply nested_kernel_global_declarations_inv in hds as [hrel hok].
  split; [split; [reflexivity|split; [reflexivity|exact hrel]]|exact hok].
Qed.


Theorem run_template_nested_kernel_environment_view {tgc : TemplateGuardChecker}
    sprop raw checked :
  run_template_nested_kernel_environment sprop raw ↦ Some checked ->
  kernel_env_rel raw checked /\ kernel_env_ok raw.
Proof. apply nested_kernel_environment_inv. Qed.
