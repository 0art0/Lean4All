(* Distributed under the terms of the MIT license. *)
(** Environment completeness for constant-only inputs, including semantic
    validity transport through every recovered prefix. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICWeakeningEnv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateEnvWalk TemplateEnvCheck TemplateIndCheck
  TemplateBidirectional TemplateEnvUniverses TemplateUnboundedChecker TemplateConstantStability TemplateConstantCompleteness TemplateAnnotationSearch
  TemplateConstantEnvironmentAgreement PCUICUncheckedGuardAnnotations.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition source_constant_prefix (decls : global_declarations) : Type :=
  All (fun entry => match entry.2 with ConstantDecl _ => True | InductiveDecl _ => False end) decls.

Fixpoint erase_constant_prefix (decls : global_declarations) : Ast.Env.global_declarations :=
  match decls with
  | [] => []
  | (kn, ConstantDecl cb) :: tail =>
      (kn, Ast.Env.ConstantDecl (trans_constant_body cb)) :: erase_constant_prefix tail
  | (_, InductiveDecl _) :: tail => erase_constant_prefix tail
  end.

Lemma erase_constant_prefix_only decls : constant_prefix (erase_constant_prefix decls).
Proof.
  induction decls as [|[name [cb|block]] tail IH]; cbn; try exact IH.
  - constructor.
  - constructor; [exact I|exact IH].
Qed.

Lemma constant_resource_completion {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (res : environment_resources cf)
    (Σ : global_env_ext) (wfΣ : ∥ wf Σ ∥) old
    (typed : on_constant_decl (lift_typing typing) Σ old)
    fuel
    (enough : recovery_constant_depth (trans_constant_body old) <= fuel) :
  exists result,
    template_constant_checker (resources_at_fuel res fuel) Σ wfΣ (trans_constant_body old) = Some result /\
    constant_semantic_agreement Σ old result.π1.
Proof.
  destruct wfΣ as [w].
  destruct (env_inj res Σ (sq w)) as [injection] eqn:injection_resource.
  destruct (env_norm res Σ (sq w)) as [normalization] eqn:normalization_resource.
  destruct (env_comparison_injectivity res Σ (sq w)) as [comparison] eqn:comparison_resource.
  destruct (check_constant_typed_fixed w injection normalization comparison (env_guard res Σ)
    old typed)
    as [result [ready agreement]].
  exists result. split; [|exact agreement].
  unfold template_constant_checker. cbn [resources_at_fuel res_inj res_norm res_comparison_injectivity res_guard res_fuel].
  rw injection_resource normalization_resource comparison_resource. exact (ready fuel enough).
Qed.

Section Prefix.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (res : environment_resources cf)
  (accept_guard : forall (Σ : global_env_ext) kind Γ ds, guard kind Σ Γ ds)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (huniv : on_global_univs univs).

Theorem check_constant_declarations_typed_complete source
    (typed : on_global_decls (lift_typing typing) univs retro source)
    (only_constants : source_constant_prefix source) fuel
    (enough : recovery_constant_prefix_depth (erase_constant_prefix source) <= fuel) :
  exists result,
    check_declarations template_adaptation block_readback block_readback_universes
      (template_constant_checker (resources_at_fuel res fuel))
      (template_inductive_checker (resources_at_fuel res fuel))
      univs retro huniv (erase_constant_prefix source) = Some result /\
    ∥ All2 (constant_declaration_agreement (prefix_env univs retro result.π1)) source result.π1 ∥.
Proof.
  revert only_constants fuel enough.
  induction typed as [|source kn decl typed IH head]; intros constants fuel enough.
  - cbn [erase_constant_prefix check_declarations]. eexists. split; [reflexivity|].
    apply sq. constructor.
  - inversion constants as [|entry entries constant_entry tail_constants]; subst.
    destruct decl as [old|block]; [|contradiction].
    change (Nat.max (recovery_constant_depth (trans_constant_body old))
      (recovery_constant_prefix_depth (erase_constant_prefix source)) <= fuel) in enough.
    destruct (IH tail_constants fuel ltac:(lia)) as [[target [target_wf reads]] [tail_run [paired]]].
    pose proof (target_global_wf := prefix_wf univs retro huniv target_wf).
    destruct target_global_wf as [target_global_wf].
    pose proof (transport := (constant_environment_transport_from_recovery univs retro source target
      old.(cst_universes) (huniv, typed) target_global_wf paired accept_guard).1).
    assert (old_typed : on_constant_decl (lift_typing typing)
      (prefix_env univs retro target, old.(cst_universes)) old).
    { apply lift_typing_impl with (1 := on_global_decl_d _ _ _ _ _ _ head).
      intros t A proof. exact (transport [] t A proof). }
    destruct (constant_resource_completion res
      (prefix_env univs retro target, old.(cst_universes))
      (prefix_wf univs retro huniv target_wf) old old_typed fuel ltac:(lia))
      as [[new certificate] [head_run agreement]].
    assert (new_fresh : fresh_global kn target).
    { exact (constant_declaration_agreement_fresh _ _ _ kn paired (kn_fresh _ _ _ _ _ _ head)). }
    destruct certificate as [[new_typed new_readback]].
    pose proof (new_universes := eq_sym (fst (snd (snd new_readback)))).
    change (new.(cst_universes) = old.(cst_universes)) in new_universes.
    destruct (constant_semantic_data_from_agreement _ _ _ agreement) as [data].
    assert (new_global_wf : wf (prefix_env univs retro ((kn, ConstantDecl new) :: target))).
    { split; [exact huniv|]. constructor; [exact target_global_wf.2|].
      refine {| kn_fresh := new_fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
      - cbn. rw new_universes. exact (on_udecl_udecl _ _ _ _ _ _ head).
      - cbn. rw new_universes. exact new_typed. }
    cbn [snoc erase_constant_prefix check_declarations]. rw tail_run.
    unfold check_declaration.
    destruct (fresh_global_dec kn target) as [fresh|clash]; [|contradiction].
    destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.ConstantDecl (trans_constant_body old))))
      as [valid|invalid]; [|exfalso; apply invalid; exact (on_udecl_udecl _ _ _ _ _ _ head)].
    cbn -[template_constant_checker]. rw head_run.
    eexists. split; [reflexivity|]. apply sq.
    constructor.
    + split; [reflexivity|]. split; [exact new_universes|].
      exact (constant_semantic_data_weaken (prefix_env univs retro target)
        (prefix_env univs retro ((kn, ConstantDecl new) :: target)) old new new_global_wf
        (extends_add_global_decl _ (kn, ConstantDecl new)) data).
    + eapply All2_impl; [exact paired|]. intros old_entry new_entry entry_agreement.
      exact (constant_declaration_agreement_weaken (prefix_env univs retro target)
        (prefix_env univs retro ((kn, ConstantDecl new) :: target)) new_global_wf
        (extends_add_global_decl _ (kn, ConstantDecl new)) old_entry new_entry entry_agreement).
Qed.
End Prefix.

Definition erase_constant_environment (Σ : global_env) : Ast.Env.global_env :=
  {| Ast.Env.universes := Σ.(universes);
     Ast.Env.declarations := erase_constant_prefix Σ.(declarations);
     Ast.Env.retroknowledge := Σ.(retroknowledge) |}.

Theorem check_constant_environment_typed_complete {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (res : environment_resources cf) (Σ : global_env) (wfΣ : wf Σ)
    (only_constants : source_constant_prefix Σ.(declarations))
    (accept_guard : forall (Σ : global_env_ext) kind Γ ds, guard kind Σ Γ ds)
    fuel (enough : recovery_constant_prefix_depth
      (erase_constant_prefix Σ.(declarations)) <= fuel) :
  exists result,
    check_template_environment_bounded (resources_at_fuel res fuel)
      (erase_constant_environment Σ) = Some result /\
    ∥ All2 (constant_declaration_agreement result.π1) Σ.(declarations)
      result.π1.(declarations) ∥.
Proof.
  destruct Σ as [univs source retro]. destruct wfΣ as [valid typed].
  unfold check_template_environment_bounded, check_template_env, check_global_env.
  cbn [erase_constant_environment Ast.Env.universes Ast.Env.declarations
    Ast.Env.retroknowledge universes declarations retroknowledge].
  destruct (on_global_univs_dec univs) as [checked_univs|invalid]; [|contradiction].
  destruct (check_constant_declarations_typed_complete res accept_guard univs retro checked_univs
    source typed only_constants fuel enough)
    as [[target [wf_target reads]] [found agreement]].
  rw found. eexists. split; [reflexivity|exact agreement].
Qed.

Theorem check_constant_environment_unbounded_complete {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (res : environment_resources cf) (Σ : global_env) (wfΣ : wf Σ)
    (only_constants : source_constant_prefix Σ.(declarations))
    (accept_guard : forall (Σ : global_env_ext) kind Γ ds, guard kind Σ Γ ds) :
  defined (check_template_environment res (erase_constant_environment Σ)).
Proof.
  destruct (check_constant_environment_typed_complete res Σ wfΣ only_constants accept_guard
    (recovery_constant_prefix_depth (erase_constant_prefix Σ.(declarations))) (Nat.le_refl _))
    as [result [found agreement]].
  exact (check_template_environment_defined res _ _ result found).
Qed.
