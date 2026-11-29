(* Distributed under the terms of the MIT license. *)
(** Completed production validation yields comparison-based generic certificates
    at each declaration's original prefix. This is a positivity interface, not
    a proof that the emitted mutual declarations already have a set model. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICPrimitiveFree PCUICGlobalEnv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedGeneric TemplateNestedPositivityLinks TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateNestedKernel TemplateDirectKernelEnvironment TemplateDirectInductiveCorrectness PCUICNestedPositivitySpec.
From MetaRocq.SetModel Require Import NestedGenericExpansion NestedTypedGenericBlockChecking.
From Partial Require Import Partial.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition typed_generic_declaration {cf:checker_flags} {gc:GuardChecker}
 univs retro prefix kn d : Type :=
 match d with
 | ConstantDecl _ => unit
 | InductiveDecl md => typed_generic_block_positive
     (mk_global_env univs prefix retro, md.(ind_universes)) kn md
 end.
Fixpoint typed_generic_declarations {cf:checker_flags} {gc:GuardChecker}
 univs retro ds : Type :=
 match ds with
 | [] => unit
 | (kn,d)::prefix => typed_generic_declarations univs retro prefix *
     typed_generic_declaration univs retro prefix kn d
 end.
Section Validation.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 (kernel:direct_kernel_assumptions) univs (retro:Retroknowledge.t) (wu:on_global_univs univs).
Theorem typed_generic_declarations_sound ds
 (checked:on_global_decls (lift_typing typing) univs retro ds) raws
 (translated:trans_global_decls ds=Some raws)
 (registered:retroknowledge_wellformed_env (mk_global_env univs ds retro))
 (accepted:nested_typed_generic_declarations
   {|nested_global_constraints:=univs.2; nested_retroknowledge:=retro|} raws ↦ true) :
 ∥ typed_generic_declarations univs retro ds ∥.
Proof.
 induction checked as [|prefix kn d tail IH head] in raws,translated,registered,accepted |- *.
 - exact (sq tt).
 - change (trans_global_decls ((kn,d)::prefix)=Some raws) in translated.
   cbn [trans_global_decls map map_option_out fst snd] in translated.
   destruct (trans_global_decl kn d) as [raw|] eqn:decl; [|discriminate].
   destruct (map_option_out _) as [rawprefix|] eqn:prefix_erased; [|discriminate].
   injection translated as <-.
   cbn [nested_typed_generic_declarations] in accepted.
   apply nested_partial_bind_inv in accepted as [ok [executed remaining]].
   destruct ok; [|destruct remaining as [domain impossible]; discriminate (impossible domain)].
   assert (registered_prefix:retroknowledge_wellformed_env (mk_global_env univs prefix retro)).
   { intros tag name cd tagged found. exact (registered tag name cd tagged (or_intror found)). }
   destruct (IH rawprefix prefix_erased registered_prefix executed) as [previous].
   destruct d as [cd|md].
   + apply sq. exact (previous,tt).
   + cbn [trans_global_decl] in decl.
     destruct (trans_minductive_body kn md) as [rawmd|] eqn:block; [|discriminate].
     injection decl as <-. destruct head as [fresh udecl universe checked].
     pose (base:=mk_global_env univs prefix retro).
     assert (wfbase:wf base) by exact (box wu,tail).
     assert (staged:wf(arities_env (base,md.(ind_universes)) kn md)).
     { exact (wf_arities_env wu tail (fresh) (universe) (checked)). }
     assert (missing:lookup_env base kn=None).
     { apply fresh_global_iff_lookup_global_None. exact (fresh). }
     destruct (template_nested_typed_generic_checked_block_sound
       (Σ:=(base,md.(ind_universes))) wfbase
       (hretroW:=retroknowledge_wellformed_of_env (base,md.(ind_universes)) registered_prefix)
       kernel kn md staged missing rawprefix prefix_erased
       rawmd (checked) block remaining) as [positive].
     apply sq. exact (previous,positive).
Qed.
End Validation.
Theorem typed_generic_environment_sound {cf:checker_flags} {gc:GuardChecker}
 {gcc:GuardCheckerCorrect} (kernel:direct_kernel_assumptions) Σ raw
 (wellformed:wf Σ) (translated:trans_global_env Σ=Some raw)
 (registered:retroknowledge_wellformed_env Σ)
 (accepted:nested_typed_generic_environment raw ↦ true) :
 ∥ typed_generic_declarations Σ.(universes) Σ.(retroknowledge) Σ.(declarations) ∥.
Proof.
 destruct Σ as [univs ds retro]. destruct wellformed as [wu wd].
 unfold trans_global_env in translated.
 cbn [PE.universes PE.declarations PE.retroknowledge] in translated.
 destruct (trans_global_decls ds) as [raws|] eqn:decls; [|discriminate].
 injection translated as <-.
 exact (typed_generic_declarations_sound kernel univs retro (unbox wu) ds wd raws decls registered accepted).
Qed.
(** The public nested kernel of fully-annotated-syntax enforces nonuniform
    opening through recorded uniform prefixes ([ind_npars_rec]) rather than
    through this generic pass. The generic policy is kept as an explicit
    filter after the public kernel; every environment accepted by the
    composition has the stronger generic certificate in its original prefixes. *)
Definition typed_generic_kernel_environment sprop guard positivity raw :=
 p_bind (nested_kernel_environment sprop guard positivity raw) (fun nested =>
   match nested with
   | None => p_ret None
   | Some checked => p_bind (nested_typed_generic_environment checked)
       (fun accepted => p_ret (if accepted then Some checked else None))
   end).
Lemma typed_generic_kernel_environment_acceptance sprop guard positivity raw checked :
 typed_generic_kernel_environment sprop guard positivity raw ↦ Some checked ->
 (nested_kernel_environment sprop guard positivity raw ↦ Some checked) * (nested_typed_generic_environment checked ↦ true).
Proof.
 intro execution. unfold typed_generic_kernel_environment in execution.
 apply nested_partial_bind_inv in execution as [[nested|] [computed remaining]].
 - apply nested_partial_bind_inv in remaining as [accepted [generic returned]].
   destruct accepted; destruct returned as [domain equal]; specialize (equal domain); cbn in equal.
   + injection equal as <-. now split.
   + discriminate.
 - destruct remaining as [domain equal]. specialize (equal domain). discriminate equal.
Qed.
Theorem nested_kernel_environment_typed_policy {cf:checker_flags} {gc:GuardChecker}
 {gcc:GuardCheckerCorrect} guard (resources:direct_inductive_resources guard)
 positivity (psound:nested_positivity_sound positivity)
 (kernel:direct_kernel_assumptions) raw checked
 (execution:typed_generic_kernel_environment use_sprop guard positivity raw ↦ Some checked) :
 ∥ ∑ Σ, wf Σ * (trans_global_env Σ=Some checked) *
     typed_generic_declarations Σ.(universes) Σ.(retroknowledge) Σ.(declarations) ∥.
Proof.
 apply typed_generic_kernel_environment_acceptance in execution as [nested generic].
 destruct (nested_kernel_environment_sound guard resources positivity psound raw checked nested)
   as [[Σ [[wellformed [translated]] [registered]]]].
 destruct (typed_generic_environment_sound kernel Σ checked wellformed translated registered generic)
   as [positive].
 apply sq. exists Σ. exact ((wellformed,translated),positive).
Qed.
