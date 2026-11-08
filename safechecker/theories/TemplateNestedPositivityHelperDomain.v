(* Distributed under the terms of the MIT license. *)
(** Exact head-normalization obligations of the uniformity helper. Comparing
    a single argument with a formal variable terminates iff the argument's
    selected raw head reduction is accessible. Recursive-head abstraction
    makes that same call. These equivalences concern actual executable
    domains, not an over-approximation of recursive calls. The raw results
    assume neither typing nor a guard implementation. The typed result
    identifies the corresponding PCUIC head-accessibility obligation using
    existing typing, environment, and injectivity premises. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity
 TemplateNestedPositivityUniform PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Domain.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(u:Instance.t)(arities:list nat).
Let worker:=nested_template_body declarations kn u arities.
Let step:=fun next source=>direct_positivity_reduct declarations source=Some next.
Definition nested_uniform_singleton_pre q : Prop :=
 match q with
 | nt_uniform [] []=>True
 | nt_uniform [_] [Ast.tRel _]=>True
 | _=>False
 end.
Definition nested_uniform_singleton_post q : nested_template_response q -> Prop :=
 match q with
 | nt_uniform (arg::_) _=>fun _=>Acc step arg
 | _=>fun _=>True
 end.
Lemma nested_uniform_singleton_accessible : funind worker nested_uniform_singleton_pre nested_uniform_singleton_post.
Proof.
 intros q pre. destruct q;try contradiction.
 destruct args as[|arg [|arg' args]],parameters as[|expected [|expected' parameters]];
 cbn[nested_uniform_singleton_pre]in pre;try contradiction.
 - exact I.
 - destruct expected;try contradiction.
   cbn[worker nested_template_body nested_template_uniform_body].
   destruct(eqb arg(Ast.tRel n))eqn:same.
   + apply eqb_eq in same. subst arg. split;[exact I|].
     intros result _. constructor. intros next reduced. discriminate reduced.
   + destruct(direct_positivity_reduct declarations arg)as[next|]eqn:reduced.
     * split;[exact I|]. intros result normal. constructor. intros child edge.
       unfold step in edge. rw reduced in edge. injection edge as <-. exact normal.
     * constructor. intros next edge. unfold step in edge. rw reduced in edge. discriminate.
 - destruct expected;contradiction.
Qed.
Theorem nested_uniform_variable_domain_iff arg index:
 defined(template_nested_positivity declarations kn u arities(nt_uniform [arg][Ast.tRel index])) <->
 Acc step arg.
Proof.
 split.
 - intro domain. exact(funind_graph worker nested_uniform_singleton_pre nested_uniform_singleton_post (nt_uniform [arg][Ast.tRel index]) _
     nested_uniform_singleton_accessible I (computational_pfix_graph _ _ domain)).
 - intro normal.
   destruct(nested_template_uniform_total declarations kn u arities [arg][Ast.tRel index]
     ltac:(constructor;[exact normal|constructor]))as[result execution].
   exists result. exact execution.
Qed.
Lemma nested_recursive_abstraction_body owner marker instance arg index
 (absent:template_no_ind_occ owner.(inductive_mind) arg=true):
 worker(nt_abstract owner marker instance 1 [Ast.tRel index]
   (Ast.mkApps(Ast.tInd owner instance)[arg])) =
 nested_template_call(nt_uniform [arg][Ast.tRel index])
   (fun accepted=>o_ret(if accepted then Some(Ast.tInd marker instance)else None)).
Proof.
 cbn[worker nested_template_body Ast.mkApps].
 unfold nested_template_abstraction_body,nested_template_abstraction_shortcut.
 cbn[template_no_ind_occ]. rw !eqb_refl. cbn. rw !eqb_refl absent. reflexivity.
Qed.
Theorem nested_recursive_abstraction_variable_domain_iff owner marker instance arg index
 (absent:template_no_ind_occ owner.(inductive_mind)arg=true):
 defined(template_nested_positivity declarations kn u arities
   (nt_abstract owner marker instance 1 [Ast.tRel index]
     (Ast.mkApps(Ast.tInd owner instance)[arg]))) <-> Acc step arg.
Proof.
 rw -(nested_uniform_variable_domain_iff arg index). split;intros[result execution].
 - apply orec_graph_returns in execution. fold worker in execution. rw(nested_recursive_abstraction_body owner marker instance arg index absent)in execution.
   apply orec_returns_call_inv in execution as[value[called rest]]. exists value. exact called.
 - exists(if result then Some(Ast.tInd marker instance)else None).
   unfold graph. apply orec_returns_graph. fold worker. rw(nested_recursive_abstraction_body owner marker instance arg index absent).
   eapply returns_call;[exact execution|constructor].
Qed.
End Domain.

(** The raw obligation is equivalent to selected head normalization of the
    original typed PCUIC term. Erasure does not remove this proof obligation. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityNormalization TemplateConversionSimulations
 TemplateDirectPositivityReduction PCUICPositivityTypedReduction
 TemplateConversionFoundations TemplateConversionEnvironmentModel.
Import TemplateConversionEnvironment.
Section TypedDomain.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(injectivity:Property1 Σ)(heads:DeclarativeNeutralInjectivity Σ)(hNorm:PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations).
Lemma nested_reduction_accessibility_from_trans Γ t T (typed:typing Σ Γ t T)
 (normal:Acc(fun next source=>direct_positivity_reduct declarations source=Some next)(trans t)):
 Acc(nested_head_descent Σ Γ)t.
Proof.
 remember(trans t)as raw eqn:erased in normal. revert t T typed erased.
 induction normal as[raw children ih]. intros t T typed erased. subst raw.
 destruct(nested_surface_core_typed Γ t T typed) as [U core_typed].
 constructor. intros next[step].
 eapply(ih(trans next));[|exact(positivity_step_typing wfΣ injectivity heads hNorm _ _ _ step _ core_typed).1|reflexivity].
 rw -(template_trans_source_surface_core t).
 exact(direct_positivity_step_trans wfΣ injectivity hNorm view _ _ _ step _ core_typed).
Qed.
Theorem nested_typed_uniform_variable_domain_iff kn u arities Γ t T index
 (typed:typing Σ Γ t T):
 defined(template_nested_positivity declarations kn u arities(nt_uniform [trans t][Ast.tRel index])) <->
 Acc(nested_head_descent Σ Γ)t.
Proof.
 rw nested_uniform_variable_domain_iff. split.
 - exact(nested_reduction_accessibility_from_trans Γ t T typed).
 - intro normal. exact(nested_reduction_accessibility_trans wfΣ injectivity heads hNorm view _ _ normal _ typed).
Qed.
End TypedDomain.
