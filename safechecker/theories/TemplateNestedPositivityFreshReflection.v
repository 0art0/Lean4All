(* Distributed under the terms of the MIT license. *)
(** A marker absent from a completely translated prefix is also absent from
    every well-typed source term and declared constant body in that prefix. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateNestedPositivity TemplateNestedPositivityFresh PCUICNestedPositivityFreshness.
From Partial Require Import Util Partial PFix.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateConversionEnvironment.

Lemma nested_translated_fresh ds raw name
 (translated : trans_global_decls ds = Some raw)
 (missing : template_lookup raw name = None) : lookup_global ds name = None.
Proof.
 destruct (lookup_global ds name) as [decl|] eqn:selected; [|reflexivity].
 destruct (template_lookup_translated_some _ _ _ _ translated selected) as [other [_ present]].
 rewrite missing in present. discriminate.
Qed.

Section FreshReflection.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
 (wfΣ : wf Σ) (declarations : Ast.Env.global_declarations)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma nested_template_fresh_source_missing kn u arities candidate heads args sources name
 (execution : graph (nested_template_body declarations kn u arities)
   (nt_fresh candidate heads args sources) name) : lookup_env Σ name = None.
Proof.
 pose proof (nested_template_fresh_sound _ _ _ _ _ _ _ _ _ execution) as fresh.
 unfold nested_template_freshb in fresh.
 destruct (template_lookup declarations name) eqn:missing; [cbn in fresh; discriminate|].
 eapply nested_translated_fresh; eassumption.
Qed.

Theorem nested_template_marker_absent_typed kn u arities candidate heads args sources name
 (execution : graph (nested_template_body declarations kn u arities)
   (nt_fresh candidate heads args sources) name) Γ t T (typed : typing Σ Γ t T) :
 no_ind_occ name t.
Proof.
 eapply typing_undeclared_inductive_absent; [exact wfΣ| |exact typed].
 eapply nested_template_fresh_source_missing. exact execution.
Qed.

Theorem nested_template_marker_absent_constant {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 kn u arities candidate heads args sources name
 (execution : graph (nested_template_body declarations kn u arities)
   (nt_fresh candidate heads args sources) name) c d b
 (declared : declared_constant Σ c d) (body : d.(cst_body) = Some b) : no_ind_occ name b.
Proof.
 eapply declared_constant_body_fresh_absent; [exact wfΣ| |exact declared|exact body].
 apply fresh_global_iff_lookup_global_None.
 eapply nested_template_fresh_source_missing. exact execution.
Qed.
End FreshReflection.
