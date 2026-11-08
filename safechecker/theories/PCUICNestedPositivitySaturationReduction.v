(* Distributed under the terms of the MIT license. *)
(** Selected positivity reduction preserves full application, including under
    signatures extended with undeclared symbolic heads. Checked declarations
    supply the invariant for unfolding and declaration-derived case contexts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping PCUICGlobalEnv PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySaturation PCUICNestedPositivitySaturationContexts.
Local Open Scope type_scope.
Lemma nested_saturated_expand_lets signature Γ t :
 test_context (nested_head_saturated signature) Γ -> nested_head_saturated signature t ->
 nested_head_saturated signature (expand_lets Γ t).
Proof.
 intros context source. unfold expand_lets,expand_lets_k. apply nested_head_saturated_subst.
 - now rewrite nested_head_saturated_lift.
 - apply All_forallb. now apply nested_extended_subst_saturated.
Qed.
Lemma nested_saturated_subst_context signature values k Γ :
 forallb (nested_head_saturated signature) values -> test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (subst_context values k Γ).
Proof.
 intros replacements source. unfold subst_context. apply nested_fold_context_saturated; [|exact source].
 intros depth t typed. now apply nested_head_saturated_subst.
Qed.
Lemma nested_saturated_fix_subst signature defs :
 forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs ->
 forallb (nested_head_saturated signature) (fix_subst defs).
Proof. intro valid. unfold fix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rewrite valid, IHn. Qed.
Lemma nested_saturated_cofix_subst signature defs :
 forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs ->
 forallb (nested_head_saturated signature) (cofix_subst defs).
Proof. intro valid. unfold cofix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rewrite valid, IHn. Qed.
Lemma nested_saturated_unfold_fix signature defs idx n body :
 forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs ->
 unfold_fix defs idx=Some(n,body) -> nested_head_saturated signature body.
Proof.
 intros valid unfolds. unfold unfold_fix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply nested_head_saturated_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
 - now apply nested_saturated_fix_subst.
Qed.
Lemma nested_saturated_unfold_cofix signature defs idx n body :
 forallb (test_def (nested_head_saturated signature) (nested_head_saturated signature)) defs ->
 unfold_cofix defs idx=Some(n,body) -> nested_head_saturated signature body.
Proof.
 intros valid unfolds. unfold unfold_cofix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply nested_head_saturated_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
 - now apply nested_saturated_cofix_subst.
Qed.
Section Checked.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (signature:nested_head_signature) (models:nested_signature_models Σ signature).
Lemma nested_saturated_iota ind md idecl cd c p args br npar :
 lookup_inductive Σ ind=Some(md,idecl) -> nth_error idecl.(ind_ctors) c=Some cd ->
 forallb (nested_head_saturated signature) p.(pparams) ->
 forallb (nested_head_saturated signature) args -> nested_head_saturated signature br.(bbody) ->
 nested_head_saturated signature (positivity_iota_red ind md cd npar p args br).
Proof.
 intros lookup constructor params arguments body.
 assert (declared:declared_constructor Σ (ind,c) md idecl cd).
 { apply declared_constructor_from_gen. split; [now apply lookup_inductive_declared_gen|exact constructor]. }
 destruct (nested_saturated_declared_constructor_contexts wfΣ signature models _ _ _ _ _ declared) as [parameter_types field_types].
 unfold positivity_iota_red. apply nested_head_saturated_subst.
 - apply nested_saturated_expand_lets; [|exact body].
   unfold pre_case_branch_context_gen,inst_case_context,cstr_branch_context.
   apply nested_saturated_subst_context; [now rewrite forallb_rev|].
   apply nested_instance_context_saturated. now apply nested_expand_context_saturated.
 - rewrite forallb_rev. now apply forallb_skipn.
Qed.
Theorem nested_head_saturated_step Γ t result :
 positivity_step Σ Γ t result -> nested_head_saturated signature t -> nested_head_saturated signature result.
Proof.
 induction 1 as [na sA sB A B na' sA' sB' A' B' b a
 |na sB b B t T
 |c decl body u lookup has_body bodyclosed
 |ci k u args p brs br md idecl cd lookup relevant ctor branch count params closed binders
 |p u pars s defs idx args narg fn unfolds
 |p u pars s args u' arg found
 |defs idx args narg fn fixrel unfolds constructor
 |defs idx pre a suffix a' narg fn fixrel unfolds count step ih
 |na sA sB A B s s' f a
 |ci p s s' c brs md idecl lookup relevant
 |p u pars s0 s s' c
 |defs idx pre a suffix s s' x narg fn fixrel unfolds count harg
 |na sA sB A B head head' a notfix step ih
 |ci p c c' brs md idecl lookup relevant step ih
 |p u pars s c c' step ih]; intro valid.
 - cbn in valid |- *. apply andb_and in valid as [lambda argument]. apply andb_and in lambda as [domain body].
   apply nested_head_saturated_subst; [exact body|]. cbn. now rewrite argument.
 - cbn in valid |- *. apply andb_and in valid as [definition body]. apply andb_and in definition as [value typ].
   apply nested_head_saturated_subst; [exact body|]. cbn. now rewrite value.
 - rewrite nested_head_saturated_instance. eapply nested_saturated_declared_constant; [exact wfΣ|exact models| |exact has_body].
   apply declared_constant_from_gen. exact lookup.
 - cbn in valid. apply andb_and in valid as [main branches].
   apply andb_and in main as [predicate scrutinee]. apply andb_and in predicate as [parameters return_type].
   apply andb_and in scrutinee as [head arguments].
   eapply nested_saturated_iota; try eassumption. exact (nth_error_all branch (forallb_All _ _ branches)).
 - cbn in valid |- *. rewrite nested_head_saturated_spine in valid |- *.
   apply andb_and in valid as [definitions arguments]. cbn in definitions.
   apply andb_and; split; [eapply nested_saturated_unfold_cofix; eassumption|exact arguments].
 - cbn in valid. apply andb_and in valid as [head arguments]. exact (nth_error_all found (forallb_All _ _ arguments)).
 - rewrite nested_head_saturated_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [eapply nested_saturated_unfold_fix; eassumption|exact arguments].
 - rewrite nested_head_saturated_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rewrite forallb_app in arguments |- *. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; auto.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - rewrite nested_head_saturated_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rewrite forallb_app in arguments |- *. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; [|exact suffix_valid].
   rewrite harg in argument. exact argument.
 - cbn in valid |- *. apply andb_and in valid as [head_valid arg_valid]. apply andb_and; split; auto.
 - cbn in valid |- *. repeat (rtoProp; cbn in *; solve_all); intuition auto.
 - cbn in valid |- *. now apply ih.
Qed.
Lemma nested_head_saturated_reduction Γ t result :
 positivity_reduction Σ Γ t result -> nested_head_saturated signature t -> nested_head_saturated signature result.
Proof. induction 1; intro valid; [exact valid|]. apply IHX. eapply nested_head_saturated_step; eassumption. Qed.
End Checked.
