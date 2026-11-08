(* Distributed under the terms of the MIT license. *)
(** Selected reduction preserves recursive-block absence in symbolic terms.
    Declaration well-formedness supplies the facts needed by unfolding and iota;
    no typing judgment for the reduced term is assumed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping PCUICGlobalEnv PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICNestedPositivityMarkerContexts PCUICNestedPositivityFreshness PCUICPositivitySkeleton.
Local Open Scope type_scope.
Lemma nested_absent_spine name t args :
 no_ind_occ name (mkApps t args) = (no_ind_occ name t && forallb (fun a => no_ind_occ name a.(aa_arg)) args).
Proof.
 induction args in t |- *; cbn; [now rewrite andb_true_r|]. rewrite IHargs. cbn. now rewrite andb_assoc.
Qed.
Lemma nested_absent_expand_lets name Γ t :
 test_context (no_ind_occ name) Γ -> no_ind_occ name t -> no_ind_occ name (expand_lets Γ t).
Proof.
 intros context source. unfold expand_lets,expand_lets_k. apply no_ind_occ_subst.
 - apply All_box_forallb. now apply nested_extended_subst_absent.
 - now rewrite no_ind_occ_lift.
Qed.
Lemma nested_absent_subst_context name values k Γ :
 forallb (no_ind_occ name) values -> test_context (no_ind_occ name) Γ ->
 test_context (no_ind_occ name) (subst_context values k Γ).
Proof.
 intros replacements source. unfold subst_context. apply nested_fold_context_absent; [|exact source].
 intros depth t absent. now apply no_ind_occ_subst.
Qed.
Lemma nested_absent_fix_subst name defs :
 forallb (test_def (no_ind_occ name) (no_ind_occ name)) defs ->
 forallb (no_ind_occ name) (fix_subst defs).
Proof. intro valid. unfold fix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rewrite valid, IHn. Qed.
Lemma nested_absent_cofix_subst name defs :
 forallb (test_def (no_ind_occ name) (no_ind_occ name)) defs ->
 forallb (no_ind_occ name) (cofix_subst defs).
Proof. intro valid. unfold cofix_subst. generalize #|defs| as n. induction n; cbn; [reflexivity|]. now rewrite valid, IHn. Qed.
Lemma nested_absent_unfold_fix name defs idx n body :
 forallb (test_def (no_ind_occ name) (no_ind_occ name)) defs ->
 unfold_fix defs idx=Some(n,body) -> no_ind_occ name body.
Proof.
 intros valid unfolds. unfold unfold_fix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply no_ind_occ_subst.
 - now apply nested_absent_fix_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
Qed.
Lemma nested_absent_unfold_cofix name defs idx n body :
 forallb (test_def (no_ind_occ name) (no_ind_occ name)) defs ->
 unfold_cofix defs idx=Some(n,body) -> no_ind_occ name body.
Proof.
 intros valid unfolds. unfold unfold_cofix in unfolds. destruct (nth_error defs idx) as [d|] eqn:found; [|discriminate].
 injection unfolds as count output. subst body. apply no_ind_occ_subst.
 - now apply nested_absent_cofix_subst.
 - pose proof (nth_error_all found (forallb_All _ _ valid)) as member. apply andb_and in member as [typ body]. exact body.
Qed.
Section Checked.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (name:kername) (missing:lookup_env Σ name=None).
Lemma nested_absent_iota ind md idecl cd c p args br npar :
 lookup_inductive Σ ind=Some(md,idecl) -> nth_error idecl.(ind_ctors) c=Some cd ->
 forallb (no_ind_occ name) p.(pparams) -> forallb (no_ind_occ name) args -> no_ind_occ name br.(bbody) ->
 no_ind_occ name (positivity_iota_red ind md cd npar p args br).
Proof.
 intros lookup constructor params arguments body.
 assert (declared:declared_constructor Σ (ind,c) md idecl cd).
 { apply declared_constructor_from_gen. split; [now apply lookup_inductive_declared_gen|exact constructor]. }
 destruct (nested_declared_constructor_contexts_fresh wfΣ name _ _ _ _ _ missing declared) as [parameter_types field_types].
 unfold positivity_iota_red. apply no_ind_occ_subst.
 - rewrite forallb_rev. now apply forallb_skipn.
 - apply nested_absent_expand_lets; [|exact body].
   unfold pre_case_branch_context_gen,inst_case_context,cstr_branch_context.
   apply nested_absent_subst_context; [now rewrite forallb_rev|].
   apply nested_instance_context_absent. now apply nested_expand_context_absent.
Qed.
Theorem nested_no_ind_occ_step Γ t result :
 positivity_step Σ Γ t result -> no_ind_occ name t -> no_ind_occ name result.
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
   apply no_ind_occ_subst; [cbn; now rewrite argument|exact body].
 - cbn in valid |- *. apply andb_and in valid as [definition body]. apply andb_and in definition as [value typ].
   apply no_ind_occ_subst; [cbn; now rewrite value|exact body].
 - rewrite no_ind_occ_subst_instance. eapply declared_constant_body_fresh_absent; [exact wfΣ| | |exact has_body].
   + now apply fresh_global_iff_lookup_global_None.
   + now apply declared_constant_from_gen.
 - cbn in valid. apply andb_and in valid as [main branches].
   apply andb_and in main as [predicate scrutinee]. apply andb_and in predicate as [parameters return_type].
   apply andb_and in parameters as [foreign parameters]. apply andb_and in scrutinee as [head arguments].
   eapply nested_absent_iota; try eassumption. exact (nth_error_all branch (forallb_All _ _ branches)).
 - cbn in valid |- *. apply andb_and in valid as [foreign valid]. rewrite foreign. cbn.
   rewrite nested_absent_spine in valid |- *. apply andb_and in valid as [definitions arguments]. cbn in definitions.
   apply andb_and; split; [eapply nested_absent_unfold_cofix; eassumption|exact arguments].
 - cbn in valid. apply andb_and in valid as [_ valid]. apply andb_and in valid as [head arguments].
   exact (nth_error_all found (forallb_All _ _ arguments)).
 - rewrite nested_absent_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [eapply nested_absent_unfold_fix; eassumption|exact arguments].
 - rewrite nested_absent_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rewrite forallb_app in arguments |- *. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; auto.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - cbn in valid |- *. exact valid.
 - rewrite nested_absent_spine in valid |- *. apply andb_and in valid as [definitions arguments].
   apply andb_and; split; [exact definitions|].
   rewrite forallb_app in arguments |- *. cbn in arguments |- *.
   apply andb_and in arguments as [prefix rest]. apply andb_and in rest as [argument suffix_valid].
   apply andb_and; split; [exact prefix|]. apply andb_and; split; [|exact suffix_valid].
   rewrite harg in argument. exact argument.
 - cbn in valid |- *. apply andb_and in valid as [head_valid arg_valid]. apply andb_and; split; auto.
 - cbn in valid |- *. repeat (rtoProp; cbn in *; solve_all); intuition auto.
 - cbn in valid |- *. apply andb_and in valid as [foreign valid]. rewrite foreign. cbn. now apply ih.
Qed.
Lemma nested_no_ind_occ_reduction Γ t result :
 positivity_reduction Σ Γ t result -> no_ind_occ name t -> no_ind_occ name result.
Proof. induction 1; intro valid; [exact valid|]. apply IHX. eapply nested_no_ind_occ_step; eassumption. Qed.
Lemma nested_no_block_occ_step Γ t result :
 positivity_step Σ Γ t result -> no_block_occ name Γ t -> no_block_occ name Γ result.
Proof.
 intros step absent. unfold no_block_occ in *. apply andb_and in absent as [closed absent].
 apply andb_and; split; [eapply positivity_step_closed; eassumption|eapply nested_no_ind_occ_step; eassumption].
Qed.
End Checked.
